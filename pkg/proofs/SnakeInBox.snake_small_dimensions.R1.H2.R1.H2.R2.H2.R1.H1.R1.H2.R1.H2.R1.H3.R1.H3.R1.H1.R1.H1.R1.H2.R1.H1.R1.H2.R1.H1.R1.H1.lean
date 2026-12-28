import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939850883) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 8247209713667) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546404981246148614))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 18143619768329))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810447) (leaf 61027123585039))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 134702859460773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120437257))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 130305886822541) (.fork (leaf 52232238784583) (leaf 52232238784527))))) (.fork (.fork (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 131406606508239))) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815581685712470158)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594038632592)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 121510330785989))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134705007206549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804116164759) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 119311441764505)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 105181121531399715726983244)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1826911) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212113) (leaf 141302345474265)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012))) (.fork (leaf 139104127393965) (.fork (leaf 148706731317236538923385004) (leaf 148707174052606756504830124)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 70926084153425))) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505993) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4538781)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4440557) (leaf 4489709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d0fba87f0c3f5609430f798d2a614b61dd29254c55743ca617ff06258592c3c960af30af985fcc2e361d9b0bf58256c41113d299fa485f2439e208f10f408550462530c0d0ffa831343ee92e2985dc832e26c5308010ad887a04136a09210ffa488a62ffe22c90b218d0a63ca617ff0ec585e2c10960af30af985fcc18b6089b042d8db2257931e490f2a82da42ad217c896e4c794c2ffe0c4b0f2582bcc2fe6171b0ecd8256c6d931fc31364c564c3b260b631964c30cc3ba522c98aae8762c58e2155d04258ac242fe60a3d042d8764a7e931e490f2a8794c2ffe1e29049482f54132a1dd30b518fcc26a9308010aae85ffc3b1616ab0ed5831ac3b3615930ec98a1242be6086b0bf585f74127a0c0d0ffa83134441128498400879243caa1e530b258596c2f920b690ac4878a42b620bd50f408265412421dd30ffa85a8c13692189840085e843cc21e809b44c55743ca617ff0e79827cc17e60af30af985fcc2e361d9b0b2d8206c41131d930bee8bc26147a16a31384c7f0c761309430ee94ac262aba1e530bff8762c2f16084b0579857cc2fe61deb062d8226c10b617dd0fe18764c128632098b518774a441309211e04c54b43ee92c098eae85af44de1240984008268410c21e809804c79542ffe1f690b268758413120c0d15f8c7e2c3be61e6a91f8c5ffc3dbe0b7f044b877fc129e1d9f04ff831dc3c7e0ad714b887aba4de31ebd04594ebc63b0208a10bfc4cbc6167217f91e78c25e42d712cf18f8887a0269e31e551ab885ffa71e30c59042c87c5261e31d5d045c875f416712f718400827cc3d963e910f404adc62ffe164d0eb08c1c44b620c0c9ab8c78143a0a0b969cb8c57cc2f3529718b26885c262e309d9059c485c66fc22e1111888d9c62e160a8b057985fcc3bd60c5b054d8e94258e317dd1a38c2bcc3bd524718fe18e1c65162179a9438c238c2fb930718f2a85ffc3ed21d610b26824c24f6339b10bc54eec63f5a17610ac988ec65b6215389ed8c77cc13952db184e5877cc3f3525b18b358e6c62be6088a94d8c2bcc3b3531b185c1822ca43631ecb049c4fac62db61ebb06144dac63aba157d04be859ca5563080d1958c226c2be6166a9e58c5e743cd12cb18a9c85b62696315390b1187b2c516315f3044d4c2c63b220b910b674fcc63d0615329798c20341272273184b585fcc2b952b318b6d878ea66630c550fe948cc614e617349e98c29cc3fa52d31846d8221a6a631f9d0fe9494c610a6157d0b294a4c610021e490f2a87a042f9216210eb4824c2746317ff0aa1879d42db216f89e18c73842bc21d809a18c55343e9a09569c18c20043c921e110488858c27fa308010fff854c41262161118b08fb4267a31e550f2985ffc70c237110b11497463ca61dd3062d82bcc2c361d829f68c7ffc42a223511ba888c4455a32f510f5b4cb463de60a2b0b7c4f3462fd62cd18af98596a69a3094904a982aec10f60b2715284834611b61f469fa8c20cc3fa52f518aa685cda6ea3155d0f2985ffc39e63951170848d462aba1e530bff8312c6fc23951857982c0c2e06284090a8c7ffc67213e518eae85cf4157a16529328c26542df13a519c308aa4254a30c290fe98894610120a550f344b146100234010f24491462be609f29c28c7ffc2e160a8b057985fcc3bd60c5b054d8e1844b2233919748853fa472308010ed08cb025b232e6105294d6463fda152892c8c7ffc62c22a9094c8c200411021d1715484fa463cb209389748c5534117d36918e6d8301a4d2308db0fad876025523155d0f29892442e0627111e308774a49231e550aae8794c2ffe0823051182c0c6e2315730ee949c462aba1e530bff85c0c75c123118400879243caa30110f40875443b4209311eb085da42f912e118f2a855743ca617ff0e79827cc17e60af30af985fcc2e36165b040d8878260231e490530895845fc33d610be44df863caa155d0f2985ffc1896164b0f2582bcc2be617f30b8d85fac12b621e19c308774c2ae63c6105118eb862c8617dc9570c79243ffe0b1f0fdf85f2259c3154d0b0f4d3865cc217389270c7ffc71c31fbf1470c55342a7d30e184a482ba413d20c2897b0c2aec3d7608db0b6d8589c3d8e2e610b294f5863caa1d690ba8824c24ac31e550bb485c442a61316185c7885862a9a0c8e9f30c7e8c10792e618eae8780c1806083c9d30c79243ca609c90ae48774a78c31e550bff855cc3d0616229c30c79542ffe097304a18288a7f43080105f58206c3de617f30e7582fcc45821e809ed0c79542aba17ff053087c4449423ac10bee877ac15e6170b0fe585c6c2c6215310eea85354144614f91b00492863caa155d0bff831ac2cd60af30af9877ac1116089b0bee854c413061dd50b114b4861492164905048e48612e21d809490c20043caa155d0bff85f743bd60beb040d82bcc3de617f30b85831ac2c36171b051587eac17e639c10f40875443b4216310498820343baa0b550a908588c650217b90ec14e70610020a01053083034101a1e410fba823442c613ac1853085ad4181932c1853087a02458308010aba874b42f82080c9260c7bcc3e3538c1865c85be2518317dd0f408206c2fe60bf297a0c2bcc3b36159293a0c30043aba1fd90ebe876043d8208b896a0c280c3e713541846d85b6c3eb61f3b0ec08282414913e41860087cec3ef632410b2487b0416713241860082b6c3e761d8106048292248830acd0a9f4e10611b61f5a9420c5c6c10453041865e82ce240831e550bff829942ffa153893c0c79543fca09a505ea4ce0618020adb0f9d829242c920c091cc0c79c43b01298184a482dec11f608db04ed82aec11760c290ff88292265031e550bff8781415f12c818f2a82654490317ff04a1857e251030c010eae82b6c3ef61ffb050387b1c167208b90ebe820f43e7a0cc50ba2879c43d0a290185ec8760262031e55064a85554150a08449b00c79542ffe0905043c4a80615da1d1f053f825fc5803300104a94d0063d0217c904f9857cc2c9530018bb9823cc3fa5) (ReplayFast.packedGroup 6 0x1fff0ec985a8c147a153d10da859347b6a1d8b0bc582bcc2be60c5b044d87f0c128637b51c708774a6f6b1e490f298539439ca0ae50ba48f0d27b6b1e550ac487a2416aa14d505b48bcd46d6921b58bff83034656216229b5ac79243ca622b50572892a453d122b58f298e2d415e63a590e698f0d2716b1ff30f0587f2c168227850b484bcd63ffe1fbf139ac7d343aad3b358e7985bcc15e61ef30ec5831ac3b361fab10ca87a22526b1e55042d8d3542fe60b551b1ac212c2b1126358bff831346bd232b10606488d62dea09ac9e1ac20042aba1cf30a858332c185617ab04cd87a0469aa15930ec9828f42a7a3ed51d6a87a2417161ef304058242c10560b41063c85a427dab17ff057c85be42a860ad09d6ac5f142fc616d90a96854e44e621ff49a6ac5e6c3f36085b0af9877cc2fe6089b04e5879ac109635e90ffa87a2415a21f7519408d1143de216d9044c8eec262ab08010f24879543ca617ff0fff8da24495222c914f4824442a2216010e8082d2441322e950ac487a2416aa14d51f0c8550c7b2a2819138c8774a7b2b0c5b052d82bcc3de60c6b0ecd87eac432b1ff51e048564a5d2b3295057989a562d161d9b154ac84643b2532958f2985ffc18b628190ee98764c3d060b9b0f7987a2c13d61d5b1b8ac79543ffe0871040e87f942a652315968a8e9e47c312d158f2985ffc12862711148acf3443ba531158615877ac4e2209f8970ac2bcc2e3536158ecd8216c15e617f306258212c5fc93c15840087924150217310f98827242b9215b70bdb8b2e25fcb2bc90ac44df9610021e550aae85ffc3ed2164d0eb08cf14116a3f251bb28759c101e0b2f045782abc185e1dd717cc8dee46d7228e50f408b6141842080d12d88c1c251cb08010aa0879042b1227b10a984dd9610021e490bff8d99444ca09110a888772417921e170e8b8e0c4664a088b0b218e5c474f136658400828043aa230711b2287c2a44cb155d0f2985ffc4d4a15930ec98548c434a15890ec585e2c15e615f30ef58316c11360a230b118e1842e06271106198243c3d1e1dd290d2c20043c9217310aa0888924d4b08010f2485e6c10b615f30bf98222c1096153104c4856243c821f3111124fc962aba17ff049e858f4764b1d931c388588a664b08010f2482204122215110ee482f243c2e3831104c85c2c15160af30bf9877ac18b60a9b14c848896548a08010f24873cc18961e81048787a3c136a0bab0f7987c2c7ac215310b1485f22678b08010f24879543ca617ff18048adc4181a15a90488831ac14d6166b0f3582bcc3de615f30ef9832ac1216088b04d58226c3f161f9b0a988288c2c4615890ac9858a415660a410f4887ee417aa1ce505e2873e43b2929458ac9879f43b360af3050d4b916173636458f7982eac13693a45857985b2a548b0af30ed5826d2448b0af116224f1162fc615929622c5bc42fc5344584008795439c6152d04c487a2416aa094116588ca024f0b08010f2a829e418f20a410a6a856225b0b08010aae875d4124217dd04c4877ac7d0b0af30ec54ba162b160b8b053582e6c13121ff50ac9854b417e12c8585d88568a690b0a210b7c492162aba17dd1388859f42df120858f2a85ffc132a09430fe185c6c19360af30ef98312c2b562bc905ea494163ca617ff0ee585f2c15e61df30b8d8796c4e1126058f2a8794c2c660c151102c764c19721d9b05798772a480b0c290b9a8b4c4157530058f518774a400b0953055d856ec11b61ddb05538329c58021fd30f0e822ca5bf31e530bff8312c3c960af30bf985c6c3b36095b0fe18764c75f309430b198774a65f30af90be285b6279f314f10be44b3e618521d810f5d85b6c15b528f9960085cd261f309b505fa483e614f216149fbcc795416aa156915e48292c3de61d0b051582b4465012d7984858552c10561529063c82a4262f31e490f2a87a5412aa17c90494854ca74f3155d0f298564c3b260a7d05b187be418560a2b057987bcc72720a5b19644bee63b661dd29bdcc794c39e609f30579857cc3b3639390b2d89b226b73155d0f298248c2f6e1d9310c48766c5d730af30e794dae610021e490aae82b74697217310eeb8b2e644521e889a5cc5574767217bd0ac98766c10b60af30bf98312c109633389d9ccb7246852333995e48262246731dd305b1876ca5a731da905ea4d4e63d0208f10be44e4e62aba17ff0b8d8766c3f862e398bde8564a6c73155d0f2985ffc50721fc30bde8310c2b2634398ee98766c70730af3062d4a0e63ca6171b044d82bcc2be60c5b0bcd8774c16c6159299ecc56a413f123d98f40873c45bb315b10be44d7663ca617ff0e79827cc15e615f30b8d8766c2cb61fc31d6cc564c15661dd2996cc794c2ffe235905798312c18b62bc90ee9826242f16084b0af985fcc1136085b0fe182acc2b2523598f2985ffc3b16171b0ecd826243f86159315e482acc3c961dd30bf98256a74b31e490f2a85ffc189617ab15e485f243b521cf105ea826ac2be6166b18944be663c921e550aae8794c2fba1deb0bf58206c15e615f30bf98762c2d561dab063585a6c3b36164b05f98764c5792218904c4856246c5217c90ed482f542c6617850ad1482663caa17ff04ca8250c7c3127198f418764c17361ef304f58756c103a15329a8cc92043ec616d89c8cc55743ca62f090bff48466134608709f0cc55742ffe09f90615828ac15e61ef30b8d8766c17d61fc3120cc764c70330a3d0bee4a0662aba1e53051e85a8c3ba637e98f2a85ffc132a09430fe1827e42e362de98579830aa6bd317ff0aa183134144529e98400879242aba17ff15e48862413121589163482bcc2f561deb062d85f7456d20b9b0bcd87e6c3de615f30ef98756c13561e6b1e944ada61002155d0f2985ffc2b261d93051e824f42d461dd304a185d8c3f86089b0af9859ac181a1ff50626824843ee92c698400879243caa1e530bff87cac2d560c6b0b8d85a6c3b3635490ec9855243d2a1cf1047882f543d0217850b19855042c2a15a3060687fd41306)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff04aa898145bf236391aec894142f9221ad065c856a429e21cf10f40856e42a8236cd168a85f743f862e150ef54a84e3ca6220d17f1824cc17722e290ee582bcc3e561d9b0b0a8ff8e2f0a1d9297f1c79243caa155d0f2985ffc57ba2f6305798312c3b960c2b0ef582d6c2f920cb90bee89c443d2a15a905d48560c2bf21dd3053e876ca59c717ff18318f58c57ba2f63057989c8c3d063a6297b1c79543ca616ab0ecd82f543b26099519644f58e2aba1e5304998e98c15e6169b0ecd8764c2f0a2e63851e8568a6cc70c210f404998e4446275c9d31c79242aba1e5306258316c4e4617c90ee982d742b5220989831c20043c92155d19518b7e42f9208f10ad4853c439e237e91f5182bcc39e627230f4082d742a82242c9f51c794c3b3639390ac98764c2c66374c9951c79543ca62bdd10428774c4a4616a313918c28e15e616ab1c9c82f543d2a200c9391c79243caa0c4b0615877ac2f9227110f4a8cf624a471e550ec98766c1736179b057987bcc2be60c4b0ead826ac62f20bd49111c20042aba1e530bff85c043e0225c3058185c0c11a61fc30b8d8226c15e615f304cd85e2c2f36098911228564a4b8708010aae85f7444521deb05f58262415e61ef30f1085bc415e20c210ecd828ac2b362c811e224e30e1002155d0fff8d40c116a214313ae87fa41032096704eb8543c131e0b8f0fc78213c149e3cfd10fe8e90a428708010f24855743ca60881176e4e90e10021e490f2a855743ca61fff13ae85fa43fd2081904eb8263c171e1f8f05278f3f42a9227fd044a8265463062e450ec9830cc3ba638391e2e4c60e3ca617ff04268588c2e36089b0579857cc18b6178b0bcd8774c2b121d930f51826c415460a0f0ab28d80a5e071e530ec98766c17360af30f798316c3ab615330ee94d40e3ffe261d05c78323c109a381d1f01c23343e1d2e0384268588a6c071f1b0f79820ac18f21ff70f0a87c1413320cc51201c201c180e08db0e6d82aec164e0c8718708a3e24ffb1e5505ea85aac13560af30af98542c1856179b1f6a8764c109a385c90fec79243caa1e530bff825543c520a150ac48eef43b153cfd8f248795446fa1d930ecd8216c15e617f30625830ac109617c904c487a542b520af891bec79243caa1e530bff82a8c68fa15890ec585e2c15e615f30625830ac18b609ab0be487a542df23af905ea4d1f63caa1e530bff826c453ba243d0ef2825542f0a3dbd1ddec2bcc18560c5b1d8485be27b7b1e490f2985c2c3b161f2b0b8d826242c2a34bd0ee98296c12b61ef30bf9828ac3c960af90ad485f22697b1e4904a48254c2ffe0cb304a187f0c2df216830fdc828ac191e1ef310028292c61c217c90b54856a418520a31048e8265c17220aa90edd87eec11b61ddb05938269c5802343d845987f4a487b1e550f2985ffc57ba1dd304ca8250c17aa16f916f485aaa57bb1e490f2a8316c12b60af30bf985aac3c96325c94eec794c2c661ea318ae821c25dbb09110a888785c169217dd1114882643bd617eb0ac482bcc2be6168b0ecd8596c3b261dd30f51821c24ebb08010aae8794c2ffe1e810e798da2415e60b030b8185c6c3f85315d8f24879542d161e8b057987bcc18961eab192ec5f243d2a0bd49e2ec762c2d3615890ed88568a70bb1e530bff8a674773a16231c30830cc5d9a2b1c9dcec792411360a9b0af985fcc2f160a8b12cec56242c52153094cec7924653a38610b8d82a6c15e617f3062582a2c5fc1329d8f24879543ca62b1d05798312c18b617c90ee987a547ac21633064582f543be615aa958ec79543ca617ff0b8585aac2e3609310a988588c14461cf9061982f543f7225d0930ec7ffc109a39ed1c0e8b074483a155e960ec20046ea21e80920ec2d342f3d381d8aae8794c181a21b50635859ac3cd60b030579857cc3be60c5b044d87e6c70c232c90ec94e7b610021fff06408285c664a2eed8fa685e9a6ddb155d05ae85d743eba08dd0a6e8f0546d5a22c904c48562458da3f6d1946881327edb08010f24874042de20af110d6878a46cda1d930ecd82e6c2f360af30f79857cc18b61d5b04d58fd226cdb155d0b51828f4549a20851ba68564a78db168506524b1b62aba1e530bff824f42c7a1d930ecd82e6c2f360af30f79857cc18b61e8b04f58756c1356089b1fa487f0c128637150ee9486b610021d010478880326d5b08010f24855743ffe1fe70fdf87d24445a093d0e9e8764c3b360b9b042d82bcc3de617f30e798772c1856162b0f45874ac10961e8104c4856243c420af1061082a1410e21e5506228255417ca0cb91940488b6469a27350ea88adc46719242d8400879243caa155d0f2985ffc459209890ac4856c41282200d0f4a856a429e21cf11b66828f43d06220d10e6c764c413234389766ce0e43ba536cd8bff885342d462a4d0ac98dd3412861fc30b8d8226c15e615f30665830ac3d9615391a8c4dd363ca61dd30bf18296c669b1ef30acd48d3610021e810e7982bcc2d161d8b0ecd8aa542b11214d84008764c489a085b04a085fcc6c692a4d8ecd85e6c15e615f3062d8226c7231244d8ec982cf417361ef3060d481363ffe3b8d17c6c7f7c6f1b094d059f49e362fe60a9a9dc6c5534571b0b4d0aef4ce363ffe1fbf05a682f7a5b1b1e490f2a8794c15921e950a688d4643ba53e8d8fff87d342e9a1fde9346c7ffc13ce16cd050b4ca363c9226351bf28e2343b920bc918aa4e23647ea2ff51b06820043caa1e810e7985bcc15e61ef30b45831ac3b361fab0ffa8564c3b261f7504d18738c10e20b6917424d8363ffe15b1120687efc48821d569106c55742ffe0a3d04c188812481b1fff100682c7c601b1f4d042b480363c9224a90be44bfd63c920ac90b64892a46d1222c914f448fd610021e490f2a8ecd43d022ef5056485b242ad222c90ac44bbd63c921e550f2985ffc52ea1d9b0fcd8216c15e61df30bf98542c18960ccb061585eac3cd6084b0606856243d12164d0a6a82da4526a2ae105728a38474b129758aae8794c2ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9b0579858ac16560c8504124bbee2ffe0bfd10b849bee3c921e550f2985ffc29ca1d9f0eb982f5269f708010ad0831843d0128fb84008792439e60c4b17bdc97ac3d01377b9df5885c24ef73deb04004edee2aba17ff18ed854e461d60a23049c895ee3c7a397b843e85f7252f71e550a7882a543f893e7b8b2685e7a5cf70c4b0b2582bcc2be616cb0bf58c76c2a713c7b8400879244ac216290f4082bc41911307b8f2a8e6ec2e161f0b054582bcc3de617f3181d820ac15361f1115ad873542cf139bb8a9882244603531bb8b2d882aa4377155d05de82b625d77170b064582bcc3be60c5b0ad5882ac17a93cbb840087a0415b224bb8b798e2ee3de60aca945dc7a042a7216410a984fcee7b621538979dc74643e223a6b0a9c4ecee3f421e80959dc20043d0208e10e7982bcc1815353b862585f224a77155d0f298548c16460824909dc5ca418513e3b9d22824e25c77162b0595832143f893a3b840082fac3fd6081b0f79877cc2fe6172b049582fcc4075303b95ed8200240771e81064282bc43f8937db8a9087a024fb708030b01820f257b71cf314a587a0247b708010aae825647d2217dd1c2587a0253b709830bee4c76e2aba17ff0f7e896aa5db71e490ef585fac15e615f30ec58592c6cb53cdb8bf98b36e103617dc9a6dc794c2ffe1deb0bf582bcc2be6171b0b2d8e18444a633d09dadc74643d012b5b8aae8794c2ffe0b030b818308a6ab7155d0bff8efac41560c0d04068588c2c7a27ea9b2dc5f2457921cf104c44a96e13962b2b04c44896e3b163c5b9a388efaa58b708010f24879543ed2399b057985c2c2d161d8b06358c1c42a620c0d0406858843c822c510ad4821c41511399b8f24855742ffe1cf30625877ac18b617c910558dc6c11160a8b1875857cc2fe6166b054d83034101a0a231f8dc58f43f7a17dc9b8dc20043c9230710a98855442b521e810f2082904181a2bf105444a46e3caa261b0bff4846e14ce16d7170dc85c46c37256b1df54986e2e16088b054582bcc2be617f3139185e2c153609890f6a8308a603709310a988f5843aa21f11162849fae12ea17dc9df5c55742ffe15fd0b7e85f727bd709310a988754459e125eb8aa885f2273d708010f24855742fba1deb0bf58206c15e615f30bf985c2c3b16164b05f98e0c4462217310f9882a2261d717ff0b8582a2c15e617f3062d82a6c63552b6b86008757418320a19059c4b5ae2a9a0c5e9ab5c7d441261256b8ef585fac10360af30af985fcc2e16164b05f988c4274d71ecb1cd8854c264d724510b2d489ae15e63c6b8b85854c258d72e1506254d1ae3aba095306098584c60d71fd3041e87c9c5f5716db0f634deae12a61f5b056d8236c2db60aa70f938d0f25b57099d04ae4d6ae2a9a0a8e92d5c77f42fb939ab8ec083164198931ab90558588a435716db0f934faae2cee0a710b24892ac6d22173a9555c27cc3d0132ab86158316c59021dd29655c7c9c3fa534ab92e582aa249570c010eae830643c320b449055c79543ca617ff04b98dc424e5709d90bfc4ecae11e21e809595c77cc3f15332b8f3a87a02465715030f9c4f4ae2cc20ba113ae8dee43d01392b8ace87f4a525717b30fe94c4ae15e615f3062d8226c3ba6262b8ac18588a745715f30bcd8564a64572c930bff488ae2f32083c9e15c776c138d2c2b8600825243eb60abb0ec0826441851202b86008536c180e1d8105608330416892bcb84a487aec14f63cb106144b72e2e6a1f950fe94972e2a3a1fd29ce5c7e243fe20c2898e5c30043aba17ff046182b6c3e761f7b050382f1c3b020b990f38822e461e20b390fc48540c3a4a1f3d04624bd2e3c921e550bb4875a42f912b4b8bff8587c2bbe09570b2688c426a970b3b046d8581a72972a4b04004a52e1002155d0f29830ac3bd617dd138887c0c5497348504fc4c92e2aba1e530bff82c0c2e061fc29225c58343d19384b844c854e2509715390af987b2a409730f1041e4fe2e169a0c1e97c5c20041312158911228a62a5717161d06144ce2e2ffe2ab10b114f62e117230f11ac5c240c1079258b85ec85e641671298b964287a02631708010f24879542aba1e530bff89acc3ed20b550a6a82da47b663b73064087844122215110f0b858043a02222918858f42c16ba0a3d0f41887327a171e53188a82bcc3b361d93061988c526217155d0bff8dfa46be63115057985a2c3e9616cb0fe585c6c3b3639390b3c87f0c2b261d930bee8b4543d460beb043887a643de61e890a9c82b2c145632f89af9c55742ffe0b5d1f0c8550c69e60af3062d8a0643b262f0305cd87bcc13d61fff040e4b3ce1406083c9a79c55742ffe1fff0bb585c6c3b3616230ec9824f4651a1e4c9db9c557457920c4b0b258792c15e615f30bf9831ac2ed6171b0ecd85fac12b61d93153985d7472312a738aae8794c50e60b0306198774c109a38609c39c7674185128738400855742ffe1fff0fe18588c2a862711045a832d43fea1e4c9ed9c20042aba17ff0ff4820642cce17011fbc8af242a8632d1052549ace1002155d1a59824042e0214dd0f6e8e30a6967155d0f2985ffc63a6243310998eb4c2e061f030bae873743f8626630b8d8226c15e615f30bc5826242b1215b11391484ce10021e490bff824442a221e170b00874046dda38c30b21891c474f124338400879242aba1e530bff82c0c75a609110a88858043a0236ed1c618590c74f2179b0af98226c53a7084d05114c74e1002155d045a854043e0216dd130e4eb4e10021e490bff888a41312158915c9856c43b6216290f148dbb44cc616431bdc87a043c42092106108a51416c63c5318a982bcc185636530f7c4c54e3ca61d9b0ec9830cc78b936538f2985ffc3b960c5b065c8894e2b061dd29e29c5ffc72721fc3057987c6c11360c2b0f79857cc3df208cb17b885a6475252b938400879543ca62ce315098e24c57ba20850ee98948c2d4629dd05208250461463a938bff8772c3bd60cb913888b24e3cf21fc31260820aa712708010f24879542aba) (ReplayFast.packedGroup 6 0x1d8b04a58edbc2fba0beb0bf58e8ec3de615f30b958596c52f61dd30be4828cc5edf15b10a9485e042b113b6f8400879243ca616a30ee98296c2cb61ef30af985cac2b3609f314bd87f142f9222450f40856c42b122189141b4f1be2aba1e530b258792c2be617f30bf58256c7f5f32090bee4bebe10021e490f298949c3ba60c5b052d8596c12b60af30f79857cc2fe61d8b0a9585cac13e61e4b0422876c4176217c914bd85dbc3f2e1e8104788262443123c8e9857c20043c921e530aa98983c2ede09af1de785acc16c6242f1c87877ac17d617eb040d82bcc3de615f30bf98762c2a560b4b0b2582fcc108a1db105d88f43c2f91242f8aae8766c17360af30f79877ac3a5617dd04d183112779f08010f24855742ffe15930ecd82e6c10b60af30f7985fcc39e60c4b0ef58286c3a56084b06228211413461db105d885f742f921e810621823c43cfa082104c44bd3e3c921e550f298883c4fee1553130785dbc135e2e0f0579873cc18961d4b0ef582d6c5792390f05cd85e6c10b61ef30af985fcc3a5609ab04258b23c6f1e084505ea876c42b2a17c89bc7c79243caa155d0bff825542fca17c91f478d09c2d1209a305d485f7418861db29f47c200417621e81047882624481221890fcb8f23e2d9a1f6e9647c20043c921e550aae8794c3d6616b305b182f542fba17e504d185f24684e0bb11e87c7a0411e2098905e087ea2721f155d0ec98564c13460b630bee4b83e3ca638d70bff4983e3caa16950fb18bd04754d220f8f2a8c92c3dde166f0b8d87c6c15e61ef312ab874ac2fca1db1042249fde10021e550aae8794c42ee0af30e798312c16561deb062d8af243ba6252704d782ebc4aae0a151fbb85f7429c6159305128216c15e217f30f408212c2b622c369fbbc20043c9217ff0b5187a0c3b26244d178182e6c12521ef31b0a82eac43120c410f5a485de3b16152b0b5585c6c2d361d9b0ec98564c6aae1e490f2a8794c3ba60a5b0b2d8796c12b61ef30af9877cc2fe61d0b051585cac13e61e2b0bf585f2c3c962bc917eb85f24556e09af181b85f943b62310105ea4aade3c921e55139b82f543f8a24570f148205415e20baf0ac4832e448123ed5119b49cde3caa0c95119b4acde134614e30bee48cde3c921e550aae85ffc5fae17c9181b8a8dc17aa0bc50b44876c42b460a3d17014a8de3c9224570f1482ebc586f15891204886242f2e28378b6685eba606f1e551c7385f94135d2fd78aae85ffc52f6176f04d78268c2fba17bd14e94b75e2a3a08b29aebc5fe42f1a1ff89cebc30042e6a3a57064385a1c2db61cdb04ed82b6c1776093b132b82aa43a621d711bd34935e3ec615929c6bc5c6c3b36159305598a74a7eaf1e530bff85c6c3b361d930ac982a8c156608b30b4187f0a6aaf084d1d4b4955e3c920c4b05958a5ec2f9121578b9a8cf9c5caf08871c208995e78620c009d2bc254c150e1f27112bc8e9c2e693c578ffd8241c2d0a08a4922bc79243caa09550bf28ea9c2f920af30a788762c3b363fe30b444ce5e2fca17c891cbc7f4c14aa173496cbc21e43b0535978f2985ffc18961e4b057985fcc2e361d9b04ad8eb6414453a978f298b69c2ffd32978f2985ffc126616331d924d25e3ca617ff0f59856cc2b26387105114fc5e5792088906258ef1c10893b17998b8794a562f1eb91e8b4cc5e18560c5b16e34f45e7f4e1d5c968bc316c3ba53517862d8945e5c2a0a229c8bc25243aba09530f0a8266467ce0855062a82e5418520abb0f5d856ec11b616db0eed82dec100e1ffb0f638329c61e21e850fe9820f42cc6174499f3c75742e6a2403044382a1c11b616db0bfd82b1c3ef60b391878822e413b2083d0f4287cf42e8922e78f248766c6c2a0af30ed88d4ea71cf1e550f298774c18b60a5b057987bcc2d560aab0eca82f5266cf1d5d055d85aec3d7608db0e6d85b6c16f61dfb0f0387fec3d8e0b390b428766412f208a5041e82df43ff12c67857985c2c1261246794338757270cf0b830fe94a19e3ef61ec71ec54819e6b1608b89fd3c26644a0d2fa78fa187f4a6f4f09d10ec049e9e17aa15930f5987652674f16730fe948e9e162a1fd29ed3c20c457952da78b8d8766c2c460c330ec94a69e18021de10570876027d4f16230ec98564c4d4f0ab319644ea9e3ca60b2b062d82094794f1f630ee94b29e12920953065485c547256095c9853c5b6c3d7520a78638876027e4f16710b244bc9e3fa216a09b93c300415b61f3b0ec0879c43f1123278b9a8f49e2a2a1fd29693c76046a4f09710b244949e3d462bc71c138764a624f1e530bff829d417ea0c6b0b3582bcc2be60c5b044d8774c3c860a229a13c764c2c8a382785cd87bcc3a5530278600822843e420a0497e3c57cc126609ab05ea4ef1e15e6152a95e3c795410ca1ea30ff2831125b8f25c70ee94d71e2fda153292e3c79542ffe094313284c71e3c2a099914404fb1e14922ec78b2485fc4724126c78600829242c9217f11cc048b1e1292095306348295414920b3b0f9d8236c2db60b2704638dd1e3fa60a1d04ae4ed1e2f7a17dc95a3c20043b36179b0fcd82bcc2be61df314434e51e1002171b044d82a6c15e615f30bf9873cc1896166b05458bc1a448f1dd31e6885f72588f0a2104984d11e15321e449223c55742ffe1cf305f982bcc2fe60c6b0b8d8206c17ea16230b1e85f72470f1dc10ec04f61e2fe20bd10f344d61e3bb2083c92c3c20c43cd139878eae87fc4194a1f25047e85c4a5d0f1d9b0bcd87e6c15e615f30ef9873cc3bd60c5b044d879ac4722355a9443c73cc1896088b0f358bc1e3d02239117a58ec1e101a162104984cc1e3caa0ba50e718564a5a0f0cc70eed87a1a4a0f30f1045c8841c16f13107863485cd2420f173d041e4f81e4e6215389703cb00412920b2706538236c3bb60b3b0edd856ec18521f91063882aa43cba16489003c7c14159d3ffb94b885ffa5ff717ff0b268846a4ff71cdb0bbd4efee7a56080095fdc200412c23b3a91fdc79542ffe1d730e71897ee2b26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f3062d8786c13561dd304ca95f8417a948918400855742fba0beb0f7982b2c39b216d90fe08888aee2308010f2a8557416aa14d52f089e44415e61d9b0ac9829f42fba0beb0bf587bcc2be60acb0b2585b643a022bc8bc88c20043c920c4b06658af24122215110e808c45429b15e118400940443c914e118400879243caa155d0f29904043ba616950fb18564c3b360b9b0bcd82bcc3de615f30625877ac10561e1b04d585f746c7277e105ea90044a0231731045882112802308010f248af243c22151116cb5df863caa57e185f28760acfc31e550f0b856dc649609650b8d8226c19361eef0579857cc3be60c4b0bc585e6c2b562bc90ac9877142f8a69e185ea85e142d1171e18400879542aba1e530bff878142a0a09d50eaa82354e2427f61058185c0c3c2e1cdd04b2855943dde166f3c708564c2f8a3d9f05d88f2ec3f82359f04c45e38610021d9b042d82bcc2fe60ccb04259e28415b17f618400879242aba1e53253087a8c2d460a3339e094984fcc215930ecd82e6c10b60af30f7985fcc39e60c4b0b1582cac3bd6154b0425832142fba0c25046c853c43d0264010be45f9861002155d053e85f142fba1deb05f582bcc3de61d8b05659818294c37da121309498612ca156504d7509861002155d0f299fe843ba60c5b052d82bcc3de61d8b0ecd82b2c2b260a7d0be29818615b21fc104c45fe862aba1f630ac98766c17360af30f798332c2c560b2b0f4d83214184a0af1056c82d742b457da18f299d484fd421dd320d087d8c2b26085b0bf98212ca34209c505c285a22a343084505d89ea8283436aa10aae5fa862aba0a5b208087bccf9420acb0ac9829f439b17aa18aae9a284d5437ca10ac98e43c14fa0beb1c5d87362f94308010ecd8216c15e617f306658212c29b278a18fe087884131168a18400879242aba1fff0fb18564c3b36242f0579821f411b2167d0e7982cac3ad615eb05ad87a04184a1db304888744419921ef1054e82134151975218f29854ac3a560af30f79877ac18b60b9b2d005c48610021e490b9887cc4116216890ab282e2c17ae1ef30e95821128c4308010f24980842d0208b10adb92084a04209650beb8983c82023a60a610c794c2d9609cb0579877cc3bd60c5b0fcd968029043252728105c086684e50218ab282f5ac04308010f248dffc19021e110488874443c2e16010e8082d2419927a0129e09cf062aca0b66a9e0c79542aba1e5329009a80482027e410aa98949c3d461fe50ec98766c1736179b0fcd8216c15e61ef30af9877cc2fe60b2b0bd5875ac2bd61deb0f45874ac175609eb0ead8222c1356089b0b05879ac10961e452da087554f18214e31c6f5e3062aba17ff0fff858943de217090b4e9ed042fba371505618570c528a168d04da8303416e97b41986f85ffab68317ff186f879542aba17dd0a719450417aa16c504c48dc542aba17ff04da9c50419861fbd0f1882fd411c1714194e985ffaa2831e5505aa82c242c497e418f2a855743ca617ff0fff8774c3ec6260f0b4a8564c3b360b9b0bcd87e6c10b60af30f79857cc3be617f3059585eac3ad615eb0ef582d6c3a560bab0f0d8222c1356089b0b05879ac109616250f789760429aa09d5058487914134617dd06218a5143b660a230b8682a72bb031e550aae90c04de020b5d3d4082f54130a15893b408779cc3020acd0bd3586062ffe1fff0f188330c149a0a9d0ed95da062ffe244d0b11877d43d697a818f2a85ffc11aa1e450b849d20415861ec30f21891343eea080d0f5a5d2062ffe1fff0ed982a74e10217c31226831343d6970818aae85ffc2b86163d0546830342ee96f018f2a855742ffe1fff0bee8310c528a1db3054e85c342f860a2304828760a86031e550aae85ffc3ffe09a305c2856142fba158905ea8310c3a0a29450ed9823842cea0a9ca080c557418b6165b0579857cc3b3617eb0ec98acdc2b257a0184b285d9ab403390f0ee95a8063caa17ff0a82858e2a4031e530b658272c15e61df3062d87e6c3b262a5f0ac9590065ede0800a200c2acc16c638190fe15a0062aba1e530bff830cc2d463b470fe14fffe2ede1e6505d74dffe2aba1e53051c825942aca3e9f192f8d3fc135e0baf0642858ac3c56092b0579857cc3be61d9b0b2d87fac3b2615930a7187d8c7f5d34ff8f24879547abe2bc91cbf85614130a17e50ec985f243b36085b057985fcc2c56084b0542853c42d11397f8400879243caa155d0f2985ffc5e7e1553165f87d8c6ebe16950ac982bcc1736179b0fcd873cc16561ef30af9877cc2c4a154b04f5826ac2c161e6b0a7882bc417aa17c91173874143b622abf045a832d42a0208e1042682fd2557f08010fff87a042f023590965fc5dbc150a162b049582bcc3be61d9b0ff58e43a5e7f1e53129f82a142c561e2b0579857cc3b36165b18028764a4a7f08010f24879542aba1e530bff8dd7c15e60b2b0ef58316c3ba61ea30ec982e6c2f361f9b042d87bcc2be61df30bf987a2c3a5609eb0ead826ac2c161e6b0425879143b620bb10be482a5429e227810b12826243a0a14e3126f822d4196a1f01047082fd42b863714926fc557471bf17ff0bee8c37e3d063714906fc254c164e15a719d34dd7e3b161d9b0ec98564c170a15c50b444f57e3ca60c4b0b258792c15e615f30bf98766c3c56095b0ec98564c150a2a5f8f518f29a64bf1e550aae8794c2ffe0b030b8187bbc2cde379f04ea8af2458d61fc29bcfc967c2b8a17ff1ecf82e14533e1d929ecfc5ffc2d12359f98cf85e2a4b3f17ff0ac98a67e2f36319f8af98226c5a3d3e9f8f2a855743ca617ff17a78741413aa1d55046a8d47c160617030f77859bc2ffe371f057985c6c5a3d371f8bff8955c3b6208450e9587bcc3e362d1f842685f0a6a3f08010aae85ffc615e2faf04d782ebc4bf617970a7188fbc3b261d9b042d82bcc2fe61cf30ef58266c754e2e3b042585f74448a1e83122687a04188215410ac448fbe2aba3c6f18f782bcc3bd63aa70b5185f7263df08010f24855743ca6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62698f2985ffca8d209830ac191ca46a2e1dd2aa34c20043caa155d0bff875cc2c46171b0f8d8226c15e61ef30af9873cc3b961deb0465820ac2cd6179b3b548764c2b26153d21d4822d4196a0bf4a1d4c20042aba17dd063e8238c671616bf045b85f9c57f60841141c87a8c2d3171a9862d8596c15e615f30635827cc4312080ca754d1ca4144576a98400879243cf20c790f0882ae2b5531cdb0a6d5aaa612a60b9506098895aa5530a4504a082a628553155d3a548764c2b2609a314385d2a62aba68a90bff592a63ada1ddea254c55742ffe390f3454c27f415fa17dcb854d30242dad50a9846d82dec56d540a984008d854131222e705d88ecaaee5317630fb1853bace53171516eb51ca62aba1e5336948774c18b6165b0579857cc3b3617eb1da38564ada53155d0f2985ffc18860ab30bee9a8a42b25592995fd87c642a7149298b8c87a02e2531d99041e544a63ca61deb062d96802fc531d5d0bff8230c107a150305638236c3b8d46298f2a821942b255a2999558794ad45329b10ef5528a62be272298f24879543d522d38a114c5574109634290bf985ef410b61592aa14c55743ca617ff055997724ff9265c9066585b642ec216cd0e9b5ff262aba43c905798772c3bd60c5b1d8b85f7419720a3d1c8c8c8ac3e361ef30485832428793155d22e485ffabb93155d0bff8775c172a69c932e4c2bcc8b93171b0b4d8b98c3f8569c98aae85ffc3b961deb055c85f74147a1fc30f8d87bcc10560c790aeb8e45c3c2a1d910b0e8e75a9593155d0f2985ffc3b16178b042582bcc2be617f30ef58226c10b644010ac95e32610021e550aae8794c8c4264890e73858dc16be1f01046e85b74fc9214d504ea87da457920c4b05258592c3c960af30f79857cc2fe61d9b0565878ac12b61d930ac99c5243ec61dd30f5185594175d71499fff87b64150a3f171db95f926dc9209650bb75b9263caa1e530bff91a24c0921d930ecd82e6c2f360af30f79857cc19960c5b0f0d826ac11360a39056c85594192a0baf05ea89e0417ca1dd304a18760c3f856049851c879543ca617ff0ab282ebc3d467e89064a916242b261d9b05cd85e6c15e61ef30af98316c3c3609ab044d8774c17aa09433bf087f0a8b131e550f2987d8c2f8a1dd3062d82bcc3b1616ab34f05fa263ca60ad93c7082b2c2b261ef30fb18d2a28d131e550f2985ffc3c0a1505056c9e384159615650ec98564c3de60baf0fb18296c600964898f2a855742ffe62710ec98766c1736179b042d82bcc3de615f30bf9873cc2a160c4b06658772c2c56156b0eb5857ac3bd60c5b05ad8552c3a5609eb060d826ac3ed6089b0425904243c2e15b70e6e8c92c57921e050a829e38282137ff1220493024150a56093d0096822ac131e550bff878142a0a7ca0ad04c2004d81252613e508d09c11f20bb11d6987f043d016c09a8589eac2981308010f2485cc43e621688a204c795429aa50092f0885f5c3cca0bd6a804c2a1457920c4533985ffc62aba17ff35389b3c410fa167d0fac8236453a61e550bff8741413aa08d51776820043c921e530bff87ffc3d0266f10fc0886242d1214f10f7885f2439a264013b788774c2d3a1e330be18912c3c9976f18f298554cd5e166f18f248d854131215b11e7c5abc610021e490fff87e042d1214f10be487fb4c8016cf18f2a855742ffe17dd3478878142a0a09d53c705a3c610021e550f2985ffc1472457115e49e38411f2175913ae8325475a60c41043082f543f020b3d0b4487a0c5c5217c50a788774c413209431c3082b443e1a1db2a2b8c20043c921e550f29824442a221d0139e082b6411f22099064a8c62c3ba627810ff2822243c897a718bff969c613060a78b538c20043c92173104589c082c4e308010f249c784e2a265b10b9887cc4116215b73dd882f5c3cca17d70eac9bec43d1217610ab0874dc2d9a0a96b7d8c762c10960af30bf994d4410b624d6bdd8c79543ca61ea33a908211429aa16890ec58212c15e617f30ef58316c10b65a00b2d8c2004d46251b119259754411361fc11425546c610027b313398942c4f5622bc90b258b9ec2be61fc10b308aaaaf5630801295887f043c422a5b0a9c54ac6100264b1057985b2c408216611dfd87a0449761ed8b258c200439e60ccb0f4087b642cc208f91a59542c61002155d053e8dee416b215930f4087e6c2cc23f3ab398c5d9c3cca0b66bd98c20042aba17ff0f518268c984220410fe085984ea62087d141c8a74aea6308010f24879542aba1e530bee82fac2fd6081b0f79857cc2fe60acb0b2d82fcc3db21dd30f408b454132a09110a888f862d46315590eac97544b8621ea304d19d4849c215c318f2a9af4416aa1f6905b4855a4c0620af30b65881042cc22c5123e885e9ac063162b059594d44190a1f630ac9830943f361f091f9d51f462d9620410bb089a32d7a308010f24879542aba1e533a68878442a22160105a497b442b2617c50fb187714a6a20af30ec585aac2d120bd5134a858cc448d5ed18f2a855743ca61d9b05cd85e6c15e61ef30af9877aca6a2082b0455826ac2fba15530b4a82f54147a20f8ba68c2004a1a215930ecd87e6c15e61df30e798272cd2a150d18400879543ca617c50fb187714a6a20af30ec585aac13120bd50b30858cc3d02326b0ee954d462aba1e530ef58316c7f5d5d5184008785c6496171b044d82bcc2be61cf30f659a5463d02166110205c546bd2273c1293094084dca215650b375b9462aba4a5115e48312c15e61d9b0ac9829f4d4a31f631e37529461002155d3bc8829f42f8a1f633c28823e4445217591a5989d743f021688bc28c20042aba1e533f3085a8c147a1dd3196c8296c3f821ef3056582b62ef231e550aae8794c2ffe15930ecd82e6c2f360af30f79857cc18b61e9b04d58226cd3221695064a8774cf1c20c33043e87f0ad3231e550f2982f542c661dd33fd08e4642b455e918f2a855743ca61ea304d199f84ea424e113b889224414fa36390ac98766c1736179b3e5082bcc3de6) (ReplayFast.packedGroup 6 0x82b0455859ac2f3615ab225482fd42b261d93041082acc2d6617630fb1854f43d021f750b6c85e04be8a160d0b469c314762e2d8d100682054197170c58f2482ae439a27a713fa2c55242c295f458f2a82f5464560cb91d189ed142c1a168cbda2c792413521cd0b5a2c55743ca61dd31d4b82bcc3bd653510bee8764c70e23c60baa2c55742ffe0c5b0b2d82bcc2be6171b0ecd85fac48321622b0a2c2524143a15150b9a85e54b9d20c28bb22c79242aba1e530fff82d742cea0975063e892143be216930b688568c146615530a9483274cd0954458bee8d1c418d544458aae8794cdf0a17dd05f585fac3de615f30acd8596c2fc67d84b7c2c55742ffe1e83051e8dd342d2547858f29831ac3cd60af30ef98316c3f361dd3055985a4afb0b32c90b4957616186615a2b6c2c55743ca617ff05ae87a0c147a1f750ee985d8c2d2549858fa682b5ae30b08010bff8288c2e360af30e79875ac3d020bc1054655a165af266858fd485f228d0b1e490f2987ffc2aa615330bf182074458215490f4e5f2163e9a1e96ae42c30043aba1649059d85cec3e7608db0e6d85b6c3eb60ac705ed8541c150e1d81041e85cd471e215c0a782c79542aba1e530bff830c47ff651392202983e42daa710536fc829844722394704f982fcc2c460a230af985fcc130615830b2d8206cfdf171058f2a968142cca1da50fd28553c2bfe0bff11f887f3c3bde156f3d02c2e54f9f15a058f2a85fdc12ee0bf70afb859dc3cee5d39043282e54f9f21576ba02c5574181a3f1b0406510163c921e550bff875cc3daa1dd5105585fdc18b6165b04ad9c6a43ac20af30af985fcc8172170b0ec5827cc3c96259d149854fe610020c0d367c8790444d61deab6fcc55743ca617ff3d7c8e51c2c460a2304c18560cddf20c6b0579877ac18b67ef98bee8310c3ba56ef98aae83034101a09b50fde8b1c43b557af98f88854c42e16088b0579857cc3bd6166b367c5f3e63c2a099919f35b3e61002155d0bff83034101a3ac10f2085f742a621fbd387cc2a2c4f1a0a22b07cd29e42fee7f79a39c82984cef20af306258bd2c96f167798bff831ac2e363a971d6093aa296f3155d0f2985ffc3bd671790606859ac3cd615f30ef98226c3f360a230ac98764c156617bd29a85c5e61002155d0bff8fc943c8217dd0a988222c151615f30bf9859ac1536080d0fde8288a94f308010f24879542aba1e530bff87da43ac240b91ca38588c144669b929dc82bcc39e60cab0ef58316c73361e810aa49aee42c7a2d850bee820341886166b0ee9876545f8d6bb984008adc418423008a9dcc20043c92170b0ec5831ace57209310a9885624101a17a90b10858a458a169b98aae97ae4181a080d0b1e87ef4548a44b8af5cc31ac2cd61e6b0579857cc3be61cf31ccd8222c3f163c7b0a985cae63c921e550f0585c2c3b1616ab0a988562417aa1fb90b1487a42897308010aae873cc3bd61e810bee82bc42c7a3008a05cca394181a0c6b0b3582bcc2be6399b339cc222c4ac147398aae8794c2ffe2b471ca38764c2c460a230619828f48e515d398f2a85994174a1d76ba9cc5ffc3b36179b0579857cc3bd60c5b044d9c4e6ded20a22a89cc25243caa1d5d0bff85db4a3d260390fee82ffc2d5e1d73211c830a410aa64990ff882024a07215eea11cc300415761ebb046d85b6c16760adb05248592412e232410ec0857bc14125039aa4c82efac0730c0104a48757412a658990ab8825c4a1b25919061482aec2d761ebb0add8236c39b616db0eed82cec16f61f470efd8311c15b60ca705249396418aa0b9515b587604141208a10f90832848db2095d050e87f4c11060c830fc651b663aba09530aa687634100a0a830fe9820ccb9b20abebe6cc2b642c495cd98f2a8794c2ffe1d73049f8ba1c660e09af0432918a485527729148a54366180209490eae9496418520abb0b5d87aec137615bb046d8736c2db609db0eed82cec110e1dfb056d82bec194e0a490b9a93964f2b20a190b0c8d75af2b30c010eae8254c3b023027045087c84110617f90b5c82c545f4d4e598600879542ffe23f10607875cc64821d81041782824af3152598f2a85ffc973223f10607875cc86d216db053d9be6414920b3b046d85fec2c0e0c270b4299e643f3a1d9d1cc39de62df331ff104049de66105e5799aa4c874bacf330c010524879a4167617d1134852e66e53243690b6d82fec3f0e0a47046387c9c174e65e92accc300412921d5d04a985e7412ba0c1d050e992643c1a1fd30ff885fc410d208090fa1876043f1a16730a6d87df411261cdb05135ca663caa17ff0aa7875ccc9321ff104048783c2d1e549997438cc1ac9330a490f9d85b6c7b4d58998600825243aba1649059d85cec3e7608db0e6d85b6c3eb60abb043d857ec2f0e08470f2382d1c158e0c2705938569c3a8e0a870463830a4b2325119050c85864181e08310bfc5646612921669116382154195d511986008795412a617ff0b9a9c7a43e660c1d0b2e997a43fa61e0d39f488fc43ae658190404889442b1a17d104d6876043ac61d1305c0820bc568e0ba50ac95606618021d5d0ae6874bc5d0e3307041787fc45796178d0be8859cc3b021d630a8985a4c107a0aa3043a858b2e7d31d5d04188f69c3e8634d10fc6828143fe216730a7e8224acbd31d5d04a98220c15060caf041883012e3d3179d04ae547a62c3a16710b2482cec2e761f3b046d8736c2db61e4705dd8561c3a8e08270463973a43aba09530b918228c14595ce9b2748b6ac2b994ce98eae820f414b230f0b274c30043aba0a2d061687af481d20aa90b608543418e940e984a982ccc122a1562b7b4c55743ca617ff0f218290c3ba63c610bee56da63ab217dcb5b4c7ce42b327369845087602a6d31d5d36b48254a86d30c01056d87cec7d8d6d698b9187c8c10a575699730822e2aad309490b7d87bec11b61cdb055d85cec190e0c2918838292282d30c010eae858ec3c7608db0b6d87d6c158e1f7b0f9c822e43b321599041e87f643b01))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9530bff963d42dca1ee504f28579411ce0b0f040f8327c153e159f05cf85cd43ae60887064382a1c11b61cdb0b6d8581c158e1efb0fbd90034b41a0b5d39fa568363ca65a950aa994034f81a61e53e7a93152f81b155d0bff85a0cdf4a0a3d04c18787c3b2608cf3a9c85de4ceaa1791062b540362aba53250bff500363caa1d5d0b3282e9410ca5cf50bbb82dbc3b5e083d18e585f6418121f24b9fac75743ca617ff0ede820f4b9ea37b937928ea5c15e60c4b237a85a0c186615830f0f8764c119e1f9b0bbc877cc2f221e6b062b8bd2c472253f9239c51bd62aba17ff0b118226c2be6179b0ac9831f467167cf591c89ba92b9eb1e550b3282e9410ca177705b7876bc4b1631caac7ac20043c921e550aae85ffca5aa1e110488854443a221e6705738785c122e0b170b0087404169208970eb9956d416ba46750b1185c6c3e36089b057987bcc2be6082b05d5859ac2f3676750aaa87d54174a0865188a859e42ece5cb505b35d9d62aba1593063e8c3e28ceb17ff256a949d4fbca77e5387c858c2a4eb1e5505b09a1d42daa15550faa82e9410ca1e310bb382d9c2e164bb50f855a1d62aba1e530bff9bc94c0eb0c330ec982e6c2f361f9b0f79857cc3be60bab044d879ac14461fbd187c52ed615e61ef3188a8232c10561d670b4c82e5410f27cf90ab3556d63caa155d0bff992d4996a17dd0ef582fac15e61ef30fa587f2c2e360acb05158288cf1aa15550faa82e9414ca08650bb385b6416ce1699057c821e4b96b1d673d028559a996b6fa518758e0c495a964b58f2a855742ffe553518758588c2e36089b0579857cc2f561d6b0ef58282c2cd6179b0bee9ccd42daa16650532878c43ec173358f298fc94b52a159305fa82acc2ec616b30b4687dd2aa6b1e550aae85ffc95aa0b610eb09d8d42fba1deb057985c2c2e361e31051185b54f1a976358f2a855743ca617ff0b1e878f43d060a3d24ea9b7543c620b550a6a85b54b52a1d93104c8766c1736179b0fcd82bcc3de615f30ef98262c199617ab0475853ac3d161d2b04d58226c3cd60ad9051182fd4156609b30fba827342f620b2d0f2288fec94516dd58b858222c15e615f30bd58316c2cd6179b36c282fd293ab1e550f2985ffcea7231270b498764c2daa0ba50f189be142e161e430b5982bcc3ad6168ca56ac5e9c159a1de6a96ac79542ffe59150faf8277c3ae66d953a2a99554fb2a67552eca5e356752e4728ac6ac20042aba1cf30b79827cc17e62447057987bcc2be617f304108766cdaa967558aae88e443b420a610b79827cc17e6244715a387bcc2be617f336aac7eac2cb6081b36c285f72caab155d0f2985ffc98aa7de537d285f743bd60beb0bf582bcc3de615f30b85876ac18d6171b0b4d8766c3a36164b06068288cb74a1f4d0aa98595c3a86301104da53156b0aa17feba2ac55742ffe0b5d2fca9fe54b0ab30eb0b11886d42e3642e505798312c94297f95bef29a052bf2b7d9521ca93e562aba1e530bff873cc13e64ae50579857cc2f7a0c430ecd8596cfb09439591c897652fb2b76e52ecac7d342cad6d958bff9d4e4d32a0a430b3a9a6941446519504065a656d92a7e95122399a52a32b64150b8d82bccb0297e95853a93a5495ca6694a74ac5ffc3c866a95334ac8e442cae0acd062f56a56ea8a6b44b54ac794c39e609f330f282bcc2be659e52e4ac596c3ba56c958bff92c543c865895053a942548e2a61e4ac4ac55746716080d37d295112a12b08010f3a829d4111a1e81238a8c3ac436a1e410b1890b928e2b1e5522229f794174a6b44a58ac20042aba17ff34d292b9414460c0d040685c6c3cea0af30f40877ac2d6a17dcac8ac55743ca617ff317282c0c2e0608230b8d8226c15360af30af985fcc39e60c4b0b3582a2ce4296a15aa0a87d5a942b7c1504005c85610024c1506069d054f82b2f4b1ca3879042a614c1591c89d0563e9a1f56aa0ac2b342e7d6415840082fd418827184ac0ac55ac2c1968158aae8794c2ffe77e534d28288c101a1f1b044d831f4eb4977e58aae8794c2ffe1fbd0bde8310c101a1dd30f35830cc3be61f9b0b495f7962ffe0c5b0b2d82bcc2be60c6b0b8d85facf3cb74050511567963caa1e530aa98ea5c174a4444b0f2c5ffc39e609f32f72c2bcc2be6171b35725db962ffe23910530827cc728e15f33572cc6ec2c454ae58bff873ccfb4a09f2b172d3c14686142e58400879243caa155d0f2985ffc3ffe1d730b118ce2c436a171b0f8d8226c15e61ef30af9873cc2a16098b06258752c3b960c2b0475853ac2bd61deb04cd87a2c2a96082b04f587a6c3ab6166b0bcd8273484ca17dd0e9e824f42d6a3f250b4987a042daa15550faa8599410ca0ba50490854842c421e750aba87ec48d0a17e30ff6968a42d660ab92b425099610021e550aae875d418fa1e810ac9918a43c8215410ea085b542aaa1f550b3282e943cf20cb93b2257e962a9a0956b7d2c55742ffe1e830b1e828f4181a478534d256e963caa1e530ee991ca4156608650ad185a4afb4b0af30af985c6c2cb65ea4bad2c7bcc2be61e9b0bcd85a4c8c525d84b4d2c5ffc18d6166b0579857cc18b6089b2f52c82ac14456ea58400879542aba17ff0eb99dc9416ba4ca50fde85ef42b260b9b0fcd87bcc3be60bab0f359fc92994b08010aae85ffc14461f1b044d87bcc2be60bab0b3585e6c2b260c7d3f92c2fd4188209b4b792c5ffc50724ea8bb92c55743ca617ff3aa29ad142aa634971acb9f494a64b17dd23948945c3bd57d258400855743ca617ff1f9296f14147a09830f1e8764c3b360b9b0bcd87e6cea720af30f79857cc3be61cf304c58332c2c5617ab0475853ac3a5608ab04d58226c3cd6218915fd827341446386105fa826cc156608210f4087dd415b21f8105969ff1494521e4512fd5ff163c921e552be2897ec13e23396abe2c7924150a15f10b229fd12b78b08010f2a855743ca617ff0b118d7642e361f1b044d8326c57f60af30f79857cc3be6150b06658772c185617ab0ab5875ac3bd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79bd8ede8278cbf9a5c9d354e85afc2db61649052487aec92396ebd8f299dc74c0ba0ac534b68774c10665c3d361e95d74b67a763d3e5e9097414917cbd860082524114217f1061485ca4165270bd0b6d87dec3d8e48bd973087ce2e17b095305438231c3e4e17351e9882572de7b08010aae85ef418fa69a505fa8310410195b3d8fff85d5cba7a1dbd04f197274d53a4add04df574f62aba17ff0fff85f743bd60af3059f85c6c2c4615830ae785e44ec7a7e3d0ae8874c2fc7b163b20b49b8f611b60ac717305d8f61802426d05298300cb93a3920ad1ec79542b4a2bfb377c948f6100209610606875042a715c3dbc1e9b0f615761ebb046d85b6c2c4e443db3ae97f32f07b08010f24879542aba1e530bff87ffce5ba1e1104888285c2c0209e72b6e85f743bd60af30b8587d2c2a56171b1c18878c42c460b610a6a85b542d061583061982a642ace575d04d88791416ce31c70f0a8266414e216db2ab482de4722e1cfb0f5c55b763b7a09e32e4e9aa742fce6add8b2492b76923a0a48b96ec55743ffe4f5d0fef8ffeca9ba17bd063e9a694e33954dd8aae85ffc2fba606d0ef582fac15e61ef3063585c6c3a36719d0511829d43a854f5db92e91d74aebb425d0b2459d7618060a52a3aec3004a6ba0a49059d8236c3eb63920a9aed75743b7a785d2e4e92472babb09490aae85ffc2fba606d0ef5824b415e6171b05118210cacba0c6905348837c11b61f470b13825743f9a0852ab2ec300412920c290a84831c43a765aa90ec05c97684ba16492a2e8292284bb0b3b065d8236c3bb60ac70e938b642a8bb0949322ec5fc488bb167106145e1762aba17bd063e8278cd34a419d0eef581761802155d0bff9e2743b7a17bd063e97f34144669a50b6d878ec3d765c9d354e8592414927e9d2ace8760418121f6f0bb390672ab3b094905c0831c418521ff10fb785d9c728d719d8fff8285c3fbe419d91c882032fd3b0c0116938300412921f210bf88302418521f970e94874c2d53b1d5d059d832ec11b61ddb05638749cef995c9d8eae87d6c2bb608db0eed8589c138e77ccbc4ec55743ca617ff0bee877ac17d60af30f7985c6c2b360a2305598778aee3b155d05f992b942fe617bd166d56c763ffe716d36b685b6c3d760a87046387c9c174e54ed0b2482924169a0a17208e85d5c199a0b3eb48ec7fc4c4d9491d8600825241412726cb08ed89b43b01411d840083004129252ed257697074c43a1d8105c0831c43d020c292572831a414d242ecb10ec7ffc18120b4d0b775707610020c0104a4855743ca609530fff9a5b43ba608330fe992fb42fba17bd04f192b943d020b810ec085fc414120c2904df85ca41652233104ae52fb610020c010f24825243caa09530fff877ac2fd6081b0579857cc2fe616ab0b2582fcc5e961e8105c0876042fe20c290514829c42e520b290be485cd4152a0a7313c08257414dd4aed8fff82d343f7d52ed8600877045a4d42ed8f298254c10860ab30b399d3b67ea21dd2aa76c32ecd1da1ddb04018749c14a568ed8eae82cec197608db0eed82b1c3a4e083d0b018294a9edb155d0bff981b417c617bd128b8266ab6db155d0bff8316c2cb60af30af985c6c2fd63b4705115b5b63aba1f5b0aed8236c3bb6162704e389f6c14a5696d8f7185b8cc0d9716d849397f3410060a52a0b6c300412920b270f938329c11b616db0eed82cec15b615bb0b2482924e4db1d810404989b618e20c28a136c30042c4e15270e938236c13b61ddb0fad82b1c11f60cbb0ec09d5a43d821648a836cd3ec1271606d8aae8794c2ffe17dd3dd6877ac15662516abd6c2524157638731a685eeb62aba17dd0af18cd3417d573ad8400879242aba1e530bff87ffc3ec614e30e7185f74a05a16bf0ef582fac2fd6081b057685bb413da1fe70ac787efc2ea6156d057987bcc2be617f30fe5831ac2c36171b0b4d8766c3f560b6b0e8d82f2c17e6162305118764c9e5a1e81205682f7c4e6a1da11490820343cea1d42a056c23342a7d7f2dba9682522be5b0b510ea88750a9e5b080106008252414020b81221682ae43a860b2f0ad1958b417be1775064682544c25a1d813a96c7d6c15b608db0b6d82cec3d7616490524859c410120c28b096c576414120af5052485a84167608db0bed558b610021e552516830342f0208412116528b610021e550f2087504845b1d8305f2821e2b85b0801053082034181a088d0f20858c2885b1f4d0eab8a4846719682d8fff8ab42905b0b4d0e9b5c0b62eca0c76a816d93343ca5602d847185d8cb5297fcda2e687952bf9b1d5d0f638249cef9b083d052987cf410a547cd846d82b1af79b14f50ec056f363aba1f7b0f638249c8d9a2e61041e8584c14a55dcd8631855c410a616490e938776c197545cd8f1285554144959cd85a39a73611b60b3aa4e6c2e5413b23e410b6d873ec17f60a870bfc85cd42d721d1514c08cbc28d9b1d5d3ab48b984137a1652a566c79543ac21f69054458b363caa1da50fe25f33613320c63059c8214c11f609db0a9359336b52a155328065e3363caa155d0f2985ffca31a5a9506598554c692e500d061e8fc94971a15930ec982acc2ec61f63055192b24147a09a30a9e8288c116e17d710da82f5c3e360c9b0b3687bcc3be608ab0ba5856aca89a0a972f269302429aa5428af26c795412a617ff0fff8230c2dae08e919c082f542db60acd0ef2858543f8e1f270f53826e43fa61783050e822caa89b09530eb085b5c2c12157119c0829242db60b3b0b9d87aec2f760a87046387c9c11b61cdb0fe98791c2b0e1d47041398512971b1e530bff8766c2f361f9b3a9c82bcc2be61df30bd5853ac11361e6b051182fd413660ab3059687dd2a31b155d0f2985ffc16ba6f250419981d42aba09530bff8588c113615f30bcd8564c3b261d63063e8538c11c61ea319c585f5c116e0bd70b369ec343ac216d70b048ce04149216db059d87c9c174e08db0fe982d1c2b3a1f9504d691c36131a1672bd86c7d34152d5b0d84a4879542aba) (ReplayFast.packedGroup 6 0x17dd2816877ac17d616d5043282bcc3de6170b0b8d8566c2c460a230b4182acc3ba617e304198560c125a4353059f8573c14de16ef18e3826642db61ebb053d827ec3e4e1f790fe982c442f220a5105d985d5c18521e310ff8825443cd143538bb98b00429da17270f938736c2db61e07051382b6c3ff6515324a9c5d3c638e09aea8a9d594cc2a70c010b4282d3c78ae398705ec8b81c3b015653a32983024639546538b5282f646e4d5a538eae8254c3ffe1fdd0b918328c2fa6097f0e7f853cc17fe64430af785db4a0a608e305df858241492354b06525414e12921e550aae8794c2ffe17dd2816877ac10ca0af304b785c6c67021623051185b6c2d060ab30f5d827ec3ba615830be7832fc13325a130fbc8201c180e0a51046d8736c18521f5b0b9d89b1afd271d5d04a987ffcc4261fdd0b918328c2fa60b1704bf873fcee3a4a13214982334197d42938600825242c7e52d5054994da42c4e1e270a938749c11b61cdb04ed8776c3eb60abb0603823ec197616490524826c4923a0bbf35898278ce88615eeb589c30043caa155d0f2985ffc2fba789d0ef59a5b415e61dd30fa585b2c2a560c6b0b8d8588c14460c3304998560cb47a17cf2d09825bc134a1e45048c82a6416720b8139b45684e13321e150ba25284e29da1ced2f3e858fac4271fff2a719338cf02668130f3385e3c29da1ced2c8a8223af0271fff0bb687efad0271fff3cf19804ca0271f6d057f5804e3ffe64430b779df8c11c64fe38f36826faefc71e550aae8794c12a617ff0fff85f74a05a1deb043282bcc14de171b0b118288c15661dd304198560cb9c615cebcf1c55743ca609530bff853b42ada1ced3e21979f4c8861f6f0eef85d8c11c663630ee985f742f5e08330ef582bcc2e3616230ac182b3cb9c71e1529218c71a99c71fff0bb6821faa9c7094904a987ffcdac60aed0af6877b43b1e087f04ae8231c2db61f3b049382924fac60aef0b048ce043d7e0c6f31b185dfcf13a1dbd2fe658d8e3caa086530165f58ec886443d0bbf5b58e18021d5d0f2991a8c14321e190ac785604f7461e0f32219a5b43ba608332b3182924117609db047d8adaaacc709490aae8254c2ffe70630bee981b43bd6092d057985c6c1446084315b582dec11b6153b05938569c2a121fd30634829a42ce5706384a48278c2d1e080915b582dec11f608db04ed82aec11763f2706145ee8e3ca60953056295a8c2c12168f30d19e27415c61dd304199e68c114a1f9532d1c7f4ca1520b26bcd1c581c120e08db0b6d82cece4061648b0d1c7954c05a08650b078adac530209151f5555a8e1492354b055251a8e2aba1d5d0f2985ffc3ffe567d21a18285c3f7e0aff3b8e9910c2dde4e23052482cec3e7608bb046d85b6c13b61f5b055d8581c158e0b270543823ecbc466d230ede85ef416c6083d05118774c2e361f1b057987bcc2c561d2b054296df2da4709490f2a875743ffe502d39e18219418520a6f0bca832942d4a173504a285f6440cd5e238fff9308c3fbd4e2384a4879543ffe1ff10b04826fc11c6602d0432829bc670216db0f5d82a1c3e4e73c306145308e10020c0104a4829241676173b0f9d8236c39b616db0fad82aec2ff61607056382c9c17b60a873661830a4e7866f3d30e187a0418e22386b9e1c79542aba1e5304a985ffc3ffe17dd2816877ac10ca0af3053785c6c122a0a230b9a82acc3f2a74ecb0e1c20041802155d0eae87ffc3b7a17bd063e9bcf4107a69a505fa9c6743d020ab50bab8770458561d810fcc85702d987155d0f298254c2ffe1fff0bca832942e6a16850a8a878543fa615cf06598774c2b0616230b8d87c6c11360af30f79857cc3bd60bab0b3585f7418fa6f3d187c50d0e2aba1e530bff9e10c2fba1deb057985c6c2c460a23055982d34f886644336218a3843caa1e5304a985ffcbcfa1dd32816820cc2b060865056785ebc3c2a33812921c5b6c150e1f2716e55f10e16fe5e7d0f1f5b10e3ede1cef2d865d10e3fe20c09308e5910e3caa0ba539d65e10e180209490aae875743ca609530bff876f42f7a0c7d051185c6c3e36089b057987bcc2be61cf30b15874ac2cd66503373e979f4aa0616e304f18538c3ba61e3f0bdf820ccd9060809050495c0c82da16490fe982cec2e761f3b0ace8236c39b616db0fad82aec158e0bdb0463876041852083d04ae87e642f6a08a90ae05b20e18021d5d04a982924167608bb046d8276c3eb60b47056382c9c11f6083d0fe98240c8efa08b93b81c7e643b01570386008252412a6080905049700c82da1d810fe987d6c15b6159d046d85b6c3e8e1ebb227e5540e150a6902b281c792417925e7d05a68279ad2071e53373e979f4e7fa1e3f0ef79300c2c920a490b0487fc42f7e0ae30ee9820cce40616db2e018c902e40709530f5d82a1c3e4e78fd0fe95700e180261fd04a45300e18021d5d059d822ec11b609db0fad82b1c11f6083d0481822e43e721f99148057ff610021e5528368d3ec2f4a15310f1c824c42c8228fb044887a62e7fb1d5d0f298238c16c61dd30419935f4a1fa65fd207e82922cbfb0c0104a49ebf4bdfa14ef060487fc43b0261fd8f60831c47d622466af7ec3004923a0a090f5d876042db61ec112335ebf6129209530fad82b6c11b616db044387d1c3d761f270fe99e3f429de159d0404913f64276095cbc7ec25243fe21f95061482ca42e6950fd8eae8592481fb0b3b045d8236c13b61f5b0563823ecb6fa083ca3bec567415ea09acadbec3004120608b90f9c824643f32179915e38760417b209aea6bec254c3ede1ddf0b0482924167608db05a382c9c3fa6159d0fca826b4131a20deaf3ec57d4b6196e7d8fa68ce34833a1d56ab3ec79242aba1e530bff87ffc15265b1d375e85bb43dda1fe70fdf85d4c29a60bdf2fde876f42f7a0c7d3cde9aa7414464f6d052485c6c3ee20af30a75874b2bf7b155d0bff85f74c0da1deb0bf582bcc2be61fcb06358586c2e360bcb2ee68fe842c46086f2b1682ae419721f4d0edc8f6843aad))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88705438236c2db60ac72c8d5f46e3eb615db046d8776c16f6551b84e39206aca3716712e0d5146e3ca6491b0bff5646e3ef6691b84939206a923709f32572857cc3c865c94a08dc2924923a0c92af0dc30042c4e1d27046d8776c3eb60c27065d8760414920a0906048324aa4370cbb2ff58776c3a4d7c1b8f90874c2b8371649360dc2cec11760cbb046d8276c3bb60ac7047d8749c90371d5d173091b3414a61f39047e820f2bfd747eb04a95bfae15e615f30ef58316c11362a90a3f5c7ecc5b217beb8400830043caa155d0eae85ffc3ffe16710b2482cec2e761f3b045d8236c39b616db04ed87d6c29f617fb056382c9c18760bbb0f7d8301c2d4e1e3b0543823ec2e6a089525d582b543eaa796b05d2821948ad61f7f0a7f8285c3d6e0b8f058f8557c3f7e16ef053782e543d721f2f1e8b8573c109a34db2ab5824642f320b99041e876043b7a17d90ee085f743e722c1d04c18280c2c461fdf0f8d931543de617810415879e2aad70b39049282d128ad7084d2cb55e5ae129e74caacb5c7954174a08650b0e82aa459c22e910aae8794c42c25c6b04ee8274c2b6e1eef0b37979f4172a154d041f9beac3d7216cd1e8b85942b8d728e104008557488d608b5065a99d2a88d70aa90aa69a0b4bcfa6fab2f4587d342ca20b4d362182e54562d6fab86008757413020ac13dd58f62c2f5d7bab901587a14124a0b38a5d5c7ffc62c21fff3a65924ac3efe14ff050b87adc163e155f0fdf94cac109a1e490aae8254cac96772b0fe9820ccbe16359705ae85f24b52a171d0400830042ffe1fff05548fd5c16220af30e798772c167e0b910528821442eae15cf0ec08bd2c13061dc10b118c3ac3d021f1b0f18832643de61751041582ae414f1772b8fff832cc3f2a0c552d4a85bbc3e5e14e30fac897eaa6571e550bff87ffc3c0a09050e8287cbc2b9e1757042687644ac965a8b04cc829ba92571e550bff82134dc561e0504828741492956e2b840085574945608b5065a82fbc14be0b5f0a6f99d2a94572e9135e59732c3fce0cb7063f85874155270bd0a9f85ffc119a0acd0e8682f7c3aae08b305518764c3b36179b0fcd82bcc2be61df30e79877ac11361e6b11c896f2ef3ca1622b5e5c79243ca617ff0a7282b943ece1fd70f8f9f32c155270bd05888587c119a0acd0e8682944183e0857045987d3c15461d930ecd82e6c2f361f9b057987bcc2be61df30e79877ac1056089b0f3588e44f3ca1678be65c24742c3d5ccb8aa685cdcbcfa2b8cba65c7ffc18ee1d9f0eff82bfc3dbe084d286582d34f88550cb8f2a8254c2ffe1e050482874143d5e1fcf26a582b5ace97085f0466824742f3e0aa9385e82fd43a1a083333949a69415464784b6a5c2d34107d4d4b862a876446955554b8aae8794c3bd60c5b05ad88ce42fb9494bbf2582aa46162095705288765afc9709530a8e824743fa60c550a975592e3caa09530bff87ffc3efe14ff0f5b82c7c2abe1fbf282587814120a1d050f978573c2eae0c550ec8874c43fa60aa90efc85ccc2ef1504b8aae8254c2ffe1fff34c58766c2f360af30af9877ac1136162305119d62c16ba09832d4a82cfc2b9e0cb3052887f4c3e3a0aa8bac5c254c3ffe5f0b1388820cc66621f2eb4c5c764c2b2609a332855462e3ffe0b3f20c5c2944163a0aa8af45c795415aa08650ad782f5c10de5e7d05a685ebab5171e3b04fd82a1c3a621d790efc85cd2851709490594874542c9216b9059d8236c29f5648b8b0e825728917090316795e22e3caa0ba504329b10c670217aea845c254c118e1f271a9882572be176f2528165bc2e2c3a70bca785c2524e61616db0f9d8292418d20a690b9a8b41c12b9730b84a482a1c118e17350b3482572ba174d0b0b6d90da29a170953054387c9c472d650b8fff8758c16ca5b6d3e059242ea21608feb885c3074e3d1510b8aa687cfac2170c0104a48221c150e08db0b6d87d6c15761f3b2305c592414920971322e8760294170a49059d8236c2ff616071e365f02e3ffe7e93061a858d4b4a65bf305768563c3f7e2a010a7982c9c3e4e0ca705bf8236c2db61ddb322182cec2b761cef0bb691fce2c926db3052456fce129209530fff9dc74c1e61ded05f68205c3b1e087f2671853cc2efe64430577987cc11c61ebf0b0482924b39a1eacb0f9c79542aba1e530bff85f74a05a1deb0b6a8219415e60c6f0b8585c6c67021623051185b6c2d060ab304fd8774c2b0609cf0e9f82664159a08cd0fbc82d5c2fbe0b1111c8854c2c1e70c010eae87ffca6e60a190f0c85e3c29e62c010aa785c9cc8861cdb0f078781c1149537384a4855743ca617ff3ae99dacc29e61773160082c9c2e4e1f2706538236c39b616db0eed82cec2df61e07051382b6c3ff615bb0b24829241362491d36d990ecc2f7e1def044b9a5b413c61dd3055f85f743bd617eb0579857cc2a5616ab0b8d8592c2c4616830619824cc2b061fcf2bd9855bc9f6726c70538830a2af671e5504d287914148a09190f6287de417aa179117a582b5a8767644326d98238c29dd6db3b7e9825229b671e550aae8794c2ffe17dd2816877ac10ca0af30b8d8588c14460ab30ee98560c92a6338130a95dace3caa155d0f2985ffc3ffe5a33057f9910c2dde47330bee940b43bd608650579829bc2e3633810b118288c2db616830559873ec13f61dd30ac18573c167e09990fbc82de414a21eb914c08c5c28e670c010eae8794c12a61fff0ede8238c16c609bf0ee98582410660a49059d85cec11b61cdb0fad85fec2c0e0b47056382c9c180e0ca50b52820f43fa6168505d9826b4154209630ab88e6aab467094904a987ffc15261f7305b987f4c164e1f2706538236c2db61ddb059d82dec15b61ec70add859241492491d04df93f4c13c616ef37e9da47464814fd38aae8794c2ffe1fff0bee9e2743bd6696d05798774c2e3616230ac18573c1802756917309ada2eba71fff22e985db4a02545d385499910ca3a608e30bb687ffc9fc551d384a4879542aba1e5304a985ffc3ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd3062d82bcc15d67ea705a6878fafd4f15f5317287ffcdb0e092d063655a9e4722356ab353c7ffcca360afebd53c20042aba592915fd85f741272153905ac924a2f94f155d3acd941b469f60b590a9c87c642fb944a784a48795412a617ff0fff94e1c3bca17d50594832a4122a1d150b8a87ca485161649059d85cec3e7608bb065d8236c39b616db04ed8776c3eb615fb0f2382b1c164e15a705ed8751c104e1e3b0463823ec170e1d270fe9832ccad8e15f53d13824143a0a15cf0b668765af44f084d21139c89ca44e4426b913c7ffc85b552278fff82d34163d422784a987ffc29fe2ca704ae857342f6654ed37635109e169a0c010eae87ffc3efe1eb705c78557c2b9e0a6f28e39cf1ca9da1fe3041e8580c2ca61ebd04de828342b827bccb9e3c79542aba17ff0fff82bfc10ca69c734c596a542f360b5d0af997c2c1136262ab4e3c7ffcbd8e092d04365471e3ca617ff05758c4ac2dd55ec78ae69bb1e185a0a2d0eda8558aad8f1e550bff87ffcb68e2ca70fbf853fc142e1eb705c782c7c2abe1fbf0ae787f7c120a084d0600875743ffe085d2ba387cbc3e8620df06028244c3fa2083d0ec087e6410ea15c0aba3c7ffc42e247478bab87534167d5b478f2a85ffc3ffe15cd242387dfc29fe0a170f5b82e3c163e155f0fdf826fc2b9e0a6f0fef82414109a1d5d0fff9891c3b5a0aff051687e8c107a1fe30529875f46d62097d0ffc87cbcd70e175705c6874c2c48f1fff2e239206c15fd5c478f2a855742ffe0865313496a546ea20b5d237a8560cbe15484785ce82572e08f08010f2487cc42b6e0c770400879243caa0cb10580823243a6e0bd704329e332d70f1fff2203885c414d95387bccd9496cf90e418705a69b61e2ce2161d0b2482cec2e7608db0e6d8791c177615870ea38209c2b9a64e8a0c3c7ffc15fe09bf0ed687f7c2ce21649059d85cec11b61cdb0f238751c2b9a0b3f0ada82c7418597c87860087ffc125a425b3e5d9f3ec14121609200385cd4112a4d070a7f82e3c163e155f0fdf9466c18e216490f9d85b6cf60e084d2f035ec1e3caa17ff0fff87814120a1d050f978573c2eae1f910acc96a2a9a0f71070638859243e7616db046382d3412a6537b2bfd5c41e12a6595b209d87f4c2a3a493aaf03c254c3ffe0c710b2482cec2e7608bb046d8736c13b60b07061382eec11f658070f978595419661fb32bfd857d410da440785759bfac2dd5580784a9831543fa656fb2b5d85c741551400785439256c2db60c710f9d85922eff70851055455fee12a656fb05e983154b2b60c710b2485cec3e761cdb0b6d82eecde161e550bff87ffc3efe14ff050b87adc171e0b1f0aaf87efc3fbe1f2f0f028ffec2eae0991055482c74167d56fba09d831c42c92173b045d8736c13b60bbb0ea385a9c11f6587abe7dc254c14920b3b0b9d87cec117608db0e6d85b6c13b61f5b0bed82c1c168e0c2705dd8751c2d4e1e3b05438231c11f60b870b9a8225486f6637b04a982f4cde15537b8fd998deea5361fd2a1bdc30043aba09530fff87dfc29fe0a170f5b82e3c163e155f0fdf9beec3fbe1671353d87ecc3fa6171d05549a76c107a0b130fbe85954ad765b3b0ec05a9ee3caa09530bff87ffcb0f60c5505399656c3e5e09ad0f028ffec2eae09910ac6874c2b0f70c010eae8254c3fa6413b0b8e82aa4d3b60ac110255beee2bea7ebb33dd9656c827567bb8f2a8254c2ffe1fff05c0831c411ea09ad053987f4c10da171d057585bac109a3e8d055482bcc2be6175705888312c11161d05147d8bd2c3c617ebb84a987ecc3fa654bb06389aaeaad770c0105608c3c416720b250f895aaee3aba171d34ed82ed4107a1cf5309d5f2ee164e416d046d8282416760a48aa5dc30043aba633b052482cec2e7608db0e6d87d6c2fb60b070ea3876042ce2171d34ed820f4162608fd214d85952b6771d5d05ca87f443e2608fd0b5058cee18020a090b04876043eb614db046d8736c16f61707051385954eab61f12a49dc300414120cad20cd584ee2afa0a0ca09dc300412a6725b052482cec2e761f3b045d8236c39b616db04ed87d6c2fb60b0705a382c9c17761e7b0ac38751c2d4e16470463823ec3b021fd3041997f6ca5361fff0a7f8557c9fb60afeafedc7ffca5361f7ea7edc7ffccfb6529b05c759f6e3ffe5bdb294d82c7ab7b751db294d859c42e3a43db055458f6e3ffe0b3ea1edc5ffc118675db0528876443d9975dbb4ed933a43cc61e2d045982c3418e969db96048298c3c5971db8f3187d12a3b71fff0afa82bd4135a16710b8e8227410da0aeb0b7587bac15e615f30bf98316c1136085b3e6d90b6e815a1fbebe6dc79543ca61fff0ee99e36c8eb60ba504ce85bbaf1b71e550bff87ffc172a099d0f97878142ffe1fff0f978250c3f86554b28c58260c2b9d475b8eae87ffc2caa099d0b7787d8c3fa21e930b5082a8c10721e2d0eda820f2eab71dd916a05556e2aba1e5304918548c3d25595b84a987eccc2b5495b86008221c6a820a86b0adc300412a6725b052482cec3e7608db0b6d87d6c168e0a870ec085cd414e62234b92ddc66c1801525baccd94e6cf0b5425b856387b1c138e08db0b6d8776c16761ebb0aed9ab72f0b7479b3d4d9416cef36499b30cd5416e3aba6f9b2a4d8768cb1360852b7cdd786cd53a3f26bbcdc749c3bb60cbb1f9351e6ec21617350b3885924167647cd290d54e6e129217292e0d50e6e18021d8121369f46adb370a4b26cdc7bcc3a15759b84008d3ec3d0217190a9c5e66eca367beaaccdc31c4b835699b8bd18331293370ba33d4d5c66e1412519bbf9687602c33725310eae5066e3b02095d106887d6add371f5b0aed8236c3bb60b7b0b139546af53709530fe9859c4164e69cd0b2454a6e2a3a2daab14dcbd2c2a61429b8f7a8bc9af9370c010f6d823ec3b021fd90f9c5526e107a0ac7046d82cec7e4d589baf0d8f944116637ab055385a9c3d4e08db0e6d85b6c15760c270b9d91fcc82361648bd8dc7dec3d8e691ab58dc5cd49637) (ReplayFast.packedGroup 6 0x9e10ec057e3e2aba17ff0bee9a63c2c460a230ac1879243caa155d0f2985ffc2fba0c43043e824e42d961ecb0579857cc18b609ab0ee98539439ca0bd4b4c7c20042e36089b0579857cc39e61ecb049c854e416b23b5abb47c5ffc13060b191a5851a3e10021deb040d82bcc2fe616cb063582fcc12727c8f8406948f46fb56c8f85299923c2ca5748f85299c23c2ca5648f8eae8254c10260a133c3b5a23e15b629a73d8d5c23e3aba09530fd182e8c107a1fe30fe95bc3e174631b0a787c75743d8e092705298594c14263e60ad87c595c2d9a1f9ea587c589c2a4e08db04ed82b1c11f6790eae87c254c963617350b8a87f4c164e56f70f935e43e5cc2560f3ab49243ea0ee1f38b887c206c5db617f32087c2fcc43117e0f860087644b5161d310acc8de9aac1f1627371e830043aba09530b138549c11b609db058382b1c164e08fb0fe987ce4117217150b9a85954f01f15d90eec97edad01f1f99041e5203e2ffe3e7b052b5403e129209530614856ec3bb60ca70fe982e8c143a082cb3fbc5ffc11861f7b05e388caad7ef16270e938236c3bb61f5b055d832ecd5b95df78aed8f0ac10794df7bf1e856443a6155f7a87b8215474ad45f78ffd8281c3d0a1744b4fbc24e4b6d20801049c8e12ce4ed41f7ad7b85922fdef6af70b2457bde2d9e0b050a9753bde15761ebb2b7bc236c2db60b7b0b139cbdab5ef4fb304a45abde12924369222e5cbde3d8e481aa97bc2004a0da34fb162387b62b9ef154d042f5b3ded836777705245d3de3ed20c88aa7bc5b6c15b629a6a27bc2e543e4978f784a98231c3e4e1fd3050e8b6aaa1ef094904a987aec118e1f2706148972c12b9777784a487fc47d625bcca3bbc2e54e0ce5866adbbc3094fcc262cca5bbdf5dc3ca973778f2a85b5cbaee75773ebbc7b54eced5d778f2a82a242daa1e88babbc5ffc3b16178b0fc582bcc2be61df30ef58226c3cd65bcab0bbc79542cca6e76bf3bc30a42fe21d80b73bcfc94df4a21b4bb3bc79543baa20ab062d8fa14e1515a77860085b8417c21d80b93bc55643d0152778f298274c2ba61e170adb8c92c58d62bc8ba3bc757412a6161306099e1de107a1da30fe95a1de3caa1f69120482622a0ef0c010eae85f6417b25fb7bb81820f2df6f1d5d05cc85e64f936083cb3dbc2d34109a6bb72ddbc5534157d6bb78f2a85ffc3ae62161329b82524d36e0c29055d87aec11b616db059d82b6c966e154d2d9b5a6de12a643690b6d828ec14f61d07046387c9c174e710b37d385f54b66e425b3f96820243b3a4b370f3482574167608bb050e8236c13b61fd304bd82d1c11f668b70f0a9fe9ce66d68b78f8a855c4fe6d70b78eae8244c2ce6177d04d65fcde3e9a178d0be8856343ca216730b568244c3b9a5c84ad9bc24fc3b5a15dea59bcb484180173378eae99264cf32178d0be88837c1226083d061c8e3c4167165378f2a85ffcfece72172d6b85414ebae2ce10f24825243ca65dd70b7687bb43fce0cb7063f82f7cffae643706149be9c3c2a086f34c58766c3f360af30ef9873cc3bd609cb3d53590de18020abb0f5d8236c2db60b3b056d859241492157139ab5ff5e12921ecf0a9f82b34183a1d572dab82d8418520abb046d82cec2c9215710437854644762698aaeebd375c98ae7e16a6ebdd65c822d75d78400855743ca617ff045a832d417de0a5f05af85e7c17ea69a50635859ac3cd60af30af9877cc18b6089b0fcd8fa9ab5af08010aae8794c2ffe411723ab822d4196a0bef052f82d7c17ea0c6b0b35879ac15e615f30ef98316c11361f9b0ec98564c9eae69a513538588a9eaf1e550bff95d5e3a0a1f4d052b51d5e59c228e12cab56d5e86d216db04639c7a2e6af086f04b887dc4d3161d8119208766c14121cef057985afc29d61ce305965655e129209533fcb855c42c920b3b0f9d8236c2db60abb0afd85e1c108e0c2705938569c185216a9350b83074143a165d0f0687f4c458e1f4d3a2b5315ed05a5e7cba2bc20043c9273e91a78979f42e7e1de70f98832c43c020b010ea49e332ff2f09490f2a85ffceb2e1e050482874143aaa69970566830743b2e7f17061490da49e1616db058a9422adb2f1eef1983856faeb2f08010f24979f43d921e010ea49c11ad32f1e550bff87814120a1d050eaa87d3412921d5d1a788765cfe2e0c2921b4964642db60a7b0fc38291c118e1f2705d385e7474ae1e0d2acc992647b0e35270404821a43e860b3b0fc6859cc11b61f7d0ec3827d2fe2f0c010eae82aec3d7608db0b6d82cec16f60adb0f6385924149209710fb88760464821dc10504822843f2e1557059c8cc1c39c61d990ecd820f415e61dbd066582cacf9b141178aa68577afc2f09490ab88592416761f3b046d85b6c15760c293ff39a85ea116151527855c85e12921e55056a82194174a4ce72ff385e7c3a6e788b0bd787dbc2db61ebb0543830a42f2a17350a8a9422cffcf0c1d0aef57f9e100209490aae8794c2ffe76e7045a832d414be0b5f05d785dbc17ea298119c0831ac2cd669a50b6d82bcc2be608430f5d82a1c18b6089b06148588c2f2a17353933878542c5e0ccf1c308894aedcf682d04a4979f4d886086f19c085b6c3d760a87061485e542e6a15152845830742a7d4ce784a4856bc3ade33810b6d87aec150e0c290bca85cd42a2a508b060e8587afecf155d0f298777412461523056985b4c3da61d170bdb82b743ea60a3f0b498766c2f361f9b0579857cc3be61cf306258546c1116089b0f359c59c3e9a14d6b8b3c79542ffe1d0511888ad1c14465c2d0ea15399eccce0800bb33c79a444a25fa6b333d4aa4188946678eae87dec3d8e24673aad9c4a2e4cf09d9059c8f9042db61cfb05fd82a1c3ff23cf10b9a5519e1002506d1a7d855645175586784a487fc4172a2404b833c25243fe209d919b3830a2ff4f1d13250557e9e2f2a1f12b7d3d742c143a4f0abbd3c25243caa1e530bff87f24145244a704b9855cc3ae615d5042699a9cca360c770ecf877fc13fe094f044b87b7c16fe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x583f2097910bc101948bf8bb887ed43c5950bfbf14822e2c17f0c770e7685b5afe7f773f0aae82fcc6f723cdabb9fc557439e60bf3057985fcc2e361d9b040d8564c3b266801051e8d762fa7f1e550bff875cca4ee324b0b8d87c6c11360af30f79857cc39e6099b0f4d85e2c2f3621890ac98be2c3b254e3fa8b78208aec7f151534cd558fe3caa17ff0eb99556c6b721d9b042d8d85415e617f30e798312c10962bc904c49f2bcc7bd543f847c8c62ac87f0b950452510fe29f615fb3e6f560fe2ffe0c4d3b1792f7ae07f1765358d540fe6316092eb01fc77ac2fd60af30af98762c2c962fe4bbefc55343c3d57df856d87dec3d8e756917309eebc3e714bdf8bff831343cea080cb1efc59b43b7d43dfbe5782622fbbf1e53236f97c7c3b26390f0f518774ca252165b04ad82bcc2be617f30ec5827cc3c964eaebf6fc55743bba0bdd0e8b85edcaab61df7236fc79543b36085b117382bcc2fe615690e798212c81517cdf8b5c85fe2b9bf0b6523335b37e1446084306025d37e3fa21d80aa6fc2bcc39e62408a26fc55743ca617ff06258292c2c961e4b057987bcc2be617f30b0d85c6c3b361d1b0bf58256c14461623292f9bda4c6bd735f8ef58316cded1635fbea78760c2fba0c330bde87a4a9abf1641051087a02aabf0c4b0b258792c15e615f30bf985b2c2e3609f30bf58256c2ffe20ab05118588c2aba2e7b12bd941b28cbf5df70ec05e97e12a60b0f0ec78793ccb45725f8b119497e3ca6785f0bff5097e6ce26c5f04985717e80be585eb62fc79247ac21d51224f8c76c46a2549ebc2fd017c44a5585f8f2985ffc2e1630eb05798560c5a2d405f8aae85ffc1446162306218a76aef3f165b04ad857cc2fe609f30f259727ad73f0c5b052d8596c15e61ef30af987d2c2d960acb04f985fac63b674eeb2cfc5c2cca9e794ebccfd5a7c41560c5b0b2d8256c15e615f30bf985c2c13e61e4b274fc54c4b93e0930ab4fde53c2a620931254f8c76ced1e5f8ea54fc5fac103615f30bf98592c17e65c9f84008792411221f1117bd5527e583a25610be45127e10021e490bf58206c2be617f30b2582fcc813f17c912b087a02be3f1deb0bf58206c15e615f30bf98762c2c960bf327575ac7e2a620931044887c4451f5631f8bff87ffcaa3e0b8f06478253c17fa3e02aa8fc7ffce23e74a91df582bfcd23f0abf0466878fae23f17ff0fff8557c10be1edf05fe823342f3d4e1f8eae8254c3f460ba318355187e12a61653052982e8c52554a1f84a48254c2b3a1d9d0fe9830a417466728b60fc5d9418a54c1f84a987dcc16e61fd2b20fc20042b1209893d578308458ce0c4ab80fcd98c1911501f8f248794c2ffe1dd3062d8256c15e617f30b8585c6c3c9615310b1185f24112225d0b9f7c759483ed53ef86258d65c15e63a96bef7c79542cca1fad19e2537be2ffe1edf05fe82d34eb9d45ef8f2a85ffc2cca0bfd3aeb527be12a608c70f938dd1ac3df1e4906258292c15e61ef30b858762c3a16093123b782622f5df0c010f7085f843b014aef8b6d9a23ae5df09990f0a983bac5df1f4704638236c2db60abb2677c7cece75d74ef8a9c820042aba15312a339f29ca5ee164105ae87a62a1df71e90614583be13b20b950b9a8221c150e08db0b6d82b1c3ef634e0a3b7c56a43da17b6f8f2482e6c6c2a1ef30f14822ac2c29636f8eae8266461e208b9059c820f413b21f3d22fb595be3aba0999187882ce4107a09d904b1917daa2df2eb90b8d585be1002155d0e79877ace95d6e6f9870939be15761ebb0add8236c2db61ddb0b1387b1c194e542eb937c55742ffe0c6b0b35879ac15e615f30ef9877ac11361f9b0bee8b8e41445586f93fd8301ad0df70af132b521be3caa17ff0e8287584e6ed406f960082c9c3e4e0ca7046d85b6c3bb60b3b0add9cebaf75f0c013c0787572d75f15d90ec052ebe534e73af8bb69fbdaa75f099d0b5658ebe129209530b7287b942e696daf84a48254c2bda1ded060b8763c12be1e7f0ebf82d5c12ba1f4704638236c2db61f5b132b9ec6a9d5f09893d5785622ad5f1d3115989ec6a8d5f09d9227b5eabe10021e490ed882ec46a7172af8f638b9849e1d62afb74d93bdc895d7caf8400879242de223d8a657cb7643d0174af8bee875d43d0164af8b1087a02895f0c0104a48a69cf85e6ecea457ca69ce15f1f5b056d8576c11b616db0eed8589c3e4e09c72a1755cbe2a9a1f36b397c5ffca25e2f4b06258592c15e615f3063585c6c2fd65bcabe97c553439ed5d2f8f2a8775441560c5b0b2d82bcc2be6170b04f988e441261492f8b138271c9b9d512fae67824c2c25f5e2f0bff504be2ffe4e2f2f17d146c3d0661e4a717c8624e45d762f8635859acd34a0af30af9877ac18b6089b37b45c8be10020c0d040685ad466557c2f8e769b06ab85f5e4f0aae9c93c8d1e17dcaa17c2db4859d642fbbd399eda885f167514605e0be2cea17dcac17c757415761ebb046d85b6c16f61ec717309d5a43e721d991ac35df3e180209492ae7831542e6a1d150614877442f3a1e690e98937dc2af23af0aee7c7ffcf99e0a16a6e7cb984d91d75cfbbd39aedaab9f094904a987f4c74ae0b15042a9f83c185171cf8ace8315410261672a0e7dba6c9dee6c1b3767dde9c14922ec7061455b3e534e688f0fad8576c2db608db0eed87c9ca59f162704e390b3e5cc2748ebe67c55343bcd5ccf8bff85c2c11160a8b187582bcc2be617f30ef5859ac153679e4b867c55742ffe774f34d28288c101a089b063e8e8aaee9f155d3bf287ef46715474f8f2a855743ca617ff0b329f53c2fba17bd06219e13afa9f155d0f2982d74147a1d43055987a4aca9f0af3062d882aaf29f170b044582a2c15e615f30bf9877ac3d960a9b1dbd5793e2aba17ff3d278588c436a089b0e9e8a12af49f155d0b1e878f47c0e0c0cb927c5574f89e1fbd043e8bcc2f89f155d0bff8288cd34a089b0406857cc2cfa21b0bc27c774c18661e92b427c300429c27f8eb827c2bcc2be6170b0b2598a6aff1f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b0b3582a2c942a0c0cf310c85c416c2555f17a5970bccb3e799f35cf882abd443154d65106a8862e0a1d4ee510d1bfcc55d8a218f2a85ffc3ae67f78e910d0b94fbca5c7ef110c5ffc3b360b9b0bcd82bcc3de615f30f0d8222c11366b1f67e063086100215317280824c3a84308010bff82c2c1116164b048d82c6c11361531049888c44b93e1d83041197cb43a861e812b53b4403c04308010a9c824e53f82088b0af9859acf91d9fc18400854c49abe0930e7e0c760c2c458fc18aae8794d26821ea571e08248c2da61ed30bdb8535c3bee1e550bff85d942aca1dff0f37875cc3b267edf2a6f8766bc78308010f2a85ffd238215050e82827542baa1d55042b82a5c3d2e1d570fab825942eca15650fcb82b5c2f2ec141307f9e324fb7e7ddf347f85f043f8216893e7f87e143b2591c18426879542aba1e530bffa5b04160617030adb87d5c13ee082351a087da42e362eb95b4065b063caaaac10feb8215c16ee1f694d6085d9509019ac18b559537d1501aac1fda0bd3043d2e1d57766085d9415ae7f3f29f78af242aca17973edfb730612ae08cd0f2b7b3063caa17ff0eb985d9415adf4c18f2a85ffd09820af76260875ccf1fdc4c1d2809e3fb09831e550fb4bbd05018228e13eff82bcc39e61deb062dada0474a24a794fa09f77d8a825260c060c90243ac2c0813f9fa7d062eca691ef7a0c79542ffe1d736ba08902464d69740eba0e1d05bf0197418f2a85ffc3ae620ab43a0c5d9416fdfb418400879243caa17310f9885724152e16d725bb87da51e02702cc9a0c21351a82d540d1a0c79542aba1e530bff82c0c2e061f5704fb874149c7e2408c6a0d7e94fa5e1d611dc6755063caa17ff7480a79034a835cbf0aae7150610021e4960a08562413120af10a7887a042b6217c9062582bcc3b3615930ec98538cd4a1c141842585fcc10b6159354808764b3c8308010f24a99042e621f3104e4857242b6e17b739bb920b34c83fc411748bbe030c8308013eff8562413120af340408312c11169d010af987a042cd609210406789063caa1fa5320f987bc9d5dfc418f2a855743ca617ff058185c0c3e0609d30ae98313c3ebe1cdd0fab827dc10461f690b8d82a6ce3fe0af30bf9873cc18960ccb061582a2d6d021ed50b32876943f4a6a7f45c0928544369df8190558e0e4fbfdef818f2ab36042daa1ed53e97879543f4a28e11670aae034f0317ff0e7982fcc15e617f3063585c6c10365bcad5c0d7e95ce023b8cc5c0e0e04119a0abf047787ebcbdee152f397785b3b070317af0fb7878fc125e0acf10039cbbb5b030b4d044773607ab025fa4c6c0c2fcc95ca612f255f7560753027d2ecac0cbd2c1896164b0f2582bcc2be617f30b8d85fac12b67138d4c0c79543ed228e10aa682d342c3ed48111a88d9c46ea22b4ac0c0c252412a60b953554b240474ae0a050e8a821cc3cd20c28db40c226c153615f30bf985e2c1516fc80c340c5ffce6be0a22dd40c589c2a4e08db04ed82b1c11f67bbec540c5aac135615ab0579857cc3be61cf30bc58322df9030989404085623b9037dff0579877ac18b620ab253c82b3ce3fe5efeea40df7fc15e60c5b1055929e42bbd84818f248794c39ca26faec40c25243c2a1735042a82e5418521e8505b887d13a103155d0bee985bc2cfa3e3ae040d02b417bd80818400854c412620a411b3167c0618021f41303f6bc062ffe164d243763c063caa166527ff85a23ae031f053d7f91bfbce0308010f2485ffc2c9a672f1ffd9733ceaee2c5b0a98855244ac21629265f92b3418421e810f689366c2de583018b298294c10c617a31a35674063c9228e515b88c024181a15a90b3585f242be66738f280c7904c95da5018bff82a4c39ee08cd0a7b859347ff660f8f480c7414bf49a9018a719bec392030b950b5285cd45a621606e880c79242ffe17c90b888958414620a4d0f686f80610021e490f2a85ffc3ae6543f27ff9f77c2b12098904a0829042b62940105798312c3b961deb0be482ae42b520a310f858222c19160a8b0f79857cc3be617f30415822ac3d36179b0ad582a6c3b26159339149a0042c2a5a711642650063c9217ff0b859f7fc14620a4d0ad487b44db3617c8f400c2d3447e1a8018f24879543ca60c4b065585f243c524bff04458322c2be61df30bcd856ac4f4d4fff8ec58212c84520af30bf98216c3b264ac929a852ffe10021e490b14856c46cc60a30beffc20043c92170b0ec5854c41262158904c4858a414820c210ad48b142e3ff171b054d82bcc2fe60a8b358f57bfee4be17feb77fc5ffc149a08d11b38824c2cdff17050f1751bfe2e0a152ebd7fdcbfc2d9d5aff8bff8593494f14aff8fa187fe2e5ff36711cdd54bfe3fe20a491aa587c92f9ff1d9b042d82bcc2fe60b2b0425943fcc59944ff85b29e3fe2eca17f6ac7fda7dc2ab968ff840082104567570ffa24587572a1ff1d850b44583fe13e62cd12edf5fdfe3eb60adb0aed8236c2db61ddb0b1387c9c138e2e610b299d1dc14a5737f84008766c17360af30f798332c165608cb0e959399c3cde156504cc87854dcfe2c0110ab82e5413de253b06128788415b16e7f859387c9c11b616db05bd82b6c3d8e265731b75a9fe3caa15550632876942df2394b0b6c5f1fe686247beae3fdc33c98aa6fa528165d1fe18021d5d0bcc82e648cbd787f8ba1875f41409687f856d87dec3d8e7bbea83fc20243cd1607f84608331280ff0c630fc95fefe18ba1e68afdfd307c2e696fbf8e9c825e42ff177bf84a487ba439d20c28a3dfc7534c7b57bbf8f9c9eebc11716bbf856d87dec3d8e48bd283b9d5a2877f0b9513955f6fe43127ddeaedfd06fc3ca56dbf860082c842e4216a4aadfc2db42a9d65bf855287c94172617930bea85ce4b0de1744a8dfc2db4192d61bf859087602837f1cf305f982bcc2fe61d9b040d8764c89523004a35fc3004149247f3355fc228418714abf8bf98290c59b552bf844285d942e6a2e57381f572fe101a722f3c17532fe1002155d0bff83134ec5e) (ReplayFast.packedGroup 6 0x2f4b73487d546f976425b35fb9b23b2aa3231111c88bd2c9d3e1d4ec2a8d773df2a377df2885afe457e2221617f2887d95e2a189518e79a9243e2a370af2737933bc2db61f27442892cdd02a3154d62287f9463e9a0b653177b9144c85e1fd50f82b0e4418021d5d04a99f2ec84b692913f9682cec2e761f3b046d8736c2db60b470ad382f6c187694513c7b82f4c2b3a8a9104aeaf6442fa2158d0b0e820243b0253af0f289c2dc12e21dcd34078570328a30c1d16d5791462ffea45185fe96edb88a30c013857939bc99de16db0f93b81457b223ec74428c2cec197608db0eed82b1dff21e0518bce82e75f322ed910b247fe463a4e542edfc8f4e45df22969116007be4616ca29a70fad8536c15b608db0e6d85b6c16761f47063d85d1c3d7678f704ce825757b2208091128821242b1a17cd6d4874e4642c20b6541c8853cd8723154d774860e462a9a48af77486f64612921ebb0463b2a43db230953059d85cec11b61cdb0f2382c9c3a8e15cd52c8c7f4c2cba0ba305167e64612921d5d0b38825c418520abb0f5d856ec11b616db0eed8261c2a8e162704a38329c8c3e15cd2807822f418e9ee918bff824fd6d220abec748c54c4953e0930db48c2ff43b5aef10cb48d53dc3e4de691849895a9c16a2449ec348f45844722ba91db3085ffbb52309490ec4859c470e616ace548cae2c12b98a9184a987f4caf5a159d324564a46fe5a4b36f148c300412921f5b055d9f9dbf9230c0104a487d6c15760ac7387f9eefc11f609db045d9182ba92330f1285f652463f5a5bb6f248c59c48315a4918b258bd2da8418491a57f8f49bf1231f4338e76e2461002155d043e859f416b24ae534d285fd43a821e80e848c2abc70a23fd0f048c5c6c2fd6095b2f7f60246921e08b8ff88dd3dc3ca9bf11849a901bbbe23506d4fe0854e3de23b9610f39858d4126a1d351600853cc2ee608f3059385c9c3e4e0ca7046d8736c2db61ddb059d82dec2af60adb0f63856ec109a155d0f29b584412461523056985b4c3da617b70b2782b7c3eba0add0ea987d4c3bfe16930ecd85e6c3f360af30af9877cc39e60c4b0a8d8222c11361e6b4888b4446f8fe14d6c888c79542ffe1d0517a59c59dc4420a3f0f50890243bee70ff0b249eefc3e722741235f75846d05ae4110ac78797c18fe0b7f139a879542ffe1d05205682f7d242273af057b87585a423a7814108648463d42a78141088a69c15ed82118f2a85ffc2cca1f693ef7b5f85cd423f2505118588c15e6726f0ef59d013c8231e550aae8794c2ffec7e1058185c0c2ba60c4f0faf827fc2f86171b044d82bcc2be61cf3062585e6d4fc20c310e828bd2de242083f6bf0827dcb4ee7cbb23f99b65bafc31e550b32890256d01a7e1be3f87d5b8fc31e550bffb6f8577c31d051a1876f87f3c2300d65f0aaf86f8fe1656e5f0fcf84f8fe1596f9f0e77843d427aef6ef09f1fc15aefde114d387a5bfbc31e550b32b4883bbc326570f2b67786e75e7c8524c2879542cca7f3f62f088624c2ee42e53fca940b38bc30b4d42f0c7d343cadf9e18f2ab47843a1e17ef0ecf92ebc16ee1f690b32a6b050901d1e1f3b0b33845ad69ee16f70ab604f5de29a70a7b77b8729c217fecf70c79543ed2a6e10aa79ebbc3c7ea7813abbb9c043f4a8640d370c79542ffe16652a1f9fcfc9ffe9ac13eff9a1dcfbbeb68162a08562415e6a80143408288c2c461deb0a8d8316ce452525f23a78ca5cf6ddcce196b5a4384169a17ff76b0a5386b99e672f53c0a52845e96e6a15f9082bcc2cd669a50ef58316c2be6089b0b11b4684b76d90e18f2a87da4f4be97614fb0b9c047ff61fa52d7f67d863caa1e3f0b32950fcfbbe503f6e4098dbc2f5d97618afa8ee33cec31ea16ab0b758448121d610e7985bcc13e60bf325728dd44c3cad161057987bcc2be617f30ecd8746c2cb6081b23a79a47bbac3cd6105a6bb586111e73af0a7b73586472276e568b0b0e84b76dd561862f8277c119a1f9f11c89db94db2ac3a0dcb0c7d351f821d091748821345ad635ab70b07c586108669a55f90745862aba8d810bff785863caa1e530bffab98413a615d30fab87415e2426d4ad730c79542ffee90150308ee336cc3cc615750a56041002155d0bff9bbfc12620b510fa89127db8c20af30b8d8288cded20a43052d8256c2fba1ef30bf9984bc3a161e4b68307718610021cf30a858312da0c1cc618400879542ffe15730eea882ac8a366eff062d8296c12b60af30f7985fcc2e161d0b0f25824c416a21f516830f44043d0190618fa5854ac688da061f7d097e9380c316d50ad2b1a83ff431e550f6a877553e42a1a0f7d0c200507421ea10ed082984d05a1e810e79827cc17e60af30af985fcc2e36165b040d82d9451c22ce1160e92b9441566f693b72b0e85d4425bb6e1d0d3e54b1a983a197a88a38459c217ff1ffda86854f025ccf3397a52845e96e6a15f9082bcc2cd669a50ef58316c2be6089b05b28588dc34291a114d3b4684e15e5bb6e8d0f5a842ab991a1f510979f3c343154d6b80686863caa1dd510558316c2cb60af30af9827cdcd41aea18b8582a2c15e617f3054da1a03ad4377e537d285f73cd43170b0635afc838d4308010aae85ffc84be672f2e67afc8418d60a6b0b35825acd34a0af30f79857cc2fe60ccb0ef58232c113615cb0b11ad28416ba1e3d0f1c828843db1b4a18aae8e5ecbff994a18400855742ffe0c4b05258592c3c960af30f79857cc2fe60c6b0b8d87eac2fd6095b0406a95046ab60a230fde858843ee9bf218606a308410199f218400879242e920c1f2347b8c8596420af30e79b80855a421ecb0ae5857cc2fe6088b04b5854c43c820c0ce590c782c2e1616cb0635854c4a47a1e90f190cbced5a421cf3057985b2c18d61539040682c65a101ad218400b80843d021ecb0ae5857cc2fe6088b04b58ec1b8a431cf304f982fccc3ca0af30af985fcc2e36165b040d9497be243155d0f2985ffc160617030adb87d5c1046171b044d82a6c728e0af30af985fcc14c2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010eae82175541236b1041ea2024117a1f3d0aec8760412e20c490456858b3b2131fff648487bdc9deec130e484c254c2ffe1fff0eb0b44c4175a09bf3d8db04262db61f270f5382e9d4c121fd30e8e82e8cde1e08b30ae785a0d5a61d609d304a58263fa61d1d3787698261026aa08e304c30a43fa60b1d37876e826614ec130ed04c2c743ae277faf504dc76c3fa5aa09842ebb4c394130c0104a4879543ffec13139f7829242c920a6f04d29d10c2dddbc098bff8770d4a619c09840085eb49ffe7f3f343b89025c811b40985a682cdba81317ff0b26a2883c81316f15f0087a0388131fff18b061026b9ee155efc04c5ffc2c9addd162908bd2c4722ceb16458620263aba1f7b343f8c104cfed900985ca827657961a0098600825243ce20a71167c6ffc62ffea4512ee7a5245de21aff1d4f882cc4106eb7f0fbf8e15442dadb7f1e1f8acfc4158e16c70f638236c39b616db04c38551c2c4e0aa70ba38769c3d761f276f386cfc65cc2a3f10f9385b6ce55da3f18aa6ab7c387e31f4704638236c2db60ac705938249c9b9dadf1d8d89373c2c4e1e2704938549c11b61cdb0b6d8276c12f60b470ad38571c2f8e08fb60786a7c6e55e16db0f1d87aec14f60bfb0f8382a1c118e1fc70f9387a9c174e99710b138789c2a4e08db0e6d8276c3eb6097b05a382b1c3a8e15c7047dab3c3f5e31e5544b885ffbb5e3aaf104bb827dc5ff5aaf18f2a855743ca61d610fb4af3c416061f030ee7822bce3fee0d1183d6f3c66c369530ee78c5fcc17e623915ea86b3c6129209532ee7ae3c411ca16e50f72828dc3fde099f050f94afd20e1b8f1f0788300412920953055885ac43d62d0f10acea9643a1e349ef040987ab3c1e32e610aa6b03c618021d5d04a985ffc118678f704cebbac417a6081304aeaf6442c3a0a550b3985e34131a0b4315e582ab4107a09090f0482f343b9a1d81061c87e642e7215bd0f8287e0b46e30885132b9d5a45cc2809137db826bb3ae317ff0ef597b942fd5cd71862d8296c2cb60af30f79857cc2d960acb0bf5854e4127223db60d887b6332e3572f1dc6973dcbb9ef170c4b8c741460e1f171ed38823949b9e0ac70b638236c39b609870aa385d1dbce30c0104a9a09c43fa649ef05d1828748c3e4a1f04298780c3e5a082d05168243413820c74ed38f61c439fa2e610b638271c39b61ddb0ba38576d18e21f4d48389e3dd04e308130ace8214c12babd9105e6829548e1a0aacc638c267d1b621df70fa6879542ffe14d70e82875843ed2d5316848761c614a6165305098204c3c26efb168388267c9c3dd071cfd8a41c63caa17ff064f8315cc75e1d050b828b86c145d9fb1ded88254bdf630c0104a982214c75eb1b126e787f4c4cae0ac70bd182ccc3b461d33046d85cd4e616167b05bd859543e7208b93be782fe414b20ac10e9868ec614a6165305098204c9c3dbdb18fe9874cc5b559db1840d85fcc821e603ee6d8c5c843b018db194d3b8d43eb638551041f6d6c63caa17ff0e8287da5f901a5b1987082aec3d7615bb046d85b6c3bb616270f638329cd91d89b18bb6a1543e36321ab58d8c7d6c2bb608db0eed924bb43630c313e3f706c61002155d0a9082d642fea1d3d0bee7bac6174ef89124f773ac63bd6081b057985fcc17e6e6a0cb58c79542ffe1d7305feb48430d63171b054d82bcc2fe61cf3062582a2c4621cab1841e8218d3e01f2b185ca82765056216db0f5d8c384e5debcb0c158c7b1de9626bbede58c254c39f60bfb054387c9c2d7284910b9a7d2c618021d5d0fed87dec120e1739046085e641822083d0b099b6fb31630c217f887a2c61002cd310f24722c6e3fe5eff2e2f824c4ef3e1530c858c3004129217ff739882a2c61d617f30b4182a6c3ef20a230ba08294410861d81061485f441409e73184a9824c42a6209510588828143ef21f431c337acc6169e174f05ca82764887e08db05bd8221c2c4e17390b9a85e642a2a1d451a3587e4b3a63787f0eae7b4c63e861672d698dc7fc2c45cd318be487a442b520a417f88754c7f12278f6ca98c55342a5de531d098830fb4a631e550baa873543daa20ab42e88596c12b615f30bf9827cc3c962409274f744c6eaeea7817120b9c03426308cd0f9f704c6129214e90b74830a37c631e550fff87ce4117280910b2c9bedc2dde0a6f064a82f544f020be5168a8e3030c63ea310b38825241852085561187a8c63ffe0abb0f5d8236c2db60b3b2e6f87f7db062929104df708c618021d5d0fffa60c4101217f104df825c43b02e2910aed8236c3bb60b7b04e3b60c43fbe70ff3aad9c4a41171d8318ed6a288330631fff052482cec11b6087b7e4887f7d14421dad04df820c4ff7dc03184a4879543ffe0ba5043285bbc14de0b9519c08276414e216db14c087aec16720c290aa294bfb0fa31e490f2985ffce3fe0a230b11856cc130615832c2f9407c2f520930c9e8c5aac2b560af30ef9877ac18b60c9b2f7f777461896164b0f2582bcc2be617f30b8d85fac12b674a92f7f797463ffe1f6554e88be330ba32ebb0f2a7e7463ffe378cdce8c300501a248bd13a09aafb53a39f51047cb7b4503a24c1f0f9385b6d01a1e1d18f2ab98854f02c060c0e8c30041292170520e777b463caa17ff0fff873f43ffa15fd0b7e8efac3bd60beb0bf58206c2e0a80d1057987bcc2be617f30b6d85c2c3e96152b056585cac2c960bf30f5d87c9c5e962391260f854c412626c1b374d82544b93e0a490b2496bdd750249cd0fb8826c414de0a530b2985bbc3ac60aa304d2ac34455c21551054a9f36361a31e550bf289584688de0d18baa8ad6b41a385516068c55343a7d80d18b8295f7bfea31fff5fa8c73fdbea3154d065f67d463ffe1f7f0a7f87adc5c361f2efba8c7ffd96a2256b63a8859fd0aa21f7ee3a8c7ffdb6a2377b61a8aad43b6a31fff59a8885c556a385510a7f72d463ffe1f2f0b97a154366a3167f0abf885c42e5de351faa89096c5cc1c3518b3f855fc6c36172edea8c77ac2fd60af30af985c2c2c96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc09105364ba639da8550f174fcac413b20b9539778b9845f56bcb0ee74c78d4dcdd9ce984eca0ac3d9d31e550bff87ffc15261d7305fe8c5842aba1e530fff8938506d21e2304918548c15a61ed30e8b85c5c2f6e08770b278267c15be157f0f7f87d7415ba1d530fa9853fd2ed21df70ef4b44443caa17ff0e82859351c5197698f2a85ffc2cca1fad1adc9556cac7e1d9b0bcd8216dde220af30af985fcc17d21cf304458212c29ae164d5ad860da63caa155d0f2985ffc3ffebe690ae98785c2a2e15b705db8313c3ebe167f0b7f85d7439ba0b53046987dfda2d209f70b3287eb543627d3f0e8287d5ba2d31de950d8879542ffe1f570e8285935d451be6984a487ffd1a52ed295e94bd1a5acd208296894826dbacd31e550bff87ffda4d20817043f87d3416ae1d050b268bbed0d22eca905b2856b43b5a9468e934c7ffda2520a1723a3879542ffe1d050b268bbed0d22eca905b2856b43b5ad868fa34c7ffc3dee16f76894651a7b0d2d129060b8763c12be172f0b82bc1a3b0d31fff0b0b85e3c3abe1f2f0b82a41a3e0d30b654834b0345a251906984a487ffc11fe1cff0b8f821fc3e5e0b3f04dfbeaa51b5229a70fad8536c15b608db0e6d85b6c3b760c7b05138769c3d76e3a90ae7b4ea5c9220c29042a8317410122586e9d4c58d42faac3a8f1d4f77445e96d428e1d4c25243a2a3a57061482975541209130404820c4eccd8da984a487ffcfe5a9291059d85cec11b61cdb055d821ec17769ea9226f8bd2d339215cf4318a86a42faa1d150614820253061a1a984a4a112483160c29062e82154a0fd9ea98f2a87ffc2daa0ba50432b00c5339216ef05378573c13b21e1504ccbdca3f5531e550fff825a4166a0835051ab04c533920abb0f5d8573c11b616db05bd82b6c3d8e29a732b7b922410ca0a6ef654c79543ffe89297c0487a942daa0ba50432bcca411fe1cff0b0b826dc2f1e171f0eaf821fc3dee16ef053787cbc2b9e0b3f04ec82e543c2a170504cc855c5de5228815d04bdca3de531ea16d94a9e04b99ef160fb94c252416722881047d85b6c13b61ebb0bdd822ec831639caed94c7a84534e672f0a6d8254439b68688f994f44a4182e16b70ec78257c3afe16f70ef485db541a1bd298fff8547da2520b1ef694c7ffc156ed1290f5b634a63caa17ff0e84859943f5aa1b15494874142c9a1f690eb09773ceaee70a94b586a4a63ffe5fa50bab624a62ffe164d2ee7a2883a2533b8d5094877a4fa5da129be97bf8a4ae5ede28ff14c553417cdbe298acbbe543bc53df511ad58b5ad1361ae2986188d0c39c530c210644638a7845216930ecd85e6c568e0af30af98298512a186298400879242e621f31578082a5bd453155d0bff827742bba083f05febc4842b5a1fad7ca8827db845315ad0fd6bf0a70aa21df6de14c7eb48bdddc29844382a1c11b616db0fad82b1c3ef626574048750a73392551f0ef58206c15e617f30b8582fcc47228e90cc14c589c2a4e08db04ed82b1c11f6b029b7db9d5a3a053171b2a6f9c7fbc053ba9168b08902380531e550bff87ffd436217571ffd859350d221f2f059f85d953a9216d54ce48573c160ae1c9051a858d42faa1d150f0a829bc3f4a09a50f7b85bbc13b2f5c914d387d6c29b60adb3fbf8236c39b616db05c48221c3c0e1f27355485a93eb930949406891ddcb05e16db0614829ec17f60a870f93820c5030199c9e29088e4591621deb0bf582bcc2be6170b0b2593a7bc393ff495f64687263d760a870f93b04c4bf7dbec98f2a87ffd49921ea1456485b6c15b61ec704938a69c5cc21ef7689882eb43b4a1fa50ad6826fc2dde0a6f06318784cd83d8ac98f2a87ffc3d7609fb05fd82a1c3e4e4c1f0b9ab04c43deed13105d6876943f4a15ad04df85bbc14deb1b104ec826652161a4c98f2a87ffd01a2c5490b6d87bdc3e4e1d61689882eb43b4a1fa5260f856b4137e16ef0537827643c267cccffa4c795412a61fff042a82e5418aa16ef0ed2826943dee0a6f04ccaed2501a2e3490b6d82e0c5955bb4984a98a69c15c21f5b056da802411b616db040387c9cec7e1fd2f1a4c2524b05e80d1061485b6c14a209fb0fbc675263ffee9490ad6bd5243ac2a548faa4c7ffd4f025ccf3abbad6c54a931f6d0f7b71526b05e80d1609885b6c150e1f272fdf7a5263caa17ff0fffa7e24186a16350e9a82cd4983e0b270b9387c9c114e0ca7046d8736c2db609db0eed876ec2df61dfb056d82bec2b7688490fb48758501a2844965248573c2d7271ff366f7292610021e4904dcb91242e361f1b044d82a6c15e61ef30af985fcc1896090b0bc582a2c126215317458855242c5298b16e30791262ffe0a230421a612308930c0104a4820c43fa2dc88cc24c3005a0920a0506289aebb10931fff0f7b8a69d53a1d049860085ffc2c460a230b418210c3ef20a050460b36c33f13ab8904b4820d4146a1535724487a843ffe87890f7bb04c495de1ebac3c4c254c2ffe1fff70c4826fd821272aed5c4c25243caa09530fff85c15331217d5042a83155931209bf53449cabc3dee16db0fb4875843d760a870f9387a9c1852a2890fe987c742b9e0ba36458822cc2d069d70ccc4c7ffd431209bf64c4c7ffdc3121ef72b67aa743a31308db0eed94b3bc3130bad253c686263caa1fff534487bdc3ed21d61395785b6c150e0ba70b9aa52243bca15cf49e8a1f4417a9a689b447bc6c51b6186898efd82813f5130b270f938229c194e08db0b6d8276c3bb60b3b05bd82b6c3d8e15bb764468a26129209530b9a8215418aac608ee44c7605b4120c28f644c79543ffed4890f7b876943f4aa370ea44da13d94119489d3048e95bc9131e5504a985ffc3ffe164d1ffda7d45b2120aff6c18b5024137e1fad0f7bb04c4157616bb0f5d856ec11b61cdb0b6d8776c16760b7b0aa382a9c3bf61da7056d87b1cd0fe0ca7768487f4c3a3ae3090ae7b148527a223916458a1f443bd69d7105ea82bcc3f723c6af184c30043aba31b10f9eb5244fc5215993a6fa74c3da13) (ReplayFast.packedGroup 6 0xacd042f75ee6930acdb942f079ee63caa17ff061887414b76e1e550bff875cda7728bb965dcf36e477198bb98a6f9203d7852179ee9dcf44a4901e1f7726f785e7b87731f350fcfb36e413bdbdb98f2a85ffc2a0ae3d8f6dcc28e5dc71adb9e4dcb36e62beaece8c6dcc20043c929db104c4853c415e24caed2dcc79542ffe1d0543488efadb9e2081accdcc7ffd9372176578dc726e63ffed1b978dcd6edc15fdb1b9e71487b43a3731e550bff87ffddc720969059a820d4146a6e6f0fbf853fc142e1eb76f1c85d5c3a0a164d059fb6ae43deea1c90b6d82b6c534e80d0ed5cc254c3ffe1d090eb0bb4e42b5a0bad04df9cabc2db61f270f5382e9d2e728cb90b77abe6477d6c0295298b58242b9d8cb984a987ffc13b21e137c5cb00a54a6215cf5504a5823f1731fff0e7e8efac14a61deb0bf58206c2c4e15270579857cc2fe608db04ed85c2c2c960bf30bfd8581c11f6faf10a989727cc87e17390ae7826642d0997398f2a8254c3ffe1ed50ed2b00a42dde3beb0f09877ac2fd6081b550482bcc2be617f30fe985c2c2c960bf30e8e9bc3df5e215312e4f8573bda731e550fffbb7a5efd284190fd2873f477d616ef0537b2a643bd617eb040d827642db60af30af985fcc13f60bfb0f9385c2c2c960bf37d78854c4b93e15cf04ccb9cc3bc73b1e918539defbdc73a1b175cc853ccbb9ea6394d1c6d8e63caa1dd517a58b1ac56b5a6398aa685cfb8c7315ad6d1c82eb553e215beed1cfd6c413ed9a398f2a855743ca617ff71ec8548c3a460b230bdb82b7429ae1d050b26bb0e42b5afc2905d6aa0e3d8731e5549ec874243ac21f6965ec82db4fbfeef110579873f419960b2b0a75b40e413dec839541cea7c43b7dc8398f7885cb4ff9a1575056c740e612a609d905cab07a52fb20c130b09939bc9c3e16530b138249c11b616db05938231d53d21fd2cbecc294c2c4e1527046d8276c2ff61607047d990fc2e7209450b4272f663caa1da50fd2827bdc5d21e6ec9ece4ba43bede3d98400879242ffec1d90b9887cc411620b01054b85935a3b289d90b6b982fdde221cfd1df5baba543d20beb052985f5c3de61d63056585cac43767fccc4ecc7424959a225b4314747662b5af7f105d6abfc4116dc1d98f2a85ffd16b209050e82827542baa1d55046a82b543b2edad90ad6a1b643d2ea6892457a05430db30bad0aab8213553e1dad98bffb4b643d2eff590aab825b5de220bc357f874b663ca609530bff873b4d11eef110b6d873f477d616c304e18231c3e4eeae90ef582fac2fd60a530b2982bcc3de615f30eb182a8c2ab6175b0b2db4364196617b30ee98d71c12b9d0d98f298254c3fa655f70419822745f71ff59fdac87bc5f8b217ff0afe8efac17d61feb4ed89c43c3de61df30ed885cac12560c852dbb7ed663f2e72ef0bcbbf16477d69db10ed89c43b16b3a2590426bc965c6b292e90f4b78d663a120b6d7788873f477d61deb0bf58206c15e615f30bf98762c2c960bf315e4886251bd2179704ab830041292095327378318c183a16530b138789c124e15274c148236c39b616db04ed853ec2bf617fb05938301c3a8e0a870463820ec917ed88104ae830442d72179d0aec87484100a43bf061485fe418e61e8505b882455d411f2598ad6b8964175aaff10aab789670aa21e96d12cc5ffc2c9adc595e2c7f16616daef10de2ce4ba4fa5ddc598f2a875843ed2bf995a2ca1a454342d130da2cc795439fa3beb0ef585fac10360af30af985fcc2e161d8b3eff8592c17e6faf10a98a37a43b4a0951254fbacc42a9a1faf3977823bb7f3315ad05d6abfc5df33154d049f6be663bd617eb040d82bcc2be617f30f0585c2c3b16164b05f9bebc42a623c7b254fba2c3d7331e550bff87ffc3efe14ff050b87adc2eae1d050b2682cfd9d321e73061a9307d80521f270e7e8efac2db61deb0bf58206c15b680d10579857cc2fe61ea114d38782c2e161d8b0b2582fcc3deefaf117a5b2a642a620bad254f826fd3d3216ef0ed28f1edd1619e9984eca73a43c263c56e74cc79543ffec2990b6d82b6c3d8e80d1173087a84534e1ef70fb4b2a642b5a0bad2787826fb95331e550fffbb7a508321fa50b77829bc172a9ce8e14cc79543ffe1ebb0bdd873ec17f60a870f9387a9c174ee6190ef285f55b232a8990eb087da50832ede90b7787e9414de1e1548046a2663ffe1ef7584c87db56831b0998f24825243caa1e530bff87ffc3d4229a77bf487d6c39fa15fd0b7e8efac11b61deb05f585fac10360b7b057987bcc2be617f30b8585c6c3a36164b0b2d82fcc5e9620ab5ea8824c42a620951254f8573c3c2a1d151d2b9befc14de0c29065985ce42d521dd30ea18276455c20c230b77895842c520c3304d2a4183b2331fff0ad6b44643deeb41914d387d6da31215dae88cc79543ffe1d610fb482eb4137eee191df5b00a54a629618f70cc7ffc3bd60af30b85bebc42a624a9f4b0ce52242b9de61984a48795412a617ff0fff85cd4172a0c55042a85bbc3fa60c290f8ea6065283215ad374d92c3d68321f6905d19bc3c116616530ae785a0c39fad02952988588b68331fff72e887bdb28331fff420c87bdc3edaa9d0c20cc79543ac21f690ed2bb7a330331fff0f50a5fa43dee29a70fad8576c11b61ddb0b138271c5cc2b7e96bf485e2415520b117bf48efac3bd6704f0bf57dfa74342c028dbf4c56b5afd30ba30b2965fa618021e550bff87ffc3ed21da576f4856b4175a09bf05d19bc3db412b1b1045985ae42b9e1d810b419c7fd4a6217210e908308c10860804f6f4f7e04fbfe3c5b6014637a63caa1fa527576d7a618020949360da9a242c920a492b2e874a4f835b9e9866090e6bb3d3155d0ee782f3c2fb9a9e984a48254c2e2a1f3328776c7a615b626574068647a615b6265735df687a6172aa6e8e0f4c30042e6a60ef044382a1c11b616db0fad85fec2c0e80d14e7485a14118261bf235769ba639daeae93fbf8294c534e0c132e879b3dbd5d31627046d87d6c534eba80f974c3004d9ee))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf745047cbbe143caa17ff0fff893843fbe940566dc859342eaa1cd50f6a87754415685d1062d8596c15e615f30b65827cd650a8f054cdc6071781a21e49796287b24106e1e370fdb82a5dad8a0c7777c2a81e3ad8b0a930a79beb142b5a08ed7c22874dbf58bc3450bff857d42c9acac56e74b1813958b16d70ef4a6813e58b88c52ee78ee342beacdb97ac2853cdbea2ad454e629df7d73099cc5bbefa13142caeb4c50f4bba8151361b4c585d68555c109a24e10bb2ac21553e184c58bff893842c9a2e1b55fc8b5adf80ac8c5c43ca54c3118b15ad2ee7879542ffecf450afab36e5568aad456ea28775417fe164d0e76abe1417edcf458eb6a0d131e8bbd45057f7dd163ffee7450f9775d1611dabd4505ff79d1788121fff77c2a102449c23ffb41a276d163ffeb40904db7ad16ae5e09b6d5a2c7ffd5a0aa345047f873fc2e3e1d5f043fa5013468bdf5156a270d17df0a1d36c1a2c7ffc771a1fdedea2f36e44099dd458b4b8735d2ec2ad45c6a28ee339a8b9e457788635179b72ae2942a297e93aa8b1e550bff858143c0a88791a78615163caa17ff1270874142c9a5dcf1ffdab415fc8a2d6b28859df7d81a25bb74a9885d942e0abdf8ff22c938416c2ffa170e8679171c8a0c1f66dc82db43b3d8e458f2a85ffde48a16050f02854143a0aabe13e3f8315c49c2d7b9054987d343cae0b970acba66e3e48b84450e9b820fc13ced12942f0879542ffe24e10fb4859b4c9520b6d5ac2875cc2cca9c08fa22c300415b61ec735df876045cc20bd97a58611179b72c844fc22c20043c9224e10b9887cc522f260bee422c2db56b09884584bb85c159371b0458fffbf8a42c2d9045d022b36e4a37da0458eb68579b808bef850af3601162efe14f336d76fe163ffe2f8cefc2c7ffc771a1756f7c2c2d35f3a1af858f2a893842eaa1cd50f6a882ad0ba20c5b052d8596c12b60af30f79857cc2fe61e0b0ec58742c13e61e4b45426ce1615b61d7b0fbd87b1d73a1a385daf4830a3870b0be9295f60e162d9a0b56fec2c5c14115dbd858fa68735bbb0b24e115e4886243caa24e10ed2a36e3eb0b0b4d5ac2e10143c7dd5858f2a85ffc49c216050f028541533721eaedcc2c795449c21e730baa873543daa1dd51055a174418b60a5b0b2d8256c15e61ef30af985fcc3c161d8b0b65831ac3a1609f30bf58792de50a15ff05ff821343e9a0ad7454285fdc3bd2631f227fae9e42e0ae800c542e4c15a509f285a885a4a13650b34fb6f8874a164812fc84c942ffd45a60ac0854a428ee33050b176546827f21610021e491270b80a54a6215310498ba2c5ca0ab4858aa4858a5637194859270857d5410ae8851ffda3c145ad617655efca54c3d10bb0850bb2a34142cae084d5d026c2163c6a0be918708595c9cdda0858426bd413810b3b8d0afaa1c1489fe88054782a34142caec6790f4b63c162ffe24e10b2688e447ff65d2f0a989de7df80987058bff893843c6a15350ef4ba81411ee164d1ffdbd4155b720976e982cefac7719930584008792449c2bc091204854c41262e8b10b1489584e03dad058fffb34166b56178ec682c2fa59409f50592708afec127258ff417c7941610021e4912708f5843aa2409edc82cefac2eca2f610ef58206d040a0af30bf987c142e0a170b05f987d3c4ef60c2ec082c2ddc3bd2c678df02c93842e0a1f056d787b81610021e49127082cc42e621f310633856dd13b2b7f1733c71816ae5e17657f14ae817de22cf79733c6681618cef7f0f502c77a417d21e96e502c221510098a0585988319c3a6e0a9705f485d94110a83f8e102c7d343f4d82059870a2013f80b1f0555106f01616761f3b046d85b6c164e0a872fdf630162b764ef70eed8329c983d94058fff893843fbec0297c02610179b725bb6fc02c7ffc3fbecdb9057f660163c6aa5b0f402ee9e415262e914402f1024b9eeb0058f2a85ffdb7f21e050e82aaf84601afff9dbfc857d54ff2d7f963fcbdfe4159a88790a977dfe6159a0a8edbfcc7d35b981d7f992708799ddb721d66d3fcc313df2f1c7f992708565d7b720b96ddfcc2eb5bcf1dbf996708b5ac6b56c3f8d5fcc938533922f4b06258592c3c960af30af985fcdc121c3f99dc6a0fe62bea084d4efc6f7e649c208f968dc677e63caa155d0f29893858cf2df79457c85c0c3e061e170adb827dd55f21cfd3d8dbe5e58c72ff790b6d859bc3e4e1fa5597c87ce42cb2c1f90eb09a85383f324e15b7c8ad6c2e36089b0579857cc39e60c4b0bc58af249d5db6f98f2a893842eaa1dd50b7c830ac14560af30f798762c2de60a4b27576abe649c2c639778862be6bb9efcf93e976cbe616f608fb046d8276c158e15272a1760be74cf21538fe7cf3de43e9aecf90eb097e93d9f317ff1270b99e5de221cfd0b7e857f477d6ff790ef585fac10360af30af985fcc3b16164b05f9b43e457928de97f3c85e5ba1f308010f24893842e621f3168ec975dbfef30c634c148594bbef31ea13437b3de4bb9e8f78e7bcc93855fe18f798f2a855743ca617ff1270b59e43ffa16fd0afebb9e5ccf2b979058185c0c3e0615b70fab856fd6c72f97943588ad6c2eaa1ed53eff82bcc39e60c4b0665830ac5296303b118885be41116291b0b6c857cc2b621ef10bc5975dbf2f3887904576e5e610021e4912708efac2fd615f30b25b85e42e621f3148bce2764152de17992708af2449c25fa57f3cce7ad68b29530ef3cc938487be603ef73cc938413ee16d70f4b8d86d44b20976eb3cfbc44fa5ee67985d6bbe634cf3b89166b8719e63a1289b0c33cc93855fe2091edd3cffee57f728a7905f78767d9b723f8ac53cc79542ffe24e1583c87b7c129e0897063b8277c13fe1dff6a3c878142a0a1d050f5782b5c1022c9b90f1f751e7f0f20ad70b66878fd7fe21fe10bfb7e1e62ffe24e105a6878fc2c9a2e1b0f57a21e649c20a394cdc6c1e6b9eecbb8e83cc20041902cdb904f3681e61002168166dc874dbff73efb95fdcc5c3c2a9ecdb956c07bee6169ac3b973dcb5ee414ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e550bff87ffde4aa165f043f879fd2f4a1d0505ab85b342fbecdb905b685dfbe4ab1e550bff87ffd38aa1d5f046f85b7df94a1d0561f282db587719c558f2a855743ca617ff0fffa02559f2a1ddd0f118248c2a460b2304cf87d7415ba14ff7e52858143c0a09050a82874142baa1d55046a82b54155e0bcf0a6bb525417d20a3f39bf823b413261dfee7cac7ffd592a1f7f0e7f8285c2e3e155f0fff828e45f1a1e550bff87ffc2beacdb97c0285d95f92abdf90f9787815978ada150e7e8efac2eae1deb0bf58206c15e615f30bf98762c2c960bf35cca857a4ef7e1ef70f5db76142db691e90b776e65612a61fff1270a5a543d421fe1132b87bdc3eb60adb15e4b76151bd208db0b6d85bbc14de08870b1387c9c983eca250b9a854543fa60c13203f65a5612a61fff127087db43dee2bc96ec2886242dde8de948f4b70a414de16db0631a60a43e4e4c1f0fc9b289418262326fe4ac7ffc2c0a088565e2b68542eadac958f2a85ffd492a1cdf2babbf293a92b24e10afab36e53371a4958f2a85ffdb12a159f5df0bf293b12ba8950afa82db5c129a895f84abf295ae8a163ef84ac79542ffe1d050eb6a1783c12bcdb905ffb5615f94980958fff85d7c11feaf1566dc82db42bfdaf158eb6830fb9e2b1fff480a9242c3caa17ff0fffb4c542d6e1d8f0b2f821fc2afe97a57d0a858143a0a16f77502a0e1416cab9e4e98aeb4143ffeeb450fffb48543efe14ff0e7f8585c2e3e155f0eafbe8543deed6150bab857a57f0a15f57c0287d943fc208854602a4454186a16355e02a87242c920a490b6d9b6cd67099115860082524f6366e9b360d85b6c2c920a490f1dbcba56c2a08690bf8ae7a4ad5db615d1c282523ac2b1e550bff87415978aba150ffeafe13f42b1d0971f26e8577f0ada158bff893842beacdb90b268d86d3ea217054cdc748563caa17ff0fa6be055b82a1cdf052b87415f949dc15efa8879542ffefca50b02878143a0a14d70b2b8315d082a1de9640ab7e13082bfbe50f4b7e0563caa17ff0b8b87c5c3f4e1d0544d2720562beaa3e566dcb561429e6fff8c80ac20043caa17ff0fff83204142208670f338239c15ce0817050b8245c162efca50b02878143aceef8504f3b41e510f1fbe58f2a85ffc3ffee3e50b73824dc2e1e165f0aaf85d7c39be5757765278f9707caa3e58bb2a159387cb15f52d8760f963caa17ff0fffbcb942c0a1e050a82874159a0ad5e53e3f8235babcb1fff4cf285adc10fe0b5705f4a0e1573cb17df66dca011333cb1fff1270b079439fe161704db85c7c3abe1f2f5fc2857d55b71c1e5ff729f1fc2d2dfee5e102b5b94103e16df0b2b96c3c2beacdb961dc853cd1a09d6e584a48254d6ff215f566dcbd61429e6cae50b7287b942b3ec385062b72b963e9a1cd76aa27cb962aba1e530fffab41559ca9ce50e8182c0c3e06151705dbba59339cbcbc50e7eb339359cb1e7f4bd2733963ffeeb450fffa139411fec4e50affb36e5ca61c4e58a79b659309cb09530bff87ffc49c285650549b65943ce60c350b1a874d429e61f7305b9873fc2c2e171f0eaf87f4c164e1f2704538236c2db609db05bd8201c15b61ec75fc2857d477d615fd0ffe877ac17d617eb040d82bcc3de615f30bf9af7e42d560a2b0b2582f2c17e61f2f15e4886251acabe31132b85d5c2c9a9ea4c6b2c79543ffe1fa50ed2bea2414de16ef6de2ac0a30acb1fff47a2b2ee5eb09d965854982135a2c9e965864f87d7c2dfe175d0e6eb7c943efdd1658fff9242c3ffe97a55b3285bfc39fecbc57732bee957b09ee6592708af242c9615f30bf5b4c136ccb1fff75a285ffc3ffe24e144d287dfc2c2e171f0eafb2f1439fabf850afa8efac2bfa1ffd0ef582fac2fd6081b057987bcc2be617f30ec585aac1456164b05e58596c17e62bc910558862588cafba50bab711963ffe24e10442af7e43e5edfa55dfc826fc9e1ea3b10b6d8589c2a4e1f27046d8276d63620ac7047d8995d7c61dfa58f2a87ffc3f4a1da5053785bbcfefe26574c14a0c032f4b1fff060b85adc10fe1d7f7e527ee963ffecba50f73854dc3abe16df4e5272e963ffebf510bff87ffc49c2e2a50afa87585e34acbc51df58b86c3ffa1deb0bf58206c15e615f30bf985c2c2c960bf30498854c4b93efc0575a287ffc49c289a50b0b85c7da3729f50c4d2ff8a53949f1a58aae8794c3ffe0b030f818545c176e0c9f0bae873753e4a1f7ecf52c20043c9224e165e28efad4b722e1b0ef582fac2fd6081b057987bcc2be617f30f0585c2c3b161d0b0b2582fcc126215312e4fad215d161e2a58fffb6d15808aeca517c67f29781a2c4091748a7296bb9eeca58aae8794c2ffe932504ee82c0c3e0615b7064f87d7c2eba1cdd6f92827dc3bd2bf250afab36e413fe14f30e7687d95b7f2a0a50b269d053414b24e1414285c15eea21f56df92fbe14107ddf25b6a5a7c962beacdb904ff853cd144a1e550bff893843eae164d0fb4875842ecad32512b5a1ac456b61755183db67a43e0a6e6f05b6b6fe3a64bfd8553fc64c96efbe17ff12708ee342beaa2255312973dd978acdb91df587ff43bd617eb040d913fc15e615f30bf985c2c2c960bf370928277c11ee14f30e76a0a143bd216575802859345c3666fef092fd61429e6084d1270a2895ec4a1de90e76ba0142e0a1f054aa8a5893ec4b24e10f4b8b86d108996258f4b873b57c51a6258e84973dc2ffecbc566dc857f42dfa2d6b79128d0c3944b882504a96289616da8284f912c5ffc49c2164d170daf8159189a2258400879242d0217310f98878dd40f2cbc5063b873f477d614f30ef582bcc2eca1d8b741282db5140a82852566b99e5300aee04f412c5b5cc17e1de942a8620963f2a1fd30bd1abf1439c226570fad8236c16f616270fc982c942c26747f0b9c6bf163aba98290fc982c942c2615250b9287ce416f608db0b0382b1c445665beede2c75750562f4450becb2ac3978b1fff5822a86c5d68ac4090fff9242c3ffe81c50e7f8285c3d6e171f0eaf821fc2eae) (ReplayFast.packedGroup 3 0xc4090400879243caa17ff0fffac3542d020b3104e48319c3dae08370f1b82adc3d6e1db70fdbbf2942c0a1e050a828775da92ac344d86ac79542ffe1fff54aa823943ece14e7061b8743c17de17ef0a8f82c7c3e3e089f0b4f87a7ddf0a0c1f66dc8767c29e6db550e82a289410addb55caaa8efac2eca1deb040d82bcc2fe6170b0ec582fccdcde8a250f2a85ffc10ae164d11c8b6555020a1f695ad887e942b5e0b6d0631ae4132aab17ff0bb2ab8a410ae164d3737b3515b2ab15ad433c82eb50209a9558fffb3c542b5ac1550b8785e3c3ada088f66dc956fb82ab1fff6f2a85b9d208a1616ef2ac7ffdacaa093704db875b4166ecdb905b6829dbacab))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106)) (b38 : f 38 = false) (b42 : f 42 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [76, 84, 169, 193, 207, 209, 213] := by
    by_contra hno
    have : (pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 76 : Nat) ||| 2 ^ 84 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 209 ||| 2 ^ 213).testBit k = false
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h209 : (2 ^ 209 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h76, h84, h169, h193, h207, h209, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b38 b42 b84 b96 b103 b104 b106
