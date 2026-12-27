import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 2348867587) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 1122313)) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110512261177481) (leaf 118482109776551452888604806)) (.fork (leaf 41233498071043) (leaf 85221614641283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 1171471))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (leaf 118208171548823)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613))) (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209))) (.fork (.fork (leaf 35736342732825) (leaf 123708011454623)) (.fork (leaf 123708011454621) (leaf 123708011454609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965))) (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122137102) (leaf 131403384971407)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (.fork (leaf 35737416605737) (leaf 132504104607919)) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 67624059232283) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 64))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (.fork (leaf 4362543153) (leaf 4362477601)) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 117111478853765)) (.fork (leaf 125908377182341) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 127008023109831) (leaf 127008023044231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 57729259987013))) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729796874309)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132458688525)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59928551661581))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (leaf 61028197556295) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 44535523156041) (leaf 132505178595473))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 134705007239381)) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 48933972287513) (leaf 123709622509781))) (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 123709622493385) (leaf 123709622493337)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 51132995575837) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 123710025212121) (leaf 145080544100153216969867424))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 6913024035) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772475619) (leaf 15772442819)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 59930162520101)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820840) (leaf 132506789404873))) (.fork (.fork (leaf 132506789404841) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100627510491568734376) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 1941613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 139104396091621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438094895) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710744885116767158446) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 139104664461525))) (.fork (.fork (leaf 2023543) (leaf 69826975162423)) (.fork (leaf 113039213253971786519593046) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615723)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 69827243728991)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4260111))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4325683)) (.fork (leaf 4227381) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4292939) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4325725) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227433) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4292987) (leaf 4260223))) (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424073))) (.fork (.fork (leaf 4456841) (leaf 4473225)) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4407731) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4440509) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4407759) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4440549)) (.fork (leaf 4424169) (leaf 4473321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (.fork (leaf 4407799) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 13422362635) (leaf 13825064971)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 10939924496) (leaf 92368640737296)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 12550537232))) (.fork (leaf 13087408144) (.fork (leaf 113259361976336) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (.fork (leaf 15771762704) (leaf 131951059927056))) (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10201751576) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 12080799796) (leaf 1532051))) (.fork (.fork (leaf 13422362643) (leaf 13825064979)) (.fork (leaf 14228283476) (leaf 876563)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107331696) (leaf 16643981331))) (.fork (.fork (leaf 16644202616) (leaf 92369177608216)) (.fork (leaf 10201030680) (leaf 12550602776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 483363))) (.fork (.fork (leaf 1532067) (leaf 13422362659)) (.fork (leaf 13825064995) (leaf 745507))))) (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033720928))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 12550733864) (leaf 113260972589096))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (leaf 11275165736)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (leaf 109962706092076) (.fork (leaf 15771992108) (leaf 136350985551916)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 15772057652) (leaf 136351522422836))) (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 16308944950))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597627) (leaf 13422362683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (.fork (leaf 13422362691) (leaf 13825065027)) (.fork (leaf 745539) (leaf 1597531))))) (.fork (.fork (.fork (leaf 15033983072) (.fork (leaf 16107724912) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 13422518344)) (.fork (leaf 13422649416) (leaf 136352864600136)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (.fork (leaf 131955220676686) (leaf 16309141582)) (.fork (leaf 136353267253326) (leaf 14227824724)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 15034179680)))) (.fork (.fork (leaf 876635) (.fork (leaf 1925339) (leaf 16107921520))) (.fork (.fork (leaf 942171) (leaf 16643981403)) (.fork (leaf 16644792440) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (.fork (leaf 16108052592) (leaf 16643981419)) (.fork (leaf 16644923512) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (.fork (leaf 113) (leaf 97)) (.fork (leaf 76) (leaf 17)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc90b14837ec17f60ffb029d82cec1e76047b073382c5c1f760ee7026882b4412fa0d7d074882a8414220abd021e826f42382044106e083c4412e605510930814f409e60e0508928114c0a260ec305018380c2aca0e5f0a0a87c54242a0e6e8f8ac2df40a660bff07318358c147e0adf053a829b4139a1c110256448560a9e0ef70cf2450560802098905ff82f8409ae0f57053a829b4242204ac8cf2c2a7c1caa0aff04f783cbc2eca0ee504c281264254a05388fb2c27d41df91765820082df415b20ed90a284559608020e5507ff814bc1b1e0b5704bb8267c1fde0b5f023783b94130a04990952814e40972042104b08120415961aa584c583a2a254b0bab07d58262c17160e6b07b585e422e4b0d890734835a42c611d2586ff848941cfd19258bbc82eaa224b0f7d05298394c152617d08912c36241aba142588e282f242b8a0dbd08c245f160a7a09728de2c25f41afa1ae10729457161b120f6909224471614020dfb029d811ec09f613848e62c3df436b21b0502064431612ea0a6105c645d161f421b45877a83632268b0f3b07734751614a60e530ca2c284c0826097307898280a348b053b0733449161402097d06b382d9c1e7604bb077d825ec270b0f09076082b422b0b045107de8461609a20ae9023d814ec1c0d128586b382d9c1e7604bb0513825ec33a2044c8d82c108c14a5130586c482ccc1ffe04e505728127c1c6e0acf06b2812d4280b0f47086482b1a200b0ffb020383cec15760ee7052b857e628621d788cfcc3ffc1c5e0eff06db86be61aca1058897cc69c41dfa051b04c582b6a21f3044b0295839222ef3098b071546de614d60b4b024d475e61efa0b3307298294c09260e930fe8469e61efa0b330a188394c14a60493050183f8c1f06097305dc8365c0a760b0688dcc52e417fd1eb986fd814ec08f613c90568472e61ee213388a5cc29b409ea0a8c885cc3df416660e5308ec8294a267309ff06ff845a43c721f69023f478e63ab20a8b0e34468e61b120f690db0813441ca60a5304bd8736409760ec689ecc2ffc0a9a0a7b0db4825ea23b30af304b982c541e2604130501473661b120b3302748102c096a0af304b946d661efa0dc30206475661bfe0e7e8aacc10040a36049b04c582d2c1d160a6b024083e8430b30f59079c441661b1209ff06ff851a40a92111907df811fc2a3204d10568839a42132053b0273850c42fe110998ff8828023e330d9707cb814ec1e7619490a044546608f614490a64444661b120b3305ff8153421d20e6904b4835a409a2047b053d825ec0a760b3b025d8365c14ce0ec705b3872041cfa097d025a83bcc36a110e988b487da62de2053b0d3446da6167604bb053382d9c32d304bd073e445a614020dfb029d86bc234d30d970e40871a61aba18488a34c362413fe0dff0b148720423520fbf023f84d242992177088d4c362426520bc90c94839ec12f60f3b025d83bec16ce0d5d0d94c79241b11132986fd814ec08f61929826882b441aba18288b14c362414ae1a490e14c2aec080e0bc88c14c362427920bc90d9886924390113c98500837ec0a7604fb0c6844726162e0e97029d82aec1bf60d7b0bb84532608f60e7b0864c14ec1e7604e702438622226930ffb090483cec32930ee70a18445261de60e7c8f24c3a2409520d7c8d24c365c0a76047b0e684512637221c808c24c2a241df60f3b0f9845e261dce0f3b07fd86d023b130f7d052983eb408a6048306e18298a351304b505748105439c1148982418114a3113143106dc8710417711709829d83cec09ce048707be836e417720fd9052c8280a34130e310504448261bf6053b0a04c11ec160e10098d2082ee23fe304fb0a7845fc614020ad107608270416120bb904fd812ec150d16f1850086bc608f604fb0568853c61d820b088c78c2b441df61f71879d839ea2ee31cd105e446dc613fe197105c281114145d197184ff83ffc1d6e0f8507eb469c608020b7d054683a3409460a6107d0851422f630d890568811ec14f6053b059d837ec140e0da905e446ac617fe0a2d05468266c17160b1a8858c11e41bf11f31873d8359c23411b3186c482f242d420b2906b384f441d111e318a8882f222c6304d104be825ec09760b668a18c3df413460ba3050147f4612e617d187f18280a37a30a0b025a44f461e760efa8ee8c3be420220b6a8ce8c2b441b820a008f68c11341f1a0b8302118280a39a30b1105684534615a218d1876083a2221a30bff059f829d41ebd1b5187ae812f226a304e70773814ec1e760e670c88839f22ca30fa102404694608a60a5302418384a28a304810c28c3bf40a960b4b06ed45e461f720d788dc8c14ec1b2d139184ec812023b230f7d059983d8c09c604528f48c36241d2e1b61055d83aa41af60ad08c48c362417fe054d023d8119c15a20ea9025e454460a760dfa8c88c362416660ffb07cb87d0234230f3d04b9448461b9a1c1185cd8262c1d351811874c82de22023098b077547f861b120b3306de826f417920f3d0754825cc15a2118106cb46b86137a12e18279825ca39c30d890599837ec1b2e0bc9023e825ca36c30d89058b83a5c0a760abb06fd835ec17920f690268449862e421d41024b83cec144e04e1022645e8609ce0ee7029d83cec08f60ffb08d0c134415a216a186c4825f41afa0f69075482f2231430bff073a82bd4304117218599813743a82044d04be835f41ca60a5302138102c09e6053b06cb825ca3043098905be877041c9204bf04df83bf23b830b7d070f82c7c1df911c186ae87b061d7a097c8b60c362416660e7d06d682eb41d2604510fa0c25cc1e7a0bc88da0c134422820ad08ea0c3df41b460ea30501445061b1204510b20c2c4417911a4185008490613820ad08e20c28041efa04e704e08296415a20a0306bd8288c15760e970529446060a76047a8f40c3b1c0976097b0940c3c4415a11c818599827fc1bfe110107df811fc14fe0a1f079f8142c1e1609728880c2ccc13fe0b0b024582a2c1efe051f075f825fc12e5) (ReplayFast.packedGroup 6 0x5490d598280c09ce0ee70cf9814ec1e76047b07a38119c1cce0be707cb8134439020b6907b4812d41cfa0ef3025e82d7408c5121b8cd58662a3837198b0a0dc139c23021788880dc37fc1f461e6b09b5846ac35d60fbf050f8624c2a3217890cd546bae24d6176a8975c2c5c1d2e053b055d837ec1af61b408bb5c50c429e619aa89b5c37fc1ada0e6d07df846ac27551e6b86ff83cfc1ada1b0a8935c362416660dff073983efc1ada0a8b08e48764227570dff0a1886d8c33571e0b0ae9446ae1b120dff056483b240a921b2b073f452ae16660bff02a682bcc1c25172b873685e2236570d6d054582ccc17fe054d0de582ecc2c571d91078b82a5c36c20b3b025d8299c16ce1f0b04be46f2e1b120b3305ff81534286214c90273867cc09a2053b05b483da41e8e046707338462a2e97040105ff87e2c1cea0f99055583aac13160b8b074582c6c09020ef506c684bf4091d1f8b820082ffc35620a2d077a86a0c1d35198b85bf8644a231704b5073e85a2e1de6170a8d45c262c17160e8b058d8622e25fa1b4509b147c2e1cfa170b872e812f2361709ff075f86c4c151604e70d2285f4a3c170d89027383b9c0a760f3b023d83d1c1ff60f9705688134439020f9108f68590233e704e70773814ec1e760e6707cb872042f4114f387be827fc24e6053b06fd8139c36260a030a1882f0c0a3e0ab90da087dc4090d127387be811ec160e0f47073382f9c15720bc3023182a2c269211ed0be986d023d6714a3072a45ace25fa0d8c8d59c36241efa0b3307618270c17860ab905838121c0a760f3b06cb8155c1cf60ac706b38720409a20b6907b4812d41cfa0e0b09de45f4e1b120b3306ee82f741cf915d385008139c15ce053b059d811ec160e0fbb026882ae41d4205508fa9c28041efa0b330f4983d8c2c5a0f930a8c849023ca70bff028d83a6c151a136305e68362c0a5a0b8b0bc9c36ac13d60dd905824764e1d360b5b071e828b223270b6905e447a4e37c6053b02738365c390215130c49c27fc1bfe0fbf0a18811fa362709ff055f850c41d7d151388898644e2862162c8889c28041efa0b3304ff8138c12fe0d6d022983a5c15760d7b092046f8e08f60dff073f87b8c15a211e386b6858b23dc709c1050045b8e15b60ddb04c582d2c0a36054b09b14438e173a0f9d072e83db236c70d6d073f44d8e08020bff024084bf4220511638248810123cc70af105744598e14560e4b078d4498e1c960a2a8e31c10041caa0bff056d8276c1bb6098b022582d2c16d6051b04b58152c1d1a0ef502408384429470ef9057c82a141f711f2385be827fc1dfa0aa3056d8262c17b51923872a826141d3204b88b11c100414c216508911c4be416f91c2384c4839541cc21bc30724829c42af91bc382008395413d204090504825c41c6204808b61c7a0c1ca91ac3872a8261409720f39074c82a642ec91f4387be82ffc0a9a052705938139c1c9a0dad05fa8280a2c870b8d028d82c6c13160b8b022d8356c3f070b6d077645e0e09820df88dc1c4a0c09011383872c83fe23b070ae905ce8364436b111838e148295a3d070e8505ac83ce235071aa5024044a0e16fa0bff07458152c13160b4b028d8376c26070b8d06c6839d415ea0efc8881c25d417191e03852b82aec080d1a0386cb8720416220a530a1a82b4220071afd05ff47ff61caa0e850c2c46ff61caa0985024c812e22bfb0f1107a8467f61f2204d088fec39541d0a04d9079c46bf614da1744897ec1004174204610240463f61666112504c9825ca2efb1ed107be46df61dd20a0889bec2c441ea11d7d8238855f61dd204088cbec3df414a6045307058120c24fb0fd30501471f61d260dad024e8382a20fb0a650ba647ef61402143d04c0876f2277b0ef304b9476f614020d89059985f74367a173d027282b9412de0a65025a82b1c34ba0ec68b9ec35843c791b3d86c482ccc1bba0aef06be8299422b91e3d8d7c842b4333a0bd5053287632287b0bc50ef685a7433da17dd86c482ccc17fe054d04b28457412fa0d7d05ee841741e920fb308f68131c158e0b3b079d8299c1df60d61025e826c41d11115d85008359c16ce1a5d879d812ec1df6097b06b08534220bb0d890cce868b41afa0ea906b0863c43651199d86b0846763d721c6c8f4ec3bcc0969169d85008362416660dd105e883f4413920dc9027b829dc12ca0489027d82bec1df6053b059d83cec1b2e0e4706b3825f41afa1dad059983bcc1ee609c48ef6c3d1413ee19ed86b084bb223db0d8905998139415ca04b48976c3a7c1b1210ed0264842b221db0a0106c482ccc2cda1eb90e36837741afa0d67083682d9a2cdb0bd506b282efc30591c6d86c4872e41791186d877084c1220db0f3b025d83bec12f614d089d6c260414011dad84de825ca2b5b0d830729466b614020f7d0599837041c3a0b7307698114c319a0e528856c68b412fa0d7d079e82cf43d2218910ec8814ec1bf61fe08b16c27fc09fd1a2d85b3812ec12f60d610e68460b6339a174c8816c362412fa0e67029d837ec1c0e0ae905e4467361ac210cc88e6c2c8c1ca51ecd87be8284c13e60453072982a0c319b0ec30501443361ffe0db68fa6c36f41791174d874f87632369b0bff02a6829ec1cf6097b059d83cec09760a67051382d9c1afa044d06ba812f23f1b0f7d02098394c13060bf88ec6c2ccc13fe0dff05ff83ffc0a9a160d04bf82ecc1f7e0ab70ec883c5c152e1b61059d812ec14ce0b6704be86d441cf9160d84ff813fc1efa0b3306ff83ffc2cea055307a9836cc14fe09b706ae83624284a0a0106c482ffc0a9a0e090b9282f241bf6053b023d83a9c08ce0e670568835f4097a0dc1050e459d61ffe1db506db449d616660ffb020383cec15760ee7052b8750425c20e528edac74940a120e2f06ff854d416460e7f06c482ccc2e4a0bc90b14837ec0a760e67058b86f123a6b11350500454d61bfe1035073f444d61bf6053b023d8109c15a20dc10226450d61af60abb074b440d614020d8907be82ccc2e4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31a187be82ccc09c60ae30ec8811b4162e053b05934ca8617fe054d1b90882840a760e07029382c9c225e0ae89050c28047e43047b11904bc861c0e1e629b90c280412fa0b67025d825ec46430b4107a84f48658020fff1090836da4a430465073282eba524309ff0545813fa42430b6107174f886166609ff05ff83ffc0a9a382104bf82ecc156e0a8b06b6811142c5538218dbf82a941c6a0b3505ea8af0413fe10cd06b6813fa57830dbd1200836fc43813dc186c48ee041cba0e691f20825f25383095b0d458356a43830bff17408b904440210cd05ef829b41c5e046506c4827fc1cca04ff073788e0477020e691f20825f41cfa0e5d021e82cfc21a20ab11aa084bf42c85354187458292c13160e4b04ad8396c3f053e419320828025c832601071c8c8024c830e6706b382d9c0a760f3b025d8381c0a0e0f2706d38139c090e097b0da7850c415a209c104dc4ee063d3e0e5d0b92840b247030f910268811ec1af6053b055d8139c1b2e0e970a188f0025d033a0113008262417fe0bdf0717829b409ea0e650232839bc13de0d711e8084bf41b1a051b078d8262c1c960e2b05158423c1c913d0184c4839541d160f8b04c58112c1f96052b0724827a40a620bf09300c67e4091d3a01871c888046403300102474880658020bde9e00c63f414a52c0185ff829b4349d2401887f8433270030bff02a68800260030965083e480060a4e0b270726852fa37ff0bff02a68399c1ace0b67029d83cec09760527059383f9c152e0e4d0ec4443fe08a218ae8fbfc399c277e0b668dbfc633c217e10cc8ebfc47f41df9157f820082df41d160adb0fb28120234ff040105ff8588c0902097504c6441fe1efa0a5302298120c295513bf829d812ec09ce0d97054b857e23d7f134507cb45afe0a761abf87a38119c1cce1eba8a5fc3944317f0d930236442fe379e162d0545835b4088a1cb906de85c7c17bd113f8e1f85b7c0a760e670daf839f2387f0bff02a68105428be053b0273862241e0e0487059d83cec14ce0d670cb445b7e09ce18890a1883c1c090e0b3b079d82d1c092e10b88dafc2ccc1e8e1e9d0c484557e1efa050705238151c0a8a0e2505928388c0871145f87a38399c096a0e7d020a86242373f0b3304bd84f6409760ec705b3846ea3d3f0b330268825ec27b204bb04d982d9c244e04f3073e45c7e1caa0f7d059982ffc0a9a04510a0d81344315e047b073d825ec1af6151907ca829541b2a053b079d812ec15760dfb029382c9c1b2e0fe705b383a5c1c9a0973073e875e42d82046d029e83b0c14c60f75070181104259e1daf0707813bc1fbe0eaf073085d9414ea0e850b63826323b5f048f04f7858bc1b5d11af872a82ffc1d0a1a2f0aac83dbc14ea098c8c57c2ffc0a9a04d10ac2811ec2e4a053b029382c9c225f0e4d078e82eb22c5f0e610d17c5b0c245f0bab02358262c1c960e8b0715828ac38451bcf84ff813fc1caa0d6d0222872e4091e0ba505ef84b3e08a204d10a8c838ba319f0bff0716829b42c9e162c8da7c653c15d1134f87be82a0c090609f28ca7c36441f221db7051c4593e15161cf68d27c100413120e55073082e9425061917028d82c6c1e36049b04c582e2c1c960b4b071583aac13360a2b053584c3c1c91108f872a83a943785170f873385c241acd130f84f48102414120e310298838a408520481029084fda381f0401072a82df43ffa11fd074286adc090113f7872a82df417fe0f39059c8261408b20e750781828b239ef0dbf0fdb453de17fe1cb7085b83a2c1b16128304c582e2c1cc20e9b07cd8273c299204d1056883a4414220b2d0286837323f6f0fff0d938445c236e0db68edbc3df40a460e230871446de1ada04450f1b45ade218a0bfe8d5bc12e413320efc8e5bc2ffc12ea046105c6442de080212fd0da281202366f0b3304b9810cc36b610e30789810323c6f0d89059982ffc0a9a175709a485324280a04d1056882da41ed204b50853814ec09ce188907838121c16760f3b05338359c1cfa168b0b5045d5e08020989072a82ffc39720e2f02478398425061917028d82c6c1e36049b04c582e2c1c960b4b071583aac13360a2b05358392413d204090504838c40a620e29021481204145a0521073a82ce42f0e04588c8bc5d1426c51117872a83ffc13aa0b5507aa836dc1ada044509f3872e41c5e0ba5024744f9e1b120e55071c8532422321405026882b44091e0e9105b4839a41ed20f91050883a941b4a04b506d7827bc1cde0be5085383cbc0a76054702738385c311214310243811041e760d67024b839f414a6043d02898431c094a0559058285d2c3ba110a78a0487b8c17461eda8d93c36241ffe09e308e383f5416d20f95052a836dc244f0f7d06b68134408f60d7b029d82aec1c2e0e9707298114c1d860b9288e3c3ffc3c8e0db68b63c126c2ab20b4b0530829ac1e7118c782258296a218f0f7d059983fcc1f860b9289a3c3df4228e0b9307e18438a228f19db05994791e17fe0d6d02228781c1e5e0de30bc38532433fa12ba8bc3c10041caa0b7d0717872e4130a048f05d283984250613070e3d812041dfa174504ec8126c300e0f388983c10041c020a9909b186de409711e0787be863ec200e0453072983b0c37f5180785a5829aa200f0e97055d835ec25011bfb894083df408f60a7b029d82cec130e04e70223811e414060f1109c1463ee16660f910f4081344096a047b06bd838540a760abb06cb83a5c12e609930229471ee08020adb06ed8262c1696051b02a5812042e8a0ef50b59837da23771149025a47aee096a0e7d0b45825f225770d890a64813441cd20d9107b4854ec1ca6140908648125a2a770b330a188268c09ce0ae704f3814ec167604bb058b82f1c174e051705538114c398a0b930cedc3fcc21c511db8b7183bf23db709ff06ff8406c0a3e0ebf04bf811fc28b6096d0aad8662a36b70b3304b9873841c15155b87be8139c0a760b0705f382ae4178604628e2dc28f421f1145b86c483df416660bff02a68706c2436) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1b079c8648c1b1a0ac3077e4b9e60a4e0b2706cb839342d812a79872a83eac08d60b8b07258372c1ed60a2b027c82b541dca3fb98758828225f7329491ee48aee408823b3895dcc10041caa0bff056d83b6c13b632c904c582e2c08960fa107e582eac16d6041b04b583ce43ffa0f21029083ee4131a0d8d053a81334159a04f9056a8102441b235e91c444ece61b7e3938959cc3df4167a0e1d1ef882a0c319a107e929cc37c45fe1393985008f7647e92283906d08c8e41b023e4911148e9245bb1323987ff8143c1fee0dd705db8283c7c9223d8941cc2df417fe0b8d06c6839d41dfa157f05618262c17560f3891ecc8b643d813dd998a48c3625bb32a2918b489b6423820e6705b3814ec09760dfb04bd8cf224db309ff07ff82cdc3f7a09de916cc399c16ce053b025d837ec12f61b40946ccc0241b1130d997ac8e22241b3048f07ae82cfa5eb30401153482eac08d6098b072583a2c1c560feb0515812041f8222591f24826241caa2de90724827a414120b31072e82cfa44b3040104c48395416fa0bff1af4837c45a122de9072483f2413d20409050483ec416420a310598814c4131a0475073a83bf414863de9174c4fa6646e23e20974cc28041efa0ebd04be8399c12ce0d6705b383d9c0a760b3b079d812ec15760dfb06d38139c1b2e09a706dd825ec152e09c71ff48a06452320db507da83a7252330d891b0c8afa417920de11f104d86614020d8907be827fc086204f7057b82ddc143a0a030541875e250330faf08f683e9412dd3fe986c482ccc1bba0fdd07f6810fa57d30d8905e488dc436813de986c0828025bd31d7d072a4d7a614022229075e825f41cce0b67029d812ec1bf60b2706d3825ec79d20d8112b44f3a614020e5507be83ffc1b6a0bb507da814dc081e0bad054e83a747f920a5104e983ec415b204af024a828924ad32a2902478d9a462d309ff07ff83afc3f7a0f369b34c3ffc1b6e0d610da04a9a608020e5505be814cc17fe1bfd0c9183ce435860efd026c82b0c13b204c307a18263409020a75026682b341d160d8b07c58262c1716044b04e583f2c16d60e3b04b5828ec1f7204f9056a83b540aaa09e506f283ac41d660a0905f982af47c92097d073382d9c0a7604bb06fd825ec44520a0107ff898a442520f811914484a61ffe3029079b86cf40a1d262987db8293c60512a2987ff8c8a6649209d69114c27fc1ffe098f05f78147c1c6e1fbd07fb4c0a6679219cd02474ff2614020f7d06da83ed41ade04f1074e4cf261ffe1b4106db4f72608020b7d028d8126c13160b4b074582b6c14d6162319044db261dd23ac89364c3ac436f93ac984f483922559309e5027c4cb2608020adb06ed8262c16960bab02a58588c09020a99025c4fd2608020b7d05ff83984171a0d8d073a855fc13160bab079c82b0c1e4211da94a4cd42462930e6117248f9261aba048e9724c280474920d8115244e92617020a009524cb1242199324984ff82bdc3f7a0bb69624c27fc09fe1fbd02474e12612fa09bd17444c1261b120b3307338259c16ce0f67029d82cec09760abb06fd8365c142e0a9704e382f2412e637f107f286f425d130b3304be835f40a7a3d090ff04ca261e860aac9144c28041bf6053b023d89226464204d09c44c3cbc1caa09851a8482f7a7e130d89073382d9c0a7604bb06fd825ec26fa0bc89e84c780c12e52d09891786b0a6a13040105be82ffc14da128312048146c0936098b05a582b6c14d632098c9183ce409720efd054c84e4248130401080185adc0901300985d4815247c413ff184f4868225fe30d5d0fde4dfc63b2227f187be82ffc0a9a1a5099f8c114c1d860e529ef8c280416a235f187a0836a24be30e550774839c4081131f187e5828ac13160e4b074582b6c08d61c0e9578c3f8c269e0e529178c2ffc0a9a047b020b82c5c1ea2045302488384a41e309ff07ff82a2c1d6e0d6107874edc616660bff02a686afa46e30df11e908cec45d620e3505ea82f7c13fe0fff07de8e9c412fe2fd1055b4e9c664e2045108664c9c614020bff02a682d047762053b07038149c164e0ae9072682eb41e3a372108664eec608f60f5108664cec6140209ff07ff83cd439020a8b06cb83adc13be053b02288fc825d63162d06de828041caa0fff1c1883f54146a1b710222836141f0a0ba5021b858bc146e273117088bc824e630a0106c482ccc17fe054d0250839a41bc20ebb04dd836ec0a760b3b079d8557c1c8e0a6706b383d0409820dc504be839f41ee60ded025e4e0c61ffe29e11be882adc1dbe2fd182288e5826fa30a0106c48395416660fff1788812841cd22451022883944086e335107eb83784174a162f075d826ec1b760a37029d82cec1e760d970aaf8285c158e0d67024b812d41cfa0ef305f2825cc1d26107e99a8c7dfc12fa0e7d12a8814ec78a12551859982ffc0a9a04e706cb850c43af20f17054b82cec09760a67076389f8278a30b3305ff815345fc12451859982ffc1ffe054d059b83e44155e16bf05008395416660dc707938369c1b2e055705b083b3c1e8204c105d2858bc16de155f1048825cc082a04b502638271c16760abb072383d9c1b8a0f73073e48246166609b30d9b4bc4614020fff168882cdc6e420b4107a883974373d2d118500839541ffe2c11195083f5c174a3a111708c14ec1d760a8106f04e8461ffe2f211c00828dc345e04369608c7dfc12fa0e7d059982ffc0a9a3be1029d8bf861e8e046713f0c5a2c09693be185ff815341c0e052705938155c75c20ae90726871f253c30d8907ff82da41f2a0d951cb0895841b6d3ae1850083df416660bff02a68149c164e04e706cb8393428620973026082b0408da1d7907b9813cc09260f17050182cec1bce044292b0cd98452c1396198d083b7a52c32c6105b782abc2c5e0b6107674d9861caa0ea505d282d84099d326186d7827bc2c5e0e2e9630c280417fe054d022082d8416820f51023d825ec0a7604bb029382c9c16ce0e4d05d6825f41eea0e5d0717846bc1b5d) (ReplayFast.packedGroup 6 0x9ff06ff839fc169e095f027f82a2c6939369d87298125c1d2e0f3b055d8121c1af60b6108044d27613fe0aff05ef83bfc09fe0b7f0941835b4763a11cc938ec7d4c35d53b1d858b8125c663b053b079d8139c090e0b610c444947614020f7d028c82c641d71211d872e836727c3b3b4d054f8100416fa053305ff8973443da0d6305b1812cc15be0a6d1cf682dac1ed604eb05758262c17160e4b05a583a2c1c56042b026d8366c6e2a04809cf6c395415f204d507bc487b608020989072a82df40a6609ff06ff82ffc1ffe0ed7057f83a7c13ee0db706df82f7c1dfe0e7f05a782efc12be04ff05bf8a48414da0d6d1ad6812041d160f8b09418262c089609cb07e582dac0a36052b04b5828ec1c921eb30774813540aaa0de512a2810241ef20eb30276829d41f520a7107dc82c4c1d1a0e0502a189dd26b5b0989072a837fc17fe09751e968262c1e960b6b074d82d6c0a820a2d025883cc4087a0e3d059f839bc1ae60de50732839743d660d7d06b58c1241c960ba90595839227a5b098906c4839541c560e6b072482ea41dd2242d05c5810ac08120a090538812c41e62252104f788f34167d242d872a837fc17fe04cb07b58266c1eb605410f59828b409620de5071e48f361cba3dcd993a8b73617920b6109a44973608020e5505be814cc13ca38cd077c82be4150a0b6307dc839ac12d6098b022583f2c1f16274c9c66c100416d60f6b04c582e2c1d16042b13a6ce25409013b4d84c4839544f1a0f890224827a408020b7d05ff82bfc1afe0bdf05368fe3409fa0af512268262c1d16048104ba8e2542cc60e8c9226c3f2c155638950504814c41f313f8d820082df467ea318c93c6c100416fa0bff134682bfc153e0dbf06bf82f7c67ea0a6d18c6c120425060b030f914ba3664ea1e31058b49a3617be0bff053682bd4153e040104c48395416fa0bff06df8d8341d1a0d8d04ba8390c09020e8b06c583e2c13160b8b022583f2c1f36052b072483ba40812046907d482ab26c1b040104c4839540a360f1b04c58392c1d160e2b0515812041c920a410dbe480361caa0dff05ff82b6c38c6098b06f28764a67eb040104c48395416fa0a4105cc83bf415b609db04c58112c1f96052b1c4a828241dd20e48997ac3954174a0e2e9e7ac100416fa0bff17ba8384409460481057f835fc30a12f75872a826147c292775877b810041caa0daf059f83d7c21a20a850bc982e2c1b1604cb024084bf4096205409b3ac28244ceb04b102404e9d667e20f7c953ac15447e11327586c483df417fe054d149a825f41afa3c9504de83af432220b3d075483cf413520d9705cb8115c1e76053b059d812ec1f8e04a707d383b9c08f60f8707a38105c162e0fbb028b82e1c1eda04b504ca811e46e6a27f105c9827f41d860e1307294dcd61efa1f8d0501828cc5a6a0d9d07fa873125a6b0fff0778815441ea20db6949ac2ccc1cce096705b383d9c0a760b3b025d82aec1776050705238151c1b8e0f2706d38139c1b2e0a0704d38285c1cae0a9704e389754142a04b505ca825cc1e7a1ecc92eac3df41ffe3a5507788935413fa35951e6a81454096a099502a88fc241b6d3cd58599825cc1e2637f0926ac36241efa0b3305018d15412e637f1182483a4c141609bd02198264c0a8a1cc5025a82a740a4a0f2904d483db408720b75070e850c42b593a5587be8be541406345518248151470a93455879e8145455e138558599825cc6fe20a0b021982c925f2b0f7d04fe828cc732a0f2502a28c1241e7a21951acac3af409261f429ccac3df417860a2305294865614020fe5182482a041b621cc506d483674335a0f6c9e4ac2ccc12fa0d7d04de86842712b3ff1072a4a2561cde0fa504f74825609a20ad104ae85a826e2b040104c4839541bfe0bff072483ba414120e41025882f341b9a0be3071e4845612ba177c9f0ac28346b8a0e2d077b8397c0802098905be82ffc15fe24e5020c838641d1e0f8f028082bf409720bab07d5811ac14d6098b05c58392c16960e2b050d83dac1456049b1172839244be20df506c682634099a0acd07bc48b961caa0bff0288827941af124e584c482df40a660bff10528e59442ca0e11054c812e41f560b8b07b583de41af20e6305b28bee272cb05330559812fc5f7121658200826240a660bff1d5282d941c3e0f8905248f7247e922da504c6839d414ea04cd05668aa9454f2098b079c83a2c1c560adb02408276430412da59cd283ce432463b249cd2c2ffc17560fab04c582e2c2afe0f6b06f186042754b0d7f17dc4aa9617fe09cb07e582dac0a360d8d04c682b3414ea2545027c4829613120b7d029983d9416c62fb89d92c100413120e5505be814cc17fe0ac307908cb2409020efd0ee083a2c1b160f8b073182d8c13160b8b022583f2c16d60e1b0295837d44be20e4902888ab227f8b040104c48395416420f21079c811ac1c960a2b16f4897126b8b0aff14e2497161c9209e902044a71608020b7d05ff8d3e4788a3e4505d583eac08d60a6b04c582e2c1c960b4b07458372c1ed60a2b024d8851414da240905c685adc08320e19053a8951416f20ecd06bc495161caa0ad50772827947f71214585c78b7e27c8b040105be83ce409721bfd0c9182864153224849e22c100413120e5505be82ffc156a0eb504da837bc173e0d9f04c6829b40a360b1b078d8262c17160e4b071582e6c13360a2b1542839240a2209e906e6838a414112a8584c4839541dd2040907d4811a41659248582008395416fa053305ff8b7e414da35090e3d8398c12c60d6305b1812cc1e662ff90790812041d160f8b04c58112c13960fcb05b58146c16b6052b05c6829d4700a0511136486282700b0e5506ff8d7e409f209e5071e4bfe608020d8d028d8262c1d160b9b0240838841e592df9856f8e2226bf3040105be814cc17fe0ac307908120465920e8b077e8262c1cc60d63056f83a6c14da0fcc9a7cc100413120b7d05ff82c041e020ed104e883ddc1aee0ff1053683f2c1456098b072582b6c08d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe49073382ea40a7613511b15c365c3af1262b85ff825d41c22042c9915c28041b120f7d059982ffc0a9a0b17078b82a5c1d2e053b059d812ec15760dfb05238149c164e04e706cb8391c1d8e0b6706bd8393412fa0e7d072e810f44c9610cd0da085b0417ea0a03070181104168204c107a083d4408a20bc904d483cf4096a097305ca82d141d8a0e2f020082df41e460e6f086882cfc1dfa0ab11c858d5040901264b87ff836dc14020d89059986d0416820f51022882944179209a9079e812d412e60b95193049e2e1efa0b3307298294c1426041307498124c12e61ebf05014a62e1efa0bff02a68364c14a204530dff8120c1426097d073e87d0c1cba053b023388bc40979288b9f858c22e16c2141b0a184fc2e16c231b29785c36240a920dbd06ca8edc40a760dc707938369c1c2e1cc509a34e42e15b609db04c58112c1f96052b1d298c14a4c1723f310908e02a54170d97022b814ec09760f8705c3842c248170b1718994e02e1b7e37f317f9838bc1cca0e6e97f9cafcc4fe537f3853c8a7ca4fe70f4f13e984a0257e731d314f983cba47e70f7d059983d8c085e0a6f07328da7253e70ad706bf83bdc1c5e2773023084bf41d160f8b04c58112c15560b6b04b58c8cc1cde0e651b4e8532413c60ad1050887aca4ee70e5506ff899cc154a0ea509a485014299209ef073f82b4409a2170f0b50839746ce71cd11819499ce1b120dff073f839bc1cca13490a028da74299209e3056881344142231b314d98117414ba16a1059f85c3c6d8605490f8c868e416d239b387348f902536721b317414c6ce2836245290d9c10041c0226b305888c0ca4d67273304c5838ac1cd63a531859810ac17160eab07b58c8cc3d6530b38204825c413de0e5d0b8785a824e670e55055582dac64660ef90542836bc1f2236c29299c10b41e1a0fcc9499ca54c091d313382898294a42670e55097e83a2c7a02098b077483f2c17e1323385be82c0c1f313c3387be82ccc08f60d7b029d82aec4ba5303386c482f243e321a3905b48c94a4fa70f7d0599811ec1af61519029d82aec1e9e25d382738365c1d2e1d4498e9cda74299213490a0282b4409a20d8904fc81244232604b49e69c256c1ab6098b05c5838ac08563b529869c2b6c13b6098b022583f2c0a563b539d298102256a7042b05c58356a46a7095d07b0874d4250a097d0ff0835f252a70ee10d7c4c54e13123a530504810240a620a7107244e94e131236c9072a4c94e227e04b49129c10041d160e2b18298120248a73b1d052983a4c34f1305384c48b7a41412053107244de4e7e861d5907178ce8c2c5a0fff076b8da4c1b6d35938268811ec12f6053b025d8365c16ce1c811c244da4e15160d6d077f828041302098906c48395416fa053305ff8c58c57c6281310f18858c1e8a0e9f05ef82d3c177e095f05228a364269214c905e482b4409a20fc90748839241dd22963053882a5414ea0425053483f1423720df3026182f4a50270989029982b741dba09dd022783e7c29ee04de95f1c3df416660ffd020183d8c14e60e7306fe8a3644e3a369c90f1c257c1b120e55074f82f7c169e0bbf04f784d2429921405146c82f2415a204d1055483a44096a0f1504ca836bc150a23631b618434246c70b7d05ff82a3415ea0efd06f18794a52c736c3059f4c58e1cca216385bf839bc12be0dbf05be82ffc1d3e0bdf05a782efc51b227a3053a82ac4151a11b9057a82db41dfa04d304f649e8e167e3cc31b6182b4267470e5504ff83ffc1646048d058683b5c1d3e09f706db836fc17be0eff05a782efc12be04ff05bf8a4841ada312302328399413de0e6f07728ac8c1dd20a7105f882ac452452b2384c48395417fe0e4904f4814c40a520a3d1491cc08c167d312385ff8ec742992369d05298134413c605130748828b4155a043d055e839f41cce10c906b34c08e1b120bd502328397433e63849073382d9c0a7604bb06cb825ec152e0ad102688294c6d8618fd02a483da47b8136c386c48397470920e67029d837ec2c813cc386c4811ec12f6053b025d837ec16ce3b4305e44fd0e17fe0a110288836fc66853b43859e839741af9334384c4839541c920ba90774838bc1b1209ff06ff83ffc1dae0e9f04fb836dc1dfe0e7f05a782efc12be04ff05bf835b415a2047b0a8c814ec086a04650732837ec13de0e6f05e4829c417e20a31055885ec4167a0b3e94c1c3df416660f53108e814fa5d070aff1b41c100413120d8905be827fc1bfe0bff07ff83b5c1e5e0e9f04fb836dc153e0dbf05ef83bfc1cfe0b4f05df8257c09fe0b7f14908111414da0d6d1dde82c8c7dfa0e2f07918128c79ea0efd056d8276c1bb6098b022582d2c1e960fcb02958152c3846048104f7825d4712a33f502a0812c41e620e49100682cfc512a0ba904f18394c1cba2e8c9f7ec100413120e5505be82ffc1c7235bd02888384409020e8b06c583e2c1496098b05c58112c1c9609cb07e582fac12b60f9b0295837ac1cb60e490774897c41412040905b6829c408d20fa90722827bc08ca3b1d05298144c155a04ad070682bd41e9a3f8d0f918140c15da0eb112a281312777b040105ff84a0c4b7a048107088d6f61c7239bc92dece2241c5d39bd879782df40a6609ff06ff82ffc1ffe3e1d07318278c17c60de31e6e83c6412f20e79076b82bfc1d3e09f706db82a7c1b7e0bdf077f839fc169e0bbf04af813fc16fe29210536835b47f1a0af5191e8da7416460ba305b08a3642ed5323d82008395416fa053305ff83ffc08ca0e6504f7839bc1b32048107458362c1f16128304c582e2c08960b43072183f2c0a360ecb04f583e6c14760e8d075982d341d2a2a8507968141413213cdd85ff82a7c71ba0a6d05ef4e37608020441024083a2c1b160f8b02a58262c1716044b05a582fac0a360fdb020d814ac14760ddb08668967408ca0e6504c48395416fa053305ff82bfc1b7e0bdf04f7839bc1dfa0eb3094182bd41d2a0dd3077282d0c1d1a0a25053a829c415a60e49029882b124b3b) (ReplayFast.packedGroup 6 0x95d0da682b4409a209c106e081134084e0a270713814ec1e760abb05dd8359c092e0e871eeb8294c1372048502a84f9de1bfe0fff052783cfc1e6e0fe904f08f0dc2fa53c779fdb8756258ef0d89052982c5c0a760dfb0d0182f2240ef3c3309404fede14020f7d07ff8dadc0a320b1907db82f5c1fd209e104dc82c1c090e053b079d837ec1cf60d67104a4dade1402098106c489cdc1bd20be9029a82f241bf60ffb029d83cec160e0b1707738394c15c227d6939bc2b84786e095d06be825f4137a0dbd1213864440a760f3b021382c5c1dce0e530bbe8294a4c6f0d8911c085902546f0f3102404c8de1efa194505994f0de1cce0d6705b3814ec1e7604bb02738289c152e0e53108a8294a4faf0f7d06dc82ee4732a0f8305014f75e1d7a095d04be4d75e7d2e13ad1dab8394c14a609e3074989d5c61ae0e5f057f838bc1dee0a9f02a7835fc1b7e0f5f103583af4735530d787b081344368209ad093a839f24eaf10051de34ed5e14020d89058b83c5c25d6053b059d83d8416820dfb06cb8155c140e0f51022882f24472e09a9137383a4c177a097d1c8d81474163a0e0b05ea8397c153e0aff077b8153c1b7e0d7f1ead83d7a472f0b331f73839f40a2a36e692cbc399c16ce053b025d82a5c60d53e9793c58d25c152e04bb05b38f31a552f047b06bd814ec15760e9718354d25e17fe054d1e1989e2c162e0f17054b814ec167604bb06fd8261c0a4e0b2706cb8111c14ce0b671df3839341666301704b983a4c177a097d023681144682e221786c482f247bce1b409a0bc362417fe054d05a485c2a602f0a01079e826041b120bc90228857f277cf0a0106c483f8408220f509ef3c2804142a049107a88294408f2178298f3c3ffc56ce0db69f73c2804168235f09b73c2ef412e526e785008362416660dfb06cb8c1ac17920973078b83a5c16220f3d059d82aec140e0d7b06d483d0436812b67828e8c31c17be0ebd1313825f41cfa0e5d021e82cfc17fe0a7515d3838bc1cca04650737827bc1562206704c58116c67360b6d04b88f34c1dd9206787e58256c62a60eed02958631c16d92ba7871c881ac694e214719cd8262c1756051b04c683dd47236053b058b89e2c5316326106d782f14381e289505588d502694f0e551993814ec162e278b14c5836bc63e20f59074285b1c578e098c9993c395417fe054d029382c9c72360e4d1be383dd41b5e098d07ac83a142d8d2627873382d9c0a7604bb02738365c152e361b0ebc4909e1b120dfb06cb8f2541791202786c482ea40a923e989be3c2944317d27c797ba82cba778f0b610da04af1e08020e55059083c8408120dd51d29864941e7129c787538269c0a760b3b06cb8259c598d26c7857f83a7c658d2ac785b085012658f051d076b8c31a798f0ebd073e4b31e16660e5d06be825f40a7a1dac9863c3ffc1b7e3d5b15dd82c8c460e368306db8d11c167e21471ca3838bc16c231d29ca3c2df41e4604a3077e4851e08020adb04ed8376c1316044b05a583f2c0a56054b1d298d9d2688f040106c482df416660e5d1603838bc1e4604a3077e82b6c1db609db06ed8c34c13160b8b022582d2c1f960bcb02958152c38463a53024082dc413de0a09079882ea464ea0e6f05e482f941bf60407029d82aec1e8e0e67052b812d41afa0b950be248c1e08020fc1070082df417fe0fff06db82f7c14da0ef5153d8397476f60e751a0383bf41e460e2f1603c92ec4f7534078200826241b120edb04ed8c34c72160b8b022583ec408e209710510839bc1f36052b0724827bc1f9228fb073382d9c1ece053b025d82aec1bf60e07054b8271c17920a5306ca8bc2c1f221a88947dc35f412fa053d055e87384155a053b12054edee13120e8d028d83c6c13160e4b0715828ac74a60a0916f48894c1c920a29130583c8c09461222953dc2624167e10d107468146c1e36098b0725838ac14563a5305048b7a416620e4893ddc397416c2384895ddc26241b120bff07ff8d0ec51760db7071782f7c14da12830c458146c1e36098b0725838ac14562de9072483f247d322dcc925dc399c663a0d66945dc100413120d8905ff83ffc1b6e0e2f05ef829b42506188b02408146c1e36098b0725838ac14563a53050481024712a04b1072482cfc17520a71072e8f73413dd343b84c48395416fa0bff05ef829b42506191716008936c77b716e3028d83c6c09360b8907748262c1c960b4b1b06838ac13560b9b0515829ac16721c2302048703c17b2046907d482bd4651124db85ff829b42506375a986dc2cf4142a0a9105d8836a26eb70bff05368645c58020f1b09318b7a27ab70e2d075e8b9ac1646211b071c8c8ac08020e5507ff836dc6c3633eb073e84344167e043d10358a62c1b5e0e8515cd88e6c13160e2b19cd838047f8a155904c64ae6e4ad63faa99cdccbac0801239b8500836241efa0b3305ff815341756051b04c683dd47236053b07a38119c17ce0417158d813cc09060e13025e86244531609a907548c984096a0b9502608a82c12e52b1b85be8e9d408a60a6306c98380c3afe0dae9c8dc2ffc0a9a0dfb173c4846e1ffe0db71445838ba6c370d8907be82ccc1cce096705b3814ec167604bb06fd8139c1b2e3a6b072b825ec090604530749825cc68aa2d6a99f5c28041efa0e5d1075825f41cce0967116c814ec167604e71d358269c1d060a8307a08387265d70e8b07158116c09023a5305b6812c414122b530776483ae1b120e5d059e825f41cce0b67029d812ec1bf6097b16b5c2f2417522be892b5c100415b630d304c582c840a36098c9735c3ffc64d6288b06db4e9ae1efa359505014c9ae64560e53052989e2c13c60e931cd5881ac1c5d306b82738d8aa40d72f7507974feae15b60edb06ed8262c17160b4b05d58146c1c36054b08fe837d434fd39ab82008262416fa0bff071783c8c09460f2f077e82b6c13b60ddb04c58112c16960fcb074d814ac1536054b1d298293414122d2b1315812045bd20e490288894ca5a570989021e838a41cfa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52b02a58e94c25fa22beae90d7704bc42048ea690da48409f60efb029d83cec1b2e0d671e4a5a4861b121b29074482d9c165204bb04bd82b42bc430eff050083a0413fe0fff211082cd439020a8b057b8147c1d7e0eb710789f70284430e5504ff83ffc90425fc1073b8147c1c6e0d5d0bee87ef4134a0faea410c3ffc1e6e17d306ae8c5a4154a115cafe0c433413fe0d5d33e08b2fc15ed67c186b0858b41caa17dd169f878f29783047b04bd814ec09760b67170f5f70639721628aee0c39541bfe0df105d29e7041cfe45c187f484332f3830ed7056b947043ab149c186c483e442c8151c185df8280417020e9f1ef4827dcb5814ec1827383b9c0a760f3b073383e5c598d5ac188668478c89814ac184c4839541b160f8b05c58112c0956052b1d2983924152a0a7105345130652426f410b16811141ebe0eff07b088a3cbe821d4118df57d0612ba19f2b7a0c28341cc267410222858b2ce83054f0b168397c15fe0d7f077b9f50416460b7f077f89afafa830a9f06df9310408ba0eff06c483df416662027332083d8c1dc61d91058b83c5c0a760b3b06fd8111c179227c7050a8458acc83040104c48395416fa0bff24c08c79c1c02097505368b004171a12831ded5310608824c0105e282dfc1b120f7d2a408c6fc93020a5d38c082cfc1b7a32df073382d9c0a7604bb07038371c1b4e04e7070b8265c0aae097b054b9e6048b020f91073482da43b0609c30863865f41c654581924482802f3030a01022888c8445b14981937f8c79ae3030a0106c482974167e29c715378399c12ce0b67029d82cec09760dfb02738281c142e097b054b82f247e120b11186d82ec415a20ac1159c5520614020d8907be82ccc0aa60b5307a99680414ba053f3f009d4041afa097d059e83af417920dfb05fd814ec16760b1707bd82f1c174e2289368082a8413422982b680c731413e22982ba80c28041b120e6704b3814ec16760dfb04d382f24167a0bed05e081072fc030d8906de825f41cce053b06d3826742e4a0e691b90568064dfe162f06ef826bc1d7a0a5104be8a6fc1cce053b1c00530061efa0b33117f89bfc16fe31e705a983d4c1b660eef06ef83af412fa0e6704b382d9c0a760b3b025d837ec130e0da702238285c12f60a9704ce82a7415e229bf110b83ab46fe126ff820082ffc14da24db0dc148bfe14ba2fbf077f8c6fc167e09ef196f8399c12ce0b67029d82cec09760dfb07038371c1b4e04e7070b8281c152e347f06c483df40a920dbd057883654205a0f9102288760c138610c70a448280a68ff0d8905e482cf417620b11193a810d41b512fbf86c4876441c7e0b17054b814ec09760dfb05b3835f412fa0b3d0fa64a6fe7e12097c98dfc397c0a9e0ad7057f843344d7f0a0107f483b5c130224be915fc28241662272e965fc39546a7e169c925fc395446a6253f022e8acfc174a0dbf077b835fc153e3cde959fc123c2fba173d072a8b4fe134a0e6e9a9fc26943f79253f911f83bdc6c7e2ff105fb82c3c1c1e3cde9b1fc3954134a048f07378f9242fb9223f8200826241caa0b7d05ff837c4174a2edf07308b4bc43be0ed104e883ddc1aee0ff1053683f2c1456098b072582b6c1e36394709814877e1afe0a9f156f4bb7e1fde097706af82d7c79bd2adf86df8f37a65bf097d06de8a9ba79bf23ef058b83c5c152e0e97029d82cec09760abb05dd837ec09ce0d9702ab8281c088e0a6705b3835ec7c3e0df11b2f84bac6a3e0da1022e8b4ba6cbf2e1f06c481174553e0da107b088e7c4c3e0549072e82ccc17fe054d06de839f4097a0ef3027982804168204c1050248e7e13120d8907af886bc7112394705e48276c61a60fc90225814ac1c9204711b414aa7e40ee2353022083d7c08020e611c448e51c15b609db06ed8262c08960b4b07e5814ac0a963a5302408708c60a62d4e9a8fc362416660d7d04be83ef4177a1f409f0fcf9245c3f097d06de8909a4c3f0a0106c483df416660bc90248828541ea23df1025083cf414fa055104b9813041326045505028382c0826127c91f7c294c4a72048f1a178368446a6346f022e83d7c14ba356f15778965c1f7a097c9577c28041b7a097d073382d9c0a7604bb06e383c9c1b4e04e7070b8365c12f618fd086388c8414020d890250839a4729d356f85008b1bc167e2a6f0733814ec177604e706cb863f415022a749537c36241afa2cc7059e8460a58df25970f604d1be1ebe21af16978bcbc71123947056d8276c1bb6098b022582d2c13960fcb02958152c725e3a531397828246a9e3e2e90d7c2624175220271ca382b6c13b60ddb04c58112c16960fcb02958152c74a60e490e11828240a622d4e9797cf0cc589e2e2e9397c100413123a530724828245bd226749697c38b4552e25971aeb4e4be08020fc91c4a8b0bc7b1d3e2f822083ac25c5f0a0106c482f2409220a1507a8812840982294e9617c3f040901342f903b8ee3c46a6202f073083d7a405f2ccf022e867cc1ebe0a5d06c482cfc6b263849073382d9c0a7604bb06e383c9c1b4e0e1706cb825ec31fa0ad108638db0c1b220f690b928e53a599f0f5f1c448e51c15b609db06ed8262c08960b4b07e5814ac0a963a530e11828246a9e2d4f944a8cb1a6a9f04011c858a8da729f1cc508714a53e14a6224f029d83e1c1bf20f0502a8811e41f760b3b06c34893e09ce0d971bc74b13e1bf60ffb0203814ec1e760abb058b83b9c14ae378f87298c8dc14a53b8f954b85cac36821e030ebc4f63e1b120bc911448362417920bfb07fd8101c16760f3b055d83eec1dce0a570c7e81542451f0b3306ff829cc1ce604f707df876441fd20b17054b83a5c0a7604bb055d837ec16ce0d7b104a4f43e14020f7d0599837fc1ffe0fa31cfb8100c1ec604e30539839cc09ee0bfd07df82adc3b220fe904f082c5c092e0e971b4e814ec1e760abb02328141c090e0d7b0889826e409a20ea1051c83e4458ed39f785008362416660dff07ff8f9dc78ee0a1f07a482b241f660e3707f4827841502) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe5f077b8f7a415ae64d12e9083f3c151e09cf06e782b3c08ee74d12e6882a944a715cd186b0835749a42119cba68c123c65ea5990b268c38e40a9e575104fb93d44bea20d650770861b4497617d3082c57d461fee050f149953d46177e0e9f314855d46177e6351073b8107c1e3e186d07fb91144154a4e50b1a8c36fc13ee29533f28850c4611604e7029d811ec1afe0aff232882a9417aa0e65023281474b4c22932bf28d8944154a5451149953946bd22288b06bf989448ca30b230a1882d843ea61e0b146c8574aa4a33d0f07af58946a3227851125d89eec16c214051b3981342a8a30fe906b6911461afe5850bc28c2d842a31585184ff837fcf3220b35079a872041b2e0f97029d83cec08f60b0707739ae44c722045f05458297ad72309ff06ff83dfc15160a7eb1c8c37fc1ffe162d05458393c096e65912ee082f3acb230b610c4984022f323162d2cc8d2644bb820e2ea4c8c38e41f0a6190a8c8c2d842411619185df83bfc1d3e6e90af48cab1c23d96e9185bf8257c1dae0a0104c082d3cc522589106ff83ffc1cfe5f2106db58a461bfe0fff022e829741cfe0db7059f8b01c97820bd5023292e82b1230ed733f083bfc16fe0f7d338882e8c13461d5904af82d3c167e4ec1050159c461bfe0fff368882f541cca046504fb8257c1cfe0b4f057f965841b6d6d1184af8280413021d593ff08394c169e491106d089b1a92237e11029d82c1c4fae4ec1059f5f84617fe224f057f82f7c1e5e32c7053684bf417420e8b06c583e2c1496054b04c582e2c08960e4b05a583f2c1e56051b074d8256c0956041b07cd810ec0a560deb072d8376c6f257fe187ff8125c1e760487128e8ec741b6d67e187ff813b4ce420db704fb836241bfe0bff077f82dfc12be0e7f05a782bfc17be0a6d207082c8c16c21431146c8a70409ce0ae70773814ec16760f3b023d83eec1ff604d1056882f24938205510508812441f8235bd079784bf41d160d8b07c58292c13160b8b02258392c0a3604ab020d810ec0a560deb072d8da4a81c30b61103b83cbcad4212fd05d083a2c1b160f8b05258262c1716044b072583f2c1e56051b074d8256c0956041b07cd810ec0a560deb072d8de4ab2c3051d235082efcb4c2047b04bd814ec097604e706cb82d9c28622cc706bf82cfc21a265a0ad30c35fc1b125ba1059182d84286228d9026882b4409ce0ae7077383a441422053b059d83cec1cce0fbb07fd898dc1792055107e483aa409220fc1073e8d6f4157a12fd2560827bab7434da1059f92e861b120e5d196f82d8409a20ad11b6183da473654da185ff813b414ea65a184c482ffc17be0e6f04f7829b415620b61103b95a8425fa213307c58d50414e21c5aab50cba0c1dea2a7aa350c362416660ebd2f9083f741d9204730be9879ac1cce0b67029d812ec16f60da704cb825ec152e0b610529813441d5a049305c8838cc13e20f9caf90cc22c552e2d2f06d084bac4ead6721856d8276c1bb6098b022582d2c1f96) (ReplayFast.packedGroup 2 0x756413fe10cd027f811141ada0b7f2fe8917043ab15fd1bde88756414020d81050082e04ba420e2ebde8c280417020ed73ee887564219a0eff20e8858b2fba30dff07ff82cd439026b9106cb83e5c0a760f3b023d82c1c1dce2921072799644096d41d1a92882834153e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 60 ||| neg 66 ||| neg 96 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 60 ||| neg 66 ||| neg 96 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), (m.pinC 12 1 (by decide))⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.pinC 31 0 (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 41 (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩, ⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩, ⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 44] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 3 (by decide)), ⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.conC 6 (by decide)), ⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 3 1 1 (by decide)), (m.bitC 3 1 2 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 4 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 42 1 0 (by decide))⟩, ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 3 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 59 0 (by decide)), (m.pairC 4 1 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 7 0 59 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 59 0 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 59 0 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 59 0 (by decide)), ⟨(m.pairC 16 1 59 0 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 22 0 59 0 (by decide))⟩, ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 59 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 1 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 59 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 59 0 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 41 0 59 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 59 0 (by decide))⟩, ⟨(m.pairC 44 1 59 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 59 0 (by decide))⟩, ⟨(m.pairC 52 1 59 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 59 0 (by decide)), ⟨(m.pairC 56 0 59 0 (by decide)), (m.pairC 56 1 59 0 (by decide))⟩⟩, ⟨⟨extraU0, extraU1⟩, ⟨extraU2, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 60 ||| neg 66 ||| neg 96 ||| neg 107 ||| pos 124)) (b60 : f 60 = false) (b66 : f 66 = true) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [120, 133, 193, 215, 248] := by
    by_contra hno
    have : (pos 60 ||| neg 66 ||| neg 96 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 120 : Nat) ||| 2 ^ 133 ||| 2 ^ 193 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h120, h133, h193, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = false := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b60 b66 b96 b107 b124
