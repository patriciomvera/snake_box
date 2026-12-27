import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 4496384003) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341569134595) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 95118293049477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898509))) (.fork (leaf 44531361898505) (.fork (leaf 44532435656719) (leaf 44533509398543)))))) (.fork (.fork (.fork (.fork (leaf 44531361882121) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 6107160603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397517) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 31338833174565) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))) (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 1400875) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 31339638464533) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 59929625469003) (.fork (leaf 44535388872717) (leaf 59929625501773)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 43435743043599) (leaf 61029271330891)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985))) (.fork (leaf 44535388905489) (.fork (leaf 123709085573321) (leaf 132505178595529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 132506252353737)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 1744981) (leaf 64327672045651)))) (.fork (.fork (leaf 64327135158341) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 64327672045589) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307415701) (leaf 134705007206597)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976533143) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 123710025212065)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))) (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 132507192107217) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 70926889607261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 70927023824991)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))) (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4211023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 4227457)) (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4440469) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4424101) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4473271) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2e1401ff8b8960ea6b8710a5a43ff170fcb4d689df053516fbc0ea40771079783ed80fd9709a0ffc0ffe03e423e69b7dedc2c44efda6b852da1ff81ffc5c2807fb81dc80f300f9b07db83f681fdc495f1fcf0a5b6df7a19f013bf69d614b689ebb7df0a5a43ff03ff8128c5a6b44ef813c009e204f2053796fbc0f6287a547fb03fdc1d4c077203cc03e6c1f6e0fda03fb03fb81fcedc0a03ff0aa18b7e01ff2896cc39e03ff010a89d9a8cfa433f233fd1a0c8cfb067f01a001a0e0d2f036a834f80d5c069506db01b3087788b2f02d081f91a6b4ca61a26105a687b90a5a47ff16b38b5b889462d35a13c009e20a6f052f8299814d45bd607f303fa80e9c0edb03ca01f241f5e07e807af23d195da806085b370a5b433e16f25086c0738039e03a1c1d1c0e97074f81d500e7cda801cff0b8f464f36e6d0bb205da06278315818ae062c03ab03b9c1dd4079907cf03ee80fdc0fef07b323d39579e858103041194c0f7499cd4597816840fccd4d56dd4a10a4b6253c3a3618aa46068fa1a411a4c8cfb067f0341c0d540d5b06ad01b6049c4db1413dd5a7b2dba01005171edb9144ab812b00f3887884607d480ad3b01005171eda7e030416e110a88054503e201f581e7e87ac50c3c63aadbc16dfc1eac0f6742d34565847ba3279b6ee8a2e028c812205a881e7a8b461fc6b6ea57981e9f058159ed06462d3f16d91129e0f17078d81e440f2a0f0f43c336c580c100581123712f80b5169e4a08028b8f6daba255c09580f1a079303cb81e1c87884304016042484a4d2b6980f5603d701eb00f600f3a43040160498482b0842d0cdfead82969d80b0206082da2a1d985b503aeab6825b3f47d58b6a03d0c3e185b503ceeb67a8540864319e8459781684b66a8f9703ec83f58a61a3d1eb66444bf2d6f46e08200a2e3d0a88054502a301f100fac0f3f47d3aa4d10dcc071002b2210a444ec224b03100a40d11d68e4f43482371c19fc0715034c02bdd3d200886525b2d5e618b1d1f863f8236e36ed3b3519f4867e468334d5d18fe08db067d833f81a0e06d5035701b3236ec3ffd15f40afb02288227c65cc0401447ba2e3d0c105ae342a0015140a8c076607c301f101f5607d603ec918a1165e05a11481a18801f4e8e4f51258371c525a86f2038a81244431e1242897e19cd42d096b7897c74af611eed307193d0a5a452da3ff80f020efe077703bdc0eb0073a078381e011df4067c2d60d11782390296914b68ffe2d6396b01b5863b6e14b48a5b47ff03fa90cf85a7542785a91852d2296d193c8ffe2d512aa190cf80cef033c81fc81fcc07f4074d81d381db40f2703ca01f200f920fae07d783f3c0fd00cbb67f621cd10dcc2a7a07af213c262142969b53e84f0b53d5a75a1050a5a47ff16a4c1fcc079407d7942091ebc84f107a3218216d5c2969b4ea84f12d4501d780e80077960eacdf382d0cc6ead3f169fc0eb2078403c103bbc1df60eff03be01de10b0285fab4f730da0802881a040dc6368200a10380ee00eea030444bd82c032e68913169bd0e980ed7077f2f9926f9d64a10e880ec7261b0ef7847b2296914b687fe07ff011c8128c59a04214821780854042c021716965120c0907074db65f03a94100111ec8a5b432721ff81ffc5a1c42d4816a816ac0b5703a601da81dae079003c903e3c0fa80fab07e7a1fa40fd407ec47ed81fb811f608ff0407a19f00b02100644f5818200cfc8d06467d833f81a0e0d86036301b30b45c576e0fe10b8e591326290165e05a103f03687c0ba4863e02c922c9d153e08e602b222a382c4c3ffd0a940c5e0b110a5a452da1ff81ffc59f103f903f981fce87f407f501d381db40edb079381e500f9007c907d703ebc0fd0102f44f58182019f48cff6841233ec0d002a86589da1a281a5e069c0352835981ad60d7a06dd01a541b6c0511279422bea595c296d0ffc59ec43e1165f07db4296db37c867c2cf3165a90ec56796b2e2296e080088f6452da1939101e8cfa467d81a940d58596a45130289c0a2a051603a203b1c0f180f8607c703e581f3c058104f581820b39407d14fdbcdf9852d214441ffeb2266bbb816840f8aa4e203da29f054f5004ae492b0a5b43ff03fd81fee0ea603b881dc81e5e079807cd03e6c1f6e0fda03fb03fb8b350592844f381ec5b352442e9fcb0b2f9ce50a5b429f10dc50e6886e60390853c015fd2cae14b487fe07ff166400ea40771079783ed81fced99455432144625b42969896c85110f9dc5248200223d914b68ffe2cc1a2038120c0907074da3a781d4e067c04f5d792852da19391ffc597b4329032980fe4867cb2d90ffe2cba01fd01db40f2703e403eb9e3f4296d0cf85969b2e10f16b2d908f6452db65ad090209ebb2512a3509135928847b2296d0c9c85a902d502d5816ae0ca703a601da81dae079003c903e3c0fa80fab03f503f6c0fdc08fb047f827ac8cf83bdc45978160408008b8e47ffa16980b4207f043f031fb47d2a3e9003d0b64b915f6209625728747c98dc0f5b6c98a33ec0d4406c508032135411b43e98059322c9d17be0422ae6f0d1f0d8609ea83db411557d3027850d8601ed9412c9eaa14b48b8e432721ff8b14a85ce05cf01828182c0c170306030681d3c075003b703b7c0f2c0f9703ec83f580fec8fef02e482e5cb14e89462c8622cbddee56428af301fe614b48fff432301444b18c8afa057d815f84f24cae5104b016843a3e0fc66c5d90f58b1e88cfb068f900e511d688da527b0400447b23ffd19f40d2706a7835b8a4288690467f035ecb1ba0485421f016c008a49af202b823d1d152c4c6e0407a11107afc100511ec847c2c6622218088c1f954443812701ebe84110557859480c40041043df24ddd06743ffd08a4d8a6043f03d7d98dc3d1eb1860fc642d0aaad8583162ec87ac1f6a113b011555cd81f6cb0f30fff4214810b0085c4ecd467d233fd0b020608067d81a001a3e0d2f034e01a940d2a5347025b137f8aefc3d1e986c1e0633ea296a171c864e43ff16161173e05d00627818a00c52062a075381d541dcc077403cd03e7c1f760fde03fc017280b98065007fb36229165e588026f98f07a6aca2969128c58806c42016987fd429690c8c05112c2e587ea7f2a2be93c950f585d9205802c3b161dc3f2c7cfc48b07e560b429e4a1ffc0fff458312198a7dca24b03d9215f811d6a792468fb2b94412c0cfb0e8f835b80d8a06c8263701651164e87a64557a16e510fc088708a507fe042f010b89cd33b36080088f7452d2296d171c87fe07ffa15a00898579242a0015040a840a860543817440e8c0e8f03b283b380f1c0f8707d501f601f6c8fba040301014172c0b9a2bcb95e650c8c579a44a301444af388afa057d815f8314827926572882580b421d1f07d335fb10852042e0227018205df44dfe18b12c31d1eae8f3e44bd96000aff08498046b814980920d807467d8347c11d488bb023103dad0974097602900c0052fa886e602da0375c0deca5ce0ffc0d3606a781b44127684ea45b78c37852d23ffd117e05b0051d016253d209aef0d8908f6432721ff8200c8485467d834b91b3406d5068382fe80db95dea11ec8fff6bd495eb8200c8485467d834b90d140d1f0352835981af406d50683811d911d686dc046d86ccc0f78d7d2443f0a6c5af564c6e1eaf0a5a452da1939193c8fff422927cfdaf56b059029cb04440a3406544335031e8191e8649462d02c3817dc05704308031391c9e872843952371c0dc80dce073301cd81c2e0cbb4334a29fd0a550ab61ffe88bf02d83e92847b335cc7ffc19391ffe88d7163a223ad16de0d1f4348233ec19fc06d906c39359c32a416045df539ea90155e4e1f7c8581aedd0b2f2bca13ab87df416709be63bea08008b8e43ff15cc5129e04a90255025581cee0e7a03ad03adc1e2e0f1b03c881e541e5e879905cd81602bbec21f826e55de41ddcc7ee9be71b3390130a5a44a3576d86e321b951b9e8dc7037301ba01c9e073407231b4282d34df982b909e49412c05a1078f35d3daea008f6452d218202eb42025176a8c31d90ba09a74787a1e19088c57514352a353919f60682069381a68090a8a3a3d21573d14b5574d1fff0fff6ba5221f80f0c860890bb06080bad0809414b4aed51863b2174134e8f0f43c335cdd19f606a504dba1371146c061003c4b5be8627429690ffc0d4f0368827398eaa13a2080088f6452d21ff81ffed6a74203010d810dc086f021c01ce00e780e87074703a5c1d3e075243aa0201c849a0ab62b65a2bec7a78bbe8432315b2895ca209605978f77d0b421d1f04a301d25adbc8429030408094ae0e8cfbaded0a5a43528c31d90ba09a7439f212b809b889b74308028d8189c87414394a12e812ec06e65c0f0a5a46a781b440db21b332b71120550dac8cfe03530bb54618ec85d04d3a39fd12f6073e4257027390a5c26de5daa30c7473fa25ee3add1fb408a4873e43452345d98dc0cfb0340039fd0d3c0d4f036501b440db20dae0d998bbed34d84a618eb756c577d10a5a452da1444987c894e0e750a5a45978f77d0b4205a604a301d251d5c8454428881a291a2e8cfb034001a781a9e06ca036881b641b5c1b33240aa2fb834d84a612b55210a6619c15c88eb61fd61cff0400447b21ff8acd888ae04578116008b20739075b03b180ecc0ed6076f01dc51dce04041dee22969165e423802d08f6694316876844a30144411d48d1f43482349919f60cfe068381a781ab606ca036c835680db01b33177da2fb834524a6129a401d8108028a5a504b0c31d62c4c85d026403ae9082084ba075f228d927142969171e8c9e43ff1445d128c55b142ec8176818ac0c57032c81968196c07560775017500cac0ff742c082969ac488b2f0304158bc430c85a1028881f99a9aad4b8297483d9908028fff42b4015c8520686200727a1ca51b8e06e606e3038980e2a06fa0bad02b3c5d6e04104ad503d398fdad3b2021513b3519f4867e467fb50e068343ffd0afc085e278110a4c86ca44b8454788f2947848aa7595d0fff67f2a2bec0afc06080200a2969ab8c0c9607fda1444abe4d60b2b06a371c1b8c06f22b07318fd8cb4855a054d84108a9408f7870f058d0a9cc100514b68fff42b4014f03a3e86f246f3a1bd11b8e06e606e701bf81c3c0725072781b941bf60c4e5481830b9135e163c020821568a6fc1f990b3c55e84e8fa1bc91b8e0e4f03132a40c97ac42261ffed5de46e3957601e9c887e20173558ca9aad2e9a75f040147ffa15a01c340e1e0b1a46758200a3ffd0ad00dc6071301c54159e52e907b3242242eb42903575b81ca5082086e6025c01be84d3c100511ee8fff42b4039791cbe87304398a371c0dc806e606e701bc81c360e3b039481c443a3e05c542e32d33831343ffda92c4fe5457d02bec0afc4a9c2ab68100511ee8b8f464f21ff8ab14881f073d81d701e340f2603cc220581756079c4ca5864ec181c0626462726b456ccc0c3e066706a601976946c4733212180b780dc7456f55705a960a2c4080288f75ab2a3038ab02848e6b0d08f7464f2f2d9145c051903b2032bc171e98ef0c6d91851189c98dd421481798179c18e40acd07fe075301dcaab2c29690ffc06460288955841d4c077203cc03e6c1f6eced60b3854b8a6b50401447ba296da96c553742060206c08740876043b810f0091c091e0c52153580b381f1a101288b5caa82074a697481d018c6ca1fd5481aa1e588648a770214852cd9184159a14b6a2c14214910c81cfcaccf16ed01899a1c4853c47295533476781f10a9ac6a46080288f747ffa15a0a9c688b6045d024681236040a0487062905e2a059c29ad22fb83e3454f45160a10a4886443d6075dab6ac0ebc89af290f10fa1110c550f056322a682fa8adda0c4031b8857bc3ffd0ad0044c02ac81580a9fc8dc7037501bf81c5c0e56022010d5c1634858e566782d9831d42e3d1ffe85680226038fc1ccc178645dba1ca15a28b33e0ed2d2e903af2809452068e4f43942371c0dc80e3f070d85b71a9ca8429221944bd82b3260c42b2d5351399c871c471da371c0dcc0dc6071f81c4020a41503421481672619c2fb80b394d6a11ee8c9e53c9228b8145e05190244032bc0b3854bd6a5c82e3d31de18db0c6ea31391534061505e701e7931c844324214856683e3352e4450a4bd61ead0beea6b5042e15231a6c8200a2e3d12ae04ac073d81d701e340f260c9d8653c0b380c9e69ad22fb850d4243d431321e21187c54992219126881e1c8f1f430b06a6033de0cbb4a5305c682148159533de5c8e08028a5a45c7a1ff81ffe8b2f2a3aa255c09580e7b03ae01e616af685112a3f215f80b420f1f69ad34ba417dc07885481a48dc394c16040b424e7a478fb4d69a7dc8bee02148b2dc269546f1a170545e2a338861c0b4c0776075781f480fe228b442c08747d48dd39ea15f4219650c3816980eec0eaf03e901fc495ca747e080288f7452d23ffd0c8c05112a122206c10ec0877024702478a8928afb02bf016840e94d35a6974946a4a76518da9e04058102d081d298d0ed35a69a714ba408544ecd45f71188919f4867e467fa34199f660cfb067f01a001a0e068a069781a700d4a0d6606b5835e81b74068903630351c1aee0db6036601358366744ba08028b8f69e0215100a8a0546076781f100fac0baa29f693c083a104e7a42d094d69a69c09c707d3a2fb8a7dc8429021513b350ac88cfa433f233fd1a0c8710467d833f80d000d07037301a281a5e069c0352835981ad60d7a06dd01a240d8c069506a3835dc1b6c06cc149a01358366653431e7f227699e90c9e47ffa2be815f6057e02d094d691f4e8bee2974946a40f58d3b203100a40d1e7e8e4f439421ca51b8e06e4037301bc80e2a0e6606ff0395c0e6c071002bd22bdd5d80056445bb82df8110c0429065db0f5808a48616043d019a5138c896f18ed0fff69bb34e6915f6057e14ac21684a6b4d2e928d482fb80ebcd3b216d58ebb87ffa21f88fdacecd4216033e90cfc8cff4683233ec19fc06800683834bc0d3806a506b3036fc0d2a0d4706db01b3009ac1b33a5794f0214ac21684a6ea535a6974918bd8fda842a2766a33e90cfc8cff4683233ec19fc0680068381a281a5e069c0352835981ad60d7a06dd01a240d8c069506a3835dc1b6c06cc026b06ccca6e344baa6054d76085c42ea0d361480a90943ffd10fc47ed54eb13b3519f48cff467d81a000d140d2f034e01a941acc0d6b06bd01b541b740d472731d1a782c094d29138f39eaa6ae4ecd1523522c867d233fd1a0c8cfb03400341c0daa0db603664c0b821709dd087ac293d08ad058129a14e7a863fa8ab847b211883624245e11d54e63a25d0a5a45c7219391ffe8997030414c3910fc47ed421513b3508580cfa433f233fd1a0ca9e3467d833f80d000d07069781a700d4a0d66036a81a240d800dbf034a8351c1b6c06cc026b06ccc5308428e432a2bc0818f405d24647a2f6817ae52aa140d2c59d136e8a4f025b227d86eb61122897f4c2a584c21e125f04c6e847ba32795daa8a2e051781464091052e80f3d0fff457d02bec0afc52f854aba1684a5d207ae430452f2a96e216840f8c8608297483d5952068e4f4394a371c0dcc0dc6071f81be82eb4a836138f2e9e171e8f565452a188033e88e4f43942263c1b8e06e4071f8afd11e6548cca54884292766a10b0085c0450067d219f919fe8d06467d833f80d000d07069781a700d4a0d66036a836fc0d2a0d4706db01b3009ac1b33214722fb8a57805a10feb4e64847b22969171c864e47ffaa6105e04065442e9231e817ae52aa140d2c59d136e8ad7052793b8425b423d914b4852e051d0337d16de12168fda0400552310f58a4649a6c291c948f91a3e86904348a349919f60cfe03400341c0d100d27034f035d80d8a06d906df01a140d300d3a0358035ec1b0e06d0035a01b60159c1b332928a100811b4527802d081e811eb4cae5104b0b09a637423d9171c8fff693081149087c056c056b012159da8526643170323d0b1085ec058f831fc130ea92a14b4864e432a228f8149ec59e0800864e43ff03ffd1136083f0fcaa22fc5d6205b0032a231e8191e8594462f01610d8e4100111ec8b8e47ffaa4f487d0880f42242ff99126e049c023082a58082a8bbe02e9225a90c7c0bd726a104004475a11d911b44be287d10cfa467d8347c11d688da2200c3e884e3d1f1a916233e919fe8cfb034001b5660ad489119f60d27036c8a8f536660d266331428e868f81b54547a8d2e468381b72605c10011ffe840202220236808a488eb421f0347d19f727960800d20711ed0400447b3481119f60cfa069381b28a34e86d846838349811d68476445fc6ce836a8a91a8d3c100111ec8fff436ca36d90db88cfb03400341c1a3e4039467f834b811d6887b021f0f318407c1684412c060805c7219390ffc0fff65eb12174618e87a044bd821f8805c842a2766a113819f4867e467fa1a051a0c8cfb067f01a000d040d07069781a941ad60d7a036a836e80d500d6f036301b480d2a0d7706db01b080d980ace0d9981608a012428e427522f5c186e866e0557831e82c941ff81d4c077207cd83edc1fb40fee288d07ced873005a103f23456915f451ac44e3cbd683ff01ec5a2d7469a085c2a4698291b335df70997052da2e390c9c8c9e43ff112d90852042a2766a114019f4867e467fa1a051a0c8cfb067f01a000d040d07069781a941acc06d5069f01ab80d2a0d4706db0355c0d9804d60d998bbed17dc4a612595944900f4aa9841781019510ba4866a2769018f019768f7f4647a14a4098c063004d321ee50df4852103730385853fc2e3d3a3ec4b643792379d08520dc7037301be01c3c06e5039090e4529e009a644c78a829800c15c896fc4474673d3295c0ffc4474421513b35085c0cfa433f233fd1a0c8cfb067f01a001a0e068a069781a700d4a0d6606b5835e80daa0dba0344834f80d5c06c6034a8351c1aee0db603660135836662efb6530944b80f4ac37b5910d124847b22e391ffe887e218e2bc257bf604484f9f81271fb0c296d0ffc43ad21d524041148e0529046b83dfd18fe141a1ffe857e2738aae983ff1438ca2200ea603b903c19169d103ea1c850e92875943fd15f432e6288421d22355c296da1d0894e09ca144050e8a07649be7086b24eb13a5a85c143f10b011a0a080288f7452da15c8a1de881e045b022dc1234091b03acb093c129d3a029be60efb077f81df1588c1d581dd53f9e1cf7437e0eb20eff03be039d93c94a4fa0f0c271e86f4189920188b662967075c9fcd0a5b43ff143481d4c0772078322538876087fe059782d189cda7cee08028a5b6862a20681cec894e286322cbc169e0b460757b2f583a541604a084296da174875c0777a253885648b2f05a782d180f38cbd61e3f50b72857a160254e43ba80f08cfe7459782d3c168c0ffb65eb07e6852db4250156c50a30d0e0a2c4a14c875944a744c782c0930d896d137eaa12c509c457d127589be6469e077fa792a84d03bfd556c23dd14b6894e2266c2b28597939edf6dc296d0ec807c403be2253821268709470b2371c0dcc0e3f0d9f041f1165e0b4605a781f1997ac1f4a14b487fe07ff01fc81fcc0fe743fa03fa81d36074e076d03b6c1e4e079403e401f241f5c0faf07e781fa09fdc89c728338c581128c07804435cff8852d23ff81ffe842927fc81e01128c042a042f13b3508580cfa433f233fd1a0c8608067d833f80d000d070345034bc0d4a0d6606b5835e81b1c06d506dd034dc0d50069506bb836d80d98503e457d8223c53c6a03442932c72852d23ff81ffecb7e056706290412c501b07f5ac31d90ba316244bd83d19095c087e274ba2d1c0fc4ca5742271409809d4852e69090a5a47ff030bc6166062644dda1ca5146c06e607b7a12e9800c29691ffc0fff4d9981444618ec85d04bd83d1910fc4ffe42271402409d4d007461782cbc31de189a14b4852e66ad0a5a43272c59d09d48a3a051d8c1580ca8866c0c930a5a47ffa21f88638b0599e3d047225bf0182095ca18a4104b080945c1e4fef27f414f9a6211a1c87ff0bbe87af4296d14fc313b54bd873495461066a6f98784a6f98eef8200a23dd14b48a5b43ff03ff8128c4eaf428893e0d1034081b043b021dc091c091e03a721d441d4c875503ab019f00b020a5b47ffa265c13d6060827d991a41314804292766a159945820cfa467fa2a380e948cfb03401295c1af40d7703a031889159c21fd443f029de31a53bfc9e021b3327d713ac43a04296d0c9c8fff44e39188910fc4f8627668bb2586a8068a468b21a3119f60cfe034101a780d4406aa06ad836f80d4c0d6a026b10f0453080654676903a19098c05290276267d10e00870146e381b901c9e07200733a1d7867d233ec0d153be214b687fe07ff13c741fcc0fe743fa03fa81db6079403e483ebc0fd0452d6781010a4085c042c021513b3519f4867e467fa27ac0c100cfb067f01a000d140d2f034e01a941acc0d6b06bd036e81a6e0d3e035401b480d2a0d4706bb836d89e504f3667a2a271c09ac0a5b47ff0a8419d3486e6026c10c719dc00dfa0381026b8110c29b31ef70a5a47ff03d79111e29e3618e021e8406884d507a3214988630ceca07b7b286e51043ff81ffecb7e05670629031de0566462721899151c0610031002b79992c3d7a14b48ffe07ffabb505c060f5e47a3221f88638c36b276aaf6b852da32790ffc4f08433e019e00cf40ff703b901e601f360fb707ed03fb8887632ee0f808a5b4263014a4134ca59d0a1307fe2782b19847ed41ff88cc20f9b555b0b3e9ce30d27677e8695836ca36d919f606800345033fc9d9abb2611ec8a5a5764b0c710852042c2766aa771111c0cff467d812150d0006a5051d0351c09ac09b7540d212b80c20439149ab8c4ea2a88485847b229690c9c8fff443f10c715308088e032a212150a4a0a3a62cf04620318058a852d2bbfd0a4a04f6451b31678200210b00854203e11ec8a5a4327233e90cfc8cff467d833f80d000d66069b81aa00d2a0d4706db0c59d146e051c051b012150ca884d502230235836b613a6111e059c9cbd2a869d5b05819bf307fe07ff13a981d4c0f9b07ed0aab47f3c3ff89d2c0fe607f501d381db6079403e483ebc0fd00feb65bf4e9787ff03d195abcb2da31dee802193cce91432d032d80eacaab60ae44b7e27460489892333a2a0802c670171f0401447baef003266881b048f01024121e0eaf4607b1a5a366a10a411de86ee50118ddf85834ba783ff137c81fec0f9b07db03f680f62aaad67379f3b852d2251a73641ff80b424bd60fc94295052d2217a694433e919f60d9a036a82fe8324537f879d423d91ffe887e218e2f7ed0df4100114b48b8e4288938a88ffc2a2221b1109b497aec31521aa110c084be4df8238301a291a2c8d174346233ec19fc068003410349c1a6c069e035101aa80db20dbe068d81a601a7406a6035b036ec0d2206ce06d7035a811d6ce2b026a8bb2d5b74042004f701315885805f00c93440d1fff0400452d22e390c9c8fff4217010b00854080f467d219f919fe8d0654f1a33ec19fc06800683821f840688d6606bd01b541a7c06a806a3836d80d98052618b3a1354366604e9618c21868186c46496141217490ca88ae702ef02ee8198c2b6e944086e606f38747e518c1e15181f14c614b49a6c028804a3d85e2c63e877a296e0ae44def42d0993389130100114b68b8e66b2a15000a820542054302a1c0f1c0f8707d501f600fb80fba040301014172c0b9a07d323d5d9baa0efa44a71202a15942969128c4dd0442f109b51e5429690c9c87fe0c93282585e2a05a604d783ef90a224d7f4217018209b320bfa26ce1324c90ba0f3e66db21a291a2e8cfb034001b641b5d367614b4864e47ffa115138e04da6467d81b64200c865442d8028e8149c056e58b3b01e46bdc19391a5e0d7a06cf81b543fca8d2e468381b703666a8221ffe887e242e8f3e86cd2366d0d9c8d9e467d833f80d000682069381b640d3006b006bd81b401a2e06b406d786ccc3fca0454618e021e81e7cc81f566781978bea535e51a2ec61f43400235c0d2223ae11ec8fff4a3681159087c087e0242a40191a5c8cfb06838357c1acc0d86036a81b703666480645af818b82c4429699aaa8fde03f2a1ec99ab289460c93216981ff48511252ba250852da3c1d129c47ec856508f7452db349909400a77029e02538094804a626a201e100f040eef077d83bfc0ef821b809211933455b134f91ecc87e665d3a186a54e134c46af6215e669ab295c0f580f5603d745dba33e119a847c622501ecf0a5a42889330d9a544cff6175010ba682c3c689a361e228526051188d54d18478d03cb81e6c0788478fb346c1ddec2b245a792f583ce5295c8d9ac86b6af70c9e6687a19641ecc87e6668821918428d19e297ac3fee953819e8452d334099918c2ea0217025188cf821464d3611fb4885a727a156c4cc350a322969974e07ac20eaa3d580f5c209604a3014440c104ced112590f583ed408eb422aa7db08cf4347e08008401447b210b00854080f467d219f919fe86814683233ec19fc068003410341c1a3e06d50344834f80d5c0db606ab81b3036661b3b65309331853c68448449b8235c11d48462027b01ea1140c27c15f5007a987ffa21f890ba3cea14b48f5a5f6da8579128c0511265d90f597364100111ec8b8e47ffa10b00854080f467d219f919fe8d06467d833f80d000d070345035981ad60d7a036a834dc0d5006d2034a8351c1aee0db6036602b383666428e664b071c0090a9b5202b7217782a643ffd10fc089a947b0fff45af818b850aa8588435f21a003624f77c90140a5a42d302d380b421a1c5f6daa4f87b343e6423f601e100f040781077b83bbc1cec0efb077f81df00a204c6f52370747c989a47ed03bc2825a63752f583bcc32791ffe856803101316d1c7e87204390a371c0dc806e6072781c581c4e0734149a21895159e05618dbf0401447ba3ffd0ad0105216b0b1c091c9e8dc7071301c54159e2eb710c7a79a8cfe233e919fe8d06467d81a001a0e06d506db01b303666bad61ffc0b2f02d212f583f143ff80e700e87074703a6d1d3e073a5eefc2f0852da2538169d0aca14b48946028892fb0984e8e9703d7213c097ca1cce42d092e9d4abc4898525c8e8798150a5a4278013c41e7486080bad237190dca8dcf46e381b980dd00e4f039a0391a332436da605c892c34d808eb468fa349919f60d07036c81b6036670a3a11ee8a5a424403d5909e00fff42b4011300c10086a0bad237191b9e8dc7037401ba80dfc0e4f072301100189c862642b902e3d18760bb745e710f5839aec4325cd90a5b427a018202eb48dc646e38393d481c1c711b8e8bd20c112f86546c7cfe2eb48dc64372a373d1b8e06e603740393c0e680e4643b11d241fff0a5a45c7219391ffecba742bf02a3c8fe0c295042f8215c536c885e0dd6833e90cfc8cff4340a33ec19fc0680034101ae01af406d5068f034f80d5006c606a3835dc1b6c06c2055d26ccc85c80aa6240aa2b380ba48a5e050d03178098a0c8e6131831e94554296d0ffc0ffe250ba10a40ae44b7e25c512a349734879443cc219f24ed52e580ffc0ff703b94b7a852da3ff8971c8edb43b803ba82cfc067c93ad0a5b47ff12de90ead21e214b485102151867f119fe8d0643400341c1b6c06cc0d99869b240ac1ff81ffc0afe057f8fe7852da1ff81ffc4b6325b721d391d4c8e76654c819f0129c0b4e28a507fe07ff12da096b80fe7654ccb6683ff12d807dbc1ff896b80f9b95b90ffe07f332a6654e4296d1ffc0faf643b0efb852db2d5d9532067c1ac94ac482002100514b68c9e47ff03ffd0ad007c903f401e0113d6060825958c4ec830a30c758b127c6831482096257282b3c90ba2e0f07a3221f8963e8886041d928d9082204105800a1568099006e6057ba2bd90e100e160394830f85c184364189d040145c7a39990e688dc7037301be01c3c06e5039090e459566269a08028b8f47ff0c31d62c49f1a0c520825812f604ae242e83d1995ca2e0f2586225dc0bd2041042ad0564847b2296914b68b8f43272327995b40c4e431321840185e0be70be622edd0cbc0ccf071fa371c0e120a7f4523813a91a9e86a8467d833f80d4a06d5034a036580db409bb4d99819510a640a3a240aa121516df0c120de48de746f52371c0dcc06e8072781c841cd65e1a1fb44a3a1e0d0401447ba2e3d1ffe85680727a1ca51b8e06e60713038fc5bde8ddf056782edd0810041a061d82fac11dc9477424f057a98b2818201dfe18a410128825893cc84d80f7e0747c08028b8f44d32269d955c86e603908c00512ee083705dba15642b241005171e8fff42b4038ec1c9c07290627218993de88bce071fa67e41b8e05c4470d015e03ae8159214b687fe24388fee852da1ff8952a89eb1fdd0a5b43ff027ac1d4c0f9b07db83f6894b63c1a08008a5a432723ffd0a22042c02151295d101e844e067d219f919fe8d06467d833f80d000d07036a836e81a7c06a803690351c1b6c06cc0d9986ced94c2475b426ab299c191e8c7a032a22d7c14760c26198f0b8e4327218b818bc06545b8685d285c722f6c098a85d2463f83178647c296d169c4a3a429f3226820022969128c042c02150203d19f4867e467fa33ec19fc06800345034bc1af40d9f069b81aa00da4069506a3835dc159c1fe514f1b0c70406884d5046ba02d852da2d38129c439b644d04004407a10c119f48cfb1a1f0a5b464f23ffd0ad00e16071b038ec0e5207340313231390c2c0cbb4339033980b88aaae14ff06fa21c8a2699097204b85c0f06e606fd037fc135f0d5e14b48fff64d1126cc8a5ac9f4457d90d508e0c088f144daa6e88fd2c25f03452345984fe470c443f033ec19fc0a5e02990287885ee29e30693834d80d440dbe034c034e80d4c06b606ddbe63852db21ac15fc49ef433e49ed83ff03fde4bdd276893d287560775488aa4db048983dcf2766937926de080088f6467d0349c1a6c06a206a781b44101e84854237203fa4168eefa4eb127401cfd26de11ee8a5b424601d650c10094e90530401447ba296d9378881b021d021d810ee043c0247024780812090f073b22538169c086b030404fdd599eb76a0c103165077d83bfc0ef9217a62ca1de21ffe84d8043f49ae852d214e014d61efe4f114815852da2bf884741d1d24d2a1d440ee0078244a710cba460a48980c11236208008a5a47ffa2fb892e68531029a014e03666c706036ca1b691b6c8db7436e233ec19fc068003410341c0d140d2f035401b180da40cff0352034b89300080f63c32111009aa887e08a508f647ffa21ec08a48446432507fe075301dc80f300f9b07db83f681fdd258a0ffc0ffe07ffb25681fee0ea603b901e601f360fb707ed03fb81fcec962457d91fa510fd22e614b687fe243583c19129c0b4e214da14fa1cdc296914b68c9e47ff03ffd910a84d8043f122649172486b2491924bd0a7c067c0677819e41fcc074e076d81e500f920faf03f401e018a5a8cbb4533829ac3dfcb1390693a1a551ede8cfb0340018c00d4a06d506cb8323d6256063e51fb0a5b47ff1246092540fe692490afe2492a1d440ee031650f050a5b44f5c91a852d2144084fe1a6c4daaa6b6509440afa205e452da48c490b87ff2bbb8200a2e3d1ffc09570256039ec0eb80f1a079301e511dde99ef211d42b2852d22e391ffc48c1646c01d381db607c907d781fa08a5a8aff0250814c014ce0a6b0f7f2c31d62c48d27434a21a550d2c8d2e44bd812b819f60cfe034001a081a0e069c0352834780d5006ae0363033fc1aac0d97035201b70625609bb547eac2cc17b4063e027531fd5113cfb66080288f7452db08e815fc094e2414a103010360876021e01238123c0409048786290404a086b09fba15990aca94ab4c18987687ff01e011cec0efb03ac83bfc0ef8423a6ced0a5a47ffa2bec86a8088f14dd0265c84be434d617b8a78c542e84a1029301a291a2c868c467d833f80d040d27069b01a881b7c0698069d01a980d6c0dbb06b510f350a64f93e14b68b8f464f23ff81ffe85d9032d032d80eac0eea07f5219f084744889457daaad98b28784852db21ac0f08894e85530a5b45c7a3ff81ffec7e9457d02bec244c486b243aa17680eac0eea07f521e110cf8c59614b68ffe243823f990cf87b9e14b6c854433e121541ddf21a214b489460288a250a433039da431c2969128c467e44a10efb03ac83bfc0ef80778504b01005618eb162425c812e05bb42de6421304108239484c87ff01d381db6079403e483ebc0fd02f241e8d0401447ba296d1ffc482d241aa10301036043a043b021dc0878048e048f01d390812090f073f2b33c129c0b4e04358b7689fbc3ff8905e0edb03e483ebc0fd0bb5e14b6894e90570ffe241507948913482985a71d1d8200a23dd169c13942159222d8116e091a043585ce4b66c19390ffc0fff432a3201918f4043e02d80323d8fec15c2171c864e4324a192918f4063e0317031780ca885d249de8db685a70efa8324a192918f4a7fe14b4864e432a2293818f405394647a18c051f423d91ffe86ca46cba72b519f60680021f14c2862f0c27852d214e014d61efe4f110c8fa1498a6e927c42d3877751fac7ffc2d38783c136010fd08ea14b4a9ba212f8265c8f568a6b029b029780a642e6c4345234591a2e8cfb067f01a0019f406a206a7835d80d8a06d1036c81b401b760dae026a91f308f471f06171c864e47ffa223c5bd284e945ef030d80ba486544308a858820022e390c9c87fe056711edd088804e944e722f7a3bf41001171c864e43ff03ffd101e9690054b02b7950aa0c2745dfb44ca3aa11e8c8f4a2e6c43452b1ee386429690a711c4e08008a5a45c721ff81ffec7794250814c03dfc8d27434a21a550d2c8cfb067f01a000d040d9f035401b180da40cff035201af009aa0ace23c30203d40691d7a08008b8e432721ff80888475b4274a2f6c08400422061ba19b80cd81656171c8fff573621a291a2c8cfb067f033e80d440d4f06bb01b440da004d5056711d910888475b45ed817490a95140e08008b8e43ff03ffd101e9690054b02b7950aa5a4614b48b8e43ff013a1139c8bd705270c378200223d914b48b8e47ffb0d888e0c4716444791cc05cd8868a468b21a3119f60cfe03410349c1a6c069e035101b641b760d6a026a8bb2d5b740bdb02e92a545098a854a05dd014b80840455288270a5a45c72193909420530053387bf91a4e86964697233ec0d040d070345036e80d4806dc150ba1354406884e95864830d80ba4865445dd2858a38311c3051369efe4693a34b919f60d07036a81b70d9dc1a291a2e8cfb034001b641b5c6cee14b485380d99b1b85764c100511ee8fff42b40a4d15b5486e60727a1ca10e580dc70372038980e2a0e6606f5837f80e6c0acf17600badc431e041042482bb082fa8861602da019a5138c892f44fd8c768f8e8acf8d6986d9830446d9830b0461943e42e39191e8506462fb4f8904b062902eb419494394a1b9862c4aed51863ac00509703cea3c76121614b48ffe235521280128c1efe4693a1a5919f6068206bd01af0159c46ae03a703b6c0f280faf03f401e01412c18a40820909d80c100fff576ba1599189c887e0547281ea356313b0777d1a08cf443b3e34f4100511eec69a634e267a11034081b048f11a098ce6467e2343c679852db0ef477dc29691ffd1a5e14b48ffe234801d381db6079407d7914b509e004f1561146732346a3b3cd48c100533d0881a234091a098c288fff61eb0b9b008ac887e8c6d467f14b70a5b633f0631873b429690a23185214b485118be90cfb3f2b0c0e6a4f0c9e432d032d9556c2b19260a159614b484f00278c62d84ab812b01cf6075c078d03c99ce5c2e3d176c074803e201f680fbd12e6189cc6600c4d0d070db1058133d10b8f464f2b5840c2c061507ab42d1838e238ed1b8e06e606e301c402eb4159a14b68a3f04b7827f90e08870546e381b901b8c06f931bd040047ffa21ec540220344407a23581276867e467f0d37838e238ed1b8e06e606e328c38e8401820158c949b5269075103ab462287ffa15b915bc8b5e030811e6875db18803af42bf865cc46282313a39eccf441d20cec518910eac0eea32df0afe0ce6a1d011cfc86085b5108f647ffa1a291a2c8d17467d833f80d00100646bd81a456384100511eec603440d81238123c0e7a03a803abd181e460802d34564852d213c009e2074056d58e7ea2fa21ce01d0e0e8e074b83ab9181e45f9039d22d3dd04c2969128c242102d301606167c23dd14b4c5d94597917a08bbe87c407c7824580fa48b4f22f0077c847ba29690b5207d6048b81fc5169e0eff44a32b9582d301dd81f7e07f002c0086e50cb517200eec07d203f883efc1e6e0ffa03fc9173d72cd173214b4c2d342788f4f82c00652c327627874eed0a5a62de116d514dc45c143b303c6e2804303c8b7a8ed603c8c500a2ccc56a852d23c5c0f880c0f22caa13c009e30b9a14b48a5b62d4a253859ea242122a203bec1ddc0c0f22b7a13c6294429698b3c459b4278013c48b4087a243d72303d6cdc303c897ae8261d9e399621590efba2cb916611d6ee826181f15be54e88580468d08f745c7a32791ffc0a2e0517814641d0e0745076301d901f0e07c947cb83e7c0910091622800489886ca079e55f30424d0e12870a470b2371c0dc806e606e3038fc479886fa03980185419348bb745f52ea387ff115a91d1e0ece1d048fae87ff115910ea00edf1d0487f282c0c5318200a23dd14b68ffe091311531086c043a043b81ce40e9cc4c96280115540b01136a14b6894e12108e76821f2a14852d23ffd087c08be051b89278200a23dd1ffc4541476da1028121c424f69430a5b44a7090843acc3ff88a748e9b475390d948a50424d859f0a5b47ff0dc108a56453343e43140551ad14c18a0114ba6ccd0b3e1ffc07f48a533a0907ff01fd18b043ff874123b6a86cabb5e14b684a002520af8db3341ff81fec0ff7075301dc80f300f9b07db83f680fec0fee03fe30eed8a040f066282a296914b687fe053b829ec3a3ec4b646f3a14380a1806e603dca3dfd0e422ac03a292ae9457d278985dd2e6a852da11ca1dec2969094009460535829b8896cc4f103c201df00f040efb073b03bfc1dde0759562144cc2276113a90eac0eea85650e7b03ae42b28200a23dd14b6c4d721592206c087408770247024780ea20eaf6264a160013d40c0f1d0028e95148c52ce080288f7445b022dc1234091b03b801dd9849e0c0f71dd091b555b0750076f81f66154c1d5486ca39fa11ee891a048d81dc00eecb64242c083039a9341eb95b501e8a0802881e075dab66c3af4e6587dfc3fed0b441f9a0ffc0ffe07fb03fdc1d4c077203cc03e681f360fb607db81fb01fb407f607f703f9d887a8b2f224e21ff8893c449643ff01685545429690ffd125e14b487fe223487ced892a894605a70f06852da1ff81ffec474457d015f8169c05a1078321f9188642250112581e950f6288eb44f30347d0d208cfb067f0349c0db206980d9990ded88bc86e605238379c0e681d1f21b8c3aa83ff02d380b420f0643f22892c7d201f6a0475a532a1da46eb6204429690ffc09df0278013c414dc0a6f052f81ec50f4a9f3b452da1ff886f68b4e02d081b981e0c87e446f381cd044961d1f21b8823ad1a3e86904693233ec19fc0d07069381aa81ab606d9034c01b608754852907bfa31fc191e8504431804f6a219b0dc51ccc873446e381b981c3c06e5039082bf8a7cd0f72217c3ffd09b1100e375b1026555a8afa644d059c88190400447b22969171c864e43ff03ffd17b60bfa4262a2eec177c05de05dd01008084008eb4473a16788826843e0232a121586b8439309f90fff4d07a15c536a50d7214b687fe877d087e879b0fff443d90ff549ec2cf953ec3ffd876e0abf614421526130421f80b3900ba19f4867e467d833f8f9142e390b3808da0475a347d0d208692469326c2819f60cfe03410341c0db20d3a035081b6036661d1a44cf22f183254167087c8a93d1e5c0d2782ce0a4f408a4868a468ba33ec0d000cfa87a10a5a43ff0277c09e004f121e787a583452345d19f60680067d0349c0d230eba0ffc43bc0f6308f6452d21939111e35b161b5828e814760485432a30c3d0b70d6ca0c9c84d6177baf9787832253a1594aa761bdc29690ffc4292427887a585c723ffd85082afa1ffe8455422b210f8a71c1ff885643c1a0b38a8f61ffe8491021f438e847ba296d86f686e606f38385814fec379029110e380920849820214371439a21b9a1bdd0dc50e6886e686db0a5a43ff02d383e7685111e0d093b428e105f837d01c8429e0269e11ee8a5b4327232790ffc437b43730379c1c2c0734024830dc414ac0a7f4523028fc197687b943352ec78390853c139fc23dd14b687fe07ffa10f810fc1010544b87a5852da32790cf0067a197707210a78107c847b229690a5c053102930bf04242c1362169432ed199e29fe1a9e86a8467d833f80d140694864508f6452d214c00a4c136008ab0a5b44b7828fc4dfc35fd0d808cfb067f01a280d281efe513708f6452d2223c868c8a67051d04d8218e423d914b4888f217c90bdc3666432c0242a7bf88638868a468b21a3119f60cfe03410353c0d300d3a035301ad81af60dbb06b50e7f514bcbf0614b48d27434a233ec19fc068a035281aa08638853073fb1efe48bb0a5a4278013c41eaeada81e7d0a5a47ffa13c410fc115284c6b6c609d32c221bcf06ac46ad233ec19fc0d27068b4305852d219390942088e10bdb0bdc0d148654467d816e0fa047bf9764c2e3918f405990647a337d18bc06e042e921a0817b606a96e1b06ca54f08d97836ca1b7119f60d070345034b94eec1288e7f4296d262686e62175a27a88d24a5d1a5841b3153748d07068319fc87ab2b6a03cf4154014b48b8e47ffa6ccc166c428f455d228680a900a8f02e9216080c7c059242ca22db846f43d3d84b03ffe19768c3a176f34b0437301c840e600b8f464da3269856e42c002e2a171963948e6646e38393d152432790e38871e46e3837381ccc072a065da1990627432790ce2067002e2a402031342e3d0ffc42a945db0a6487dbc23dd193c86f20733103185c7a1ff8853685da07fba1600865c1b551b5e8cfb0341033e80d9406a10cfe318f83ff109e00f300f9b07ed03fb9b3b41b315378a6ea84db0a060ffc0fff612c07a5859b019250c948b8e4327231e80c7cb31e171c8fff455f2a9a1157e855424392eca0c9306b85514a89683452345d19f60680067d01b280d40c63e0b001d1d84ad0e4f4394a371c0dcc0dc6071f81c40208210522a0708f647ffa1ae10d728cfb03400349c1a2e1efe0a3692da87ffa21f81134477e84ae10021af48d7b467d833f81a4e0d160f7f2e6c843f3d5d955d080f852da27ac3dce424c4849a1c258484385a0ffc05800ee507fe84771ee721248652e11f4296d399c8eff438e238ed13d6094e06e381b9820f88e3f367d0a5b44f586cf940ac16003a942cbc15fd08da0ffc05800ee30400447b2296914b68b8e432721ff87b7a3e8620f7210d810de0438021c82418120e0738039e03a1c1d1c0e97074f81d490ea841fe02d082d380e92873a44a30144408a4868a468b2345d19f60cfe03400353c0d9406d9035301b381b5c1b330d9daa61017dc1a6c178102fe90ca88bdb04f58bb546e1a39fe1ffe857e0453a1a291a2c8d17467d833f80d0006ca0353035ec0d721bad1e140ea9055f429697d943f361a82104dd0a6c0a5e0299028780a2241d4149f1074c83aa87fe05a701e100ef80782077d83c191cec0eff07778489977d42d383bcc78e47ffc2e39527c3edb60dc2111008a4b46c0345234591a2ea9ba14f1833ec19fc068006938353c1aec06d906df01a600d4c0d7b06d70d20d0984321c6897040045c7219391ffec19742230114968d8068a468b2345d53742aba067d833f80d00080f46938353c1aec06d906df01a600d4c0d7b06d702a58159c3483542a8d12d0ca88bdb6e1b0400447b22e3982fe04854693a1a551a5c8cfb03400341c0d4a0d66067f8365c0db8080f585dc16d87132389d1b8e06e6072781c84da141001171c8fff42d8104f882b68680034c81ad01aee06be14c002b38101ebe9f06832341c0d9805d245eb105a50c10cbca14b68b4e19792c6ec0f08077c03c103bec1cec0eff03bd227ac62c484ba63f50400452da2e391ffe8cff03430365c101e8411054b0a601118c0698420aa33f809680d6702e922f58169c32f258dd81e100f040efb073b03bfc0c1009eb63f50400436ca36d919f606800697833fda1f4100111ec8a5a5fa98fe21805c293e1f6db047d0a681b335a3621b651b6c86dc467d81a001a0e0d2f067f834b8819a84460222343fa05e1042582368446819b04525a3621a291a2e8cfb034001b280db20dae1faf9b3b852d23ffd14760b5f029caf9491ace8cfe1b770400447b22969171c864e47ffa12151a4e8694434aa1a591a5c8cfb067f01a000d040d07034501a941acc0d7a036a81a241a3c06a8035701ac80d8c06c9067f835581b2e06bc036e0114936768ace2060814e5146c0a3b027b0195118f40c8f462f0174917b60bda05eb89d48819a844404e7a203d11bc04da054b01651160e15c20ffc0b4e03c201df00f040efb0783239d81dfe0eef03bca489977e4100160b20448420f020fe029c100111ec8a5a432723ffd08f80a3a02d80d1b1811e8cfb069781a700d4a0d66036a836e853001b12029caf9488120841e0222020fc81380654436d233f80d6406c60364c0538327231e819bc064942caac4ac0d8c8cfe06a30365809ac1a6c3deb400e08010400452d233e80d10068e035101ac41aec06c5036401b280db20ace203c2107811bc880f42242149053008539434c233f86b3c100114b4864e47ffb012d0d000d3b0362036b836769a6c20308203d08908a9604630a6010b1486984317033f80ca88d6736970400452d210080888083f026b1014c0a728d67467f01a600d4c1b1218959ef58327301380b2a8c7f066d8528832723ff819bc16e608008a5a45c7219390d3206b4035f01b78530005395f4f8f948101e85d2432a220fc0c7c0cde0b2b0400447b21a281a3e0452423b223ad08c208bf020f0126480a4a9187f5640214d99a1b651b6c86dc467d81a001a0e0d1f067f834b951ec23d97fcc4006467d81a281a3e06a506b30114908ec88eb446d1004c7fa4121608008a5a451d011780a72880f433f233fd19fc06800344836d860b21122080088f6452d2193919f40688069381a880d8206c5036c812150b040a3a1a362a8f50d208691467f01a000d4c06b4029cac16409ac044854c201078107e3e98432a233682ca423d911ae08eb468fa1a451a4c8cfb03400341c1adc06c103628345c0db0058202292221c09380b265f4e0aaf8200229690c9c8d27434aa1a591a5c8cfb034001a081a0e068403450347c0d4a0d6606bd036381b4c06d5067f81af00db80452423b223ad159c1f3f446d0c164101e8539441381180147606545e66031e80c68323e11ec8b8e43272fa40435e224b0229223ad1a3e86904693233ec19fc0d07069381a880d8a06d9035301b6009ac1b330d9daa6105e04065442e9231e817b40c8f42ca21655160e049c0d790485822b2a6e80d148d16468ba1a3119f60cfe034001a0819f40d27035101b140db20698069d01a980d6c0d7b06dd81a441b5c0d6a0d998a8f411ec8a5a45c72fb6d36769a6c1efd812157ebe053954a8a12681274063e05ed0595852d22e390c9c852e051d8195118f40b6f0647ad42d18bc0bd70ba50a5a47ffa15f808aca9bf14dd01a291a2c8d175d35233ec19fc0680029a028e8146c0a3b0351035d80db206a606bd8369c1b5c1baa026b02b3854083c284bc70a5a4250825180a7005300533829ac171cbefc444f0f6f83dfc8d27434a21a550d2c8d2e467d833f80d000682068381a940daa06a80357035581b2e06a4036e0fb6d36768bee1895817490c7c0bd705ed8323d09d40630026b013d8136ea752025702d380ffc078403be01e081df60f06477f83bbc1dec87794913218d85c72f6f853741efe4693a1a510d2a8696467d833f80d000682034501a700d4a0d7a036a834780d5c06c6067f835580d4806bc0453ad20d0b90063e0324a323d34d80bda1f6c81684169c1dfa08008630027b09d487da4840202223142820023ffd101eaaaa446f02a5829348b070b2908f6432721ff80b5205aa05ab02d5c0e980ed703c903e3c1f5607ea03f621fb811f608ff0200a296914b685a105a701f811dfc894602888fa4008a4be951f4c0401919f60d1f0475a6c3011b607b647bd227ac0c103162504b082d9863c3ffd0c24054a0ae10b8e431f0164917b41926080088da041fac7487ffa2a5808c204764ab68589820021a291a2e8cfb0340033e80d2204764475a11852ae429691ffe8afb1f1fa29ac0a6c0a5e029901440143c0511022b21a291a2ca63b067d833f819f40d27069b01a881afe06ca036c836f80d300d3a035301ad81af60dbb1efa8f6f87cc68b4e1dfd0400447b219391ffebe4f0242af95c0ca88c261758abaa860ae26ee18f405b6066fa30d80c30a46e1ffe8c2603170cc7820022e390c9c888e05b7085f508dc080f585d817490aaa0aef430c018680ca884d653093de6022b21a291a2c8d174346298ec19f60cfe034001a0819f40d27069b01a881afe06ca036c836f80d300d3a035301ad81af60dbb0348836b81ad43df51edf023d90c9c8fff42d082d387c2e85aa02d603bf9789815ba11ec8a5a45c72193936662a3d03bf26ced34d83dfb0242a223816dc3e01029ca85f514760654463d0bc11191e861826210a5a429701498149e295142aaa81d852d228e85f8229800d890c4ad8a14100111ec8b8e4327221bc0870043904830241c53083c28032a217490c3005b615dd0a5a425081288128c053802980f779169c1cea11ec8b8e43272f6f80b420b4e03bf23bf8537404854693a1a510d2c8d2e467d833f80d040d07034501a940daa0dbf035201b70114e9b3b444787c71534084d6031f02f5dccac2d3951ac100111ec8a5a43ff03ffd115c08af022c0116809000481024101ce41d6c07714202011f87b428afb1ed10f66c08ac8d17434001a44169c08eb0eb13d9f14b50a5a5ecea144462ca1d6214b4bd9944a302d383ac42e391ffebd8142bf011590d148d16468ba33ec19fc068006bb01b280db20d7b035c836b8159c3b5f4dd686ccc0a9006494d6a0abe852d22e390c9c85a105a701da10eb08476468fa1a410d228d26467d833f80d000d070344035b80d8a06ca036c81a981a2e06b4036c06ccc08a49b3b42242c16462ce8a3b032a231e80b288bda155f08f6452d219390ffc0fff55430ebbd144e051a02990299c0a68052e051d028d814763c815e5422be815f63d3c1e9ea22b80e720eb6076301d981dac0ede03b8a3b9c43169e4a7966f4ea1d5c85a677d13d3245978687142bc9f3b50c30d6d544a0cb9a0ffc3cee1e9501e601f360fb707f70f3b03fe4296d171e8c9e5e8322ebc0bb00c1b030703078196e065c03a881dc00ff4b2e64f73a303814f60c464727a1ca50e548dc70373037381b8c06f2038a8377c0e3c05c642e2a684816d605bc0eb30782847ba32796a583cf5448f828bc0a32074503b203c6809100916065781f49181c35291aaa8a5b9e78a39ec0eb80f2669f53cef5e7407f19e74356583ff0d3d07fbc1ff879d00ea603b933b58200a3ffd0ad00c0e1e6723a680ed81cce47b72f3150e388e3a471da371c0dc806e606e3038fc1c36071003980540d1936882f031c031bc54f4296d6b6cf2da1ffc0fff4309012d00ae09239082b046a090b0b8f4e6723db90e388e3b46e381b981c7e0710039802b191936855934db0cfb034504528200a23dd6b729e4a0ffc05a9074b01d301dae079207c783eac0fd407ec43f7360d8200211590d148d16468ba33ec19fc0680067d034381a4e0d3603510353c1aec0d7f036501b641b7c0685035301ad81af60d8f034881ae4775a3c055e3ea2cbc3438a15e5d74011d911d688da02308efd91d2c203e1ffc0e9b076d03f3d8b04100111ec8b8e432721ff81ffebc191e22a16a40b540b5602d603a580e980ed703c903e3c1f5607ea03f621fb80fe0b80f42b721604181c061003090d9980ba491a405eb03bf97898bc570473a1618104e15320aaa040047ffa2ba915d68c2f020f03119101ea2ca054b07e08200211d911d688270407a10780842ddc2080088f645c7219390ffc06545e13210d810de0438021c81ce00e780e87074703a5c1d3e075243aa03ab90b020c0e1b330f0a00ba4861802bb213a4153ed9a2171ca97d1fff0400447b22e39090a85b80447024ed5e088618061b0174909ac29776f050400447b21ff8115c08af022c01ce41d6c0ec603b303b581dbc0771477383bad11ce0581060701d616ccc46921ffc3bb41dfea1ce41d8c0ed6076d2eeb8775c3ff877e68b2f0d0e223ad77ec0e9b62c1215e50d32169875742e390ffc0fff5df40c581159c3bdb057f02b790c243bd50ba507fe07ff010d80e70073c074383a381d2e0e9b474f81d490ea80afe4f2508f643ff0c581090a8afe1de6aef101ff60fbf03f881f480f3807fc43fd352785c723ff81ffe85d25460a18480a94088702d9122585eb0ef00777e8e9a3267074532670401447ba1ff8555a881a040d81d441d4c875604878303dc89c3ff80b52074c07c783f3d0fe085a6555b07fe07ff015c8772a85a903a603b5c0f240f8f07d583f3d0fd407ec43f701fc10f6cb80f5d74816000c20194b0c9d8e81c6ccce81a080088f6432721ff81ffc0fff432a219a876e488ae04578116009000739075b03b180ecc0ed6076d23b780ee28ee70775a239c0b0007585da182d3c0ed0994b0c9d82a3c740e148c45af1ad18200223d9171c8fff5da10ed74090a8ace1dafa15240a901f950407a17490aa80abe45eb82f6c0bd8ec22171cbb471fff0400447b22e390ffc0ffe07ffa10d808720738039e03a1c1d1c0e97074da3a7c0ea4875407572160076860749454782b7915768abf43091f1e82d13b2985c721ff81ffc0fff45978ec7d0a920548054782adc0ba4bb27421b01ce00e780e87074703a5c1d368e9f03a921d501d5c874942c00652c3530ebc6080088f64242a7e54101e9c3045c722f79783c100111ec8b8e47ff03ffd760c04854a4622b380b648585056f21848136c05d2420a8ab403f2a080f42aa0157917ae0bdb066fa24d84234100111ec87fe07ff03ffd086c0439039c01cf01d0e0e8e074b83a6d1d3e075243aa03ab90adc85800ca582d7832763a0735a30fff5b41a15f8742e8b2f02b93ae79d1487f09d2b8eeb852d23ff875760feb477581fc01d5c07d114dd0eb5939aa39915d350128409440a6b0d6c9cbc9d698115975a2e9aa3dfcba9b74e90b8e47ffa11590d148d16468ba33ec19fc0680067d035d80d4c0d7b035c81b386256348345ed02aed151e2a7011e387858200223d91ffc0fff5d148e95c74b03aa3443783a6d542e85a2068b2345d0e928cfe034002a3c0d4c06b9055fa2aed62560aa654610a5a47ff0ea3c0f90316044a307bf90f008d27434aa1a5954e08cfb034001a080d700d7a06cd033fc0d7885e2171c8fff42d102d3c546a29ba1d3a011590d148d16468bae9a919f60cfe0340033e81aec06a606bd81ae40d9c3483589582f6815768a8f11e39eeb852d2296d0ffc04a004a301e081dde0f0644f5816010a3410011ffe868a468b2345d19f60cfe0340033e81aec06a606bd81ae469068abf455f215240aa8203e7498e8ee080088f6452d23ff8115e0458076d22d3c0eb089460b5804748200223d91ffc0fff443783a6d542e85a203452345d0e928cfb034002a3c0d9406b90e6a8abf852d23ff8745e8b4f03e40c581537404a1053587354395e943a73270a5a5d0daa8d414d629ba0e6ab991847b229690c9c8ffe07ffa16a80b580fcf42d102d3c0fc08efe45478251899a4a8d4537423644b571caf83ff03ff873f088ae039c83ad81d8c0766076b03b691dbc0771477383bad0b00193b74011c2e171f0c9e4d68a6c0d188c8665063797cc852da303c13d68d1e171cb12b156d8174917b613aa171e8c9e43ff03ff873bc8c56062b819640ba8065607fba3fa91ff68a5b47ffa15a00b000c0f04f5819311cbe8730437201b980e4c072923f10a5b43ff03ff873b08fee5b218fe68200a2e3d0ffc0ffe1ce4a255c09580e7b03ae03c681e4c079443cc21e71181ec6f2080088f6452da2e39171e87fe07ff03ffd734a84360437810e00e700e87074703a5c1d36875247572a85d0d148d16467d833f80d9406a604dd218400c2405d245eb0160046b80bb74603027ad21ec1005171e87fe07ff0e5c50a8a054603a403b3c0f8807d607d7a3edd175439941f7f242148af29847265058072f7393d55591cca852d2115946c8a3a60345234591a2e8a1b067d833f80d0030a6467d034381a4e0d4f06bb01b640d4c0d7b03500e445a41c296d193c8fff42b40a1d413d63666121ea91242870910614b687fe07ff0e59d0fd08fda43f8a1600399c89eb468d396572c107fe72c707fe1cb081f4850ea1ff2181eaba611ee8a5a43ff03ff87218848e03a201d300e9c8ea6448783abd537439314251014e00a601efe4693a1a510d2c8d2e467d833f80d040d07034501a941af40dbf035201af00db808a75c9e39168b5f9ca285c721939111e1f1c426b0a7f15340a98405eb817b07114195214b4864e422b21a291a2c8d174346233ec19fc06800341033e81a4e06a206a7835d81afe06d9034c034e80d4c0d7b06dd81a800d720d6a1c758d20d0b000bd6052da27adc77c100111ec8a5a4e6a8e14d1b24100511ee87fe07ff0e36d116c08b7048d03b1c1dae0edb43b9224380eeca9ba02b90160071dc045643452345919f60cfe06bb01a981af6348345eb059f8468c8d6a14b484a004a3358c9c6e813585236a98404dba26e90aa20654430c0a61871128536052f0e241bf742969111ee2e214b487fe07ff0e12c1fd687f003e881f480ff8a9ba1c30aa888716a888f150baa78c0d148d16468ba1a3119f60cfe034001a081a4e0d4f036c81a601a7406a606bd836ec0d720d6a0f7f0df8914bc23646de70a5a452da19391ece84f41c420115951b4a8960345234590d188551067d833f80d040cfa069381a881afe06d906df01a601a7406a606b501358530809b744dd219510c3029861c44a14d814bc388f4266369582002dfa51ffe85491568016d866fc10016eecb75b422282098407c2969171c864e4250025180a7005300f7f2a7f10f0a8d27434a21a591a5c8cfb067f01a081a0e068a0352836fc0d4806dc153d2229d625604d60373022180ba4a98415eba2f5c0bd829e40ca905800c9d8652c70b884a038db0a5b422b21a291a2c8cfb067f035d81af60ace38f1097e052f0266d12be080f42aa011106f66c21e080088f6452d22e3955d2b6d31a82011590d148d16468ba1a3119f60cfe034001a0819f40d0e03440349c1a6c06a206a7835d81afe06ca036881b640d0a0698069d01a981af60dbb034881a801abc06b90367035a870089cd5190f8592d0ba48a5e050d8287c7014897e04cda257c101e8554022202739386004d91c078decc242c23d90c9c8fff42d5016b056fc296d1ffc30a647c783f3d66f43d6e080088f6452d22e390c9cb79f429b029786fb2b7e21471013580ba4a98404dba26e90aa237ee42d5016b06ee0933839d104004327219510c3037e60407a11146250c44a1ffe85491568016d9a85c1001171c888f1b448203d617605d2430d0dc282754100111ec8b8e5b8202b3862c0b48345eb017206f58b7c60242a11186e1404ea42f702f5c506030ad101f0400447b219391ffeb7b30407a152415bca85502b72195109240619020aa136412ce09cf51e381304289419391ffe84440261013a96e1a1a1561711226026b026dd137486101bd22dce55300dcde11ec8485424c0afe8478eda76080088f6452d22e390c9cb73309130a38809ac05d254c2026dd13748bd60257018406ed837761b8202b3862c086545bbf014e519ae377a0242a24ed6f02046e101f0fff42a48ab152fd423d914b48a4f0242adce512ce29800d45243d852d219390aa23770032a21861a37c23d90c9c8b5602d60aeb8200223d9171c864e47ffadd450aa2044504470203d0a92082602af22f5c6eb685aa02d6056e847b229690c9c8fff432a21215124e856a05752335da36c100111ec8a5b5b820c581159c373e0242a7e5509321338441302d7811ce243d43be225380b0023460b8d0400447b211f008908402025b26c48487a8f5643e328b29481c100111ec8b8e432723ffd6dfc370405670d20d6e34844602220c164090a880f42a48526915bca855024901951082a8619026c8bab04e7c23d914b4864e47ffadc286e1a06544613048950b620cbf0242a149829cc29690c320a4e09d5040045c7213080be20bdb1418080f852da3ff81f1e0fcf42c0027ad3f5423d90c9c8fff44478dbcd0b540b5602d6015b915d6855c54f70400447b22969171c864e47ffadb98101eb689429881498149c3691090b08f6452d22e390c9c8fff42a48c2ec0ba48551030d0a0c117b604ea4a42814c4149c0485432a26d49504c296914b68ffe025001284094409461b62a28980f90aa3544f58160140ac1868262c3ff86d7a8f8f07e7a3bf914b689eb02c0280387ff03ffd3dfc943a0693a1a550d2c8cfb034001a080d1406a5035c035e81b1c0d9a067f81a900d7808a75b512223c33fe1514456701524558e15ba09ac09ba4308048986d32a43d43be241f13a0c424e1ffc078047af2bc3083e48e9846c89cd50a40b0a6832a26d48184c2eb14663a15c5137685e25f670b8e47ffa1548619205d2589592ee83ff03ff86cea0ff7075301dc80f300f9b07db83f681fdc0fe74f9d82bf991343ff86cca3658421b01ce00e780e87074703a5c1d368e9f03aa0d96875744898518e39fe69ea296e1ffc08ae039c83ad81d8c0766076b03b691dbc0ee70775a16040b4c9e4a14b48ffe1b2003f981fd4074e076d81e500f9007c907d783f3c0fd00feb58b0230380940094603c02687015fec0d20b02c9320802b5fe11ef0a5a5ad9a1b291b2e86cc467d81a001a0e068a069781a940d2a0d061b0da1280128c1a1c1b138d8a86c508f9e03f71efe83c601e48f7f42bf9b12c3e580fd47bfa6b46359c1b0f07bf9144c07440763a78983a603b5c1f1e9e266a080456422922be8110c360c1b05a16a40e980ed703c903e3c1f5607ea1adaa79290c334f4852dac9306b6a352c1a7f8d7dc6ba635941a93a100511ee8c0e1afe358f845b022dc23c4296d14f6094e1ac401d651b8c296d6bda8a77029e029ec094804a6167a890845a8ad49e11ee8a5b464f2d74c6b7e8a2f028c81f49181c35e107ab213d10ddc100111ec8fff422301110090a880f4f4801178124e8ad704dda12b812ce6a2a08008401447ba327916b605ae074d01db0399c871c46e3837180e2a057c457b218800ab407ae42082111088bc100511eeb52746070d6dc6a76840a048734a1852da27adac442cbc6af6d5ea15fcd6c2186cbc126058bfee14b4b583425002518343834f40e8e8d6106b48077607578c5943c2c3039ad041d201d9e31651df7359d476781f10d48cd65511ee8c9e465d03a680ed8091708c98eff9ac8a1d140ec831650ef90401447bad629116c08b703acad49823c448984f128401447ba1024121ec6966498296e6a083512022b2d5b1165e21861abd878d9abd416983ce4296d0b4c07f007df81dd80fe207d207578d5c013d6851a14b68a7b0e8fac7395754d3d069fe0a5b59260d4b06ac807f103e93527847ba296d193cb551448f828b8145e051903a281d90091009160657830386a5209eb0c778636c468cc7a26a100401447bad5290814090e060734a1852dad50114ee053c053d82538094804a6120a039d9124c100511ee8a5b46070d26814b68b8f44f58d2c10dcc06e5037d01c400e4207300bad03269134e856642f4b51b876781f1048963efe14b68a7b57cd0776687306ee46efa1bc51b8e06e60374039981c76073202e32c7282e2c1005171e8bb742f9017d00c4c8ac642b2a20bd19441a291a2e868c467d81a000d0406d96a0f064e436c836f943d4d2a452dc1b381b5c0d6a6a0508f6424228519a3f8d3d069908e7b03ae03c681e4c0f2e03ce23039a7bc2f6c2e94296d25868a7b46e30401447ba2e3d193c8fff42b40176418ac0c57032c81968196c07560775017500cac0ffb4607032591cbc8e5f439821cc51b8e06e40373037380de40e1b0393038ec0e5207110e8f830b80b8c85c54623216f00af0049045632159516ce4c1614b6b24c0200a296d171eb4b542a2015140e900ecf03e201f581f7e8c0e056321c410dcc09eb1124b4b09a57216a40e980ed707c7b226847ba38ed3fdc265c14b6aac41a1d0d2a113d6a2c6080288f75a50224680814090e03bb259f98d2c100511ee8a5b5a40ad25d091c04090487827ad8d2c23dd14b68c9e53c9228b8145e0519024402458195e18ef04f588cdc189c862655f308d18456685780b8b053166ad0b8e580f0fff83e903abd9134296d165e05a610c30687142bc87f007df81dd80fe207d203ce03abc0ff4203844f5a10f8577abad019bc14e608a4868a468b2345d0d188cfb067f01a000d040cfa069381a881a9e0d76036081b140d9406d9034c034e80d4c06b606bd836ec0d2206a006d7035a8159c341645f70d099a1eca4106474100111ec864e431f032390c5c0654430c8337d09d48b6f0261012155300203e0ffc343a43040ff7830434388757a79283ff03a980ee4079807cd83edc1fb40fee1913229690ffc0b2f1979216843e768a5e029886cec3f24296d193c87fe033e019e00cf40ff703cc03e6c1f6e0fda07f7032ed0e6886e6039094f08200223d914b48a5b45c7219390ffc0fff59962291c14bc053119ab01358530809ba44dba19510c200612056b812b80cd40a4f02928337819b605d24242a2f58092230690493a203d1176083a19f70cf611fdc867c65cd08f7452da32790ffc065a065b01d581dd40ff747b3219f009e8290359ae8393d0e548dc706e701bc80e3c04904e8f919f852da32790ffc33bd429f029f8550c867c033d0cd1935b60ea603b901e601f360fb707ed03dfd19768b2f025b2c1810e6888be043501b9821203c1a666a07fe19ae8ced01d4c077203cc03e6c1fb4c89a08028b8f59c42191835b61226025b23139362408be0727a1ca10e52858206e381b900dcc0b1e0557037180e0c0e3f072d01ba41bac06fa06430165908d2338919c9212b012b60a170f150b8f45dbace3943fa1d0208028fff42b40113066c0104265621d66080288f7452dace01081c091a048d81029949c296d66f28e7b078d03c980f1084f450d50a5b59baa1d0109e887f614b6b370427a03d580f5c9e4a08028b8f47ffa15a008980c4e4727a1ca11b8e06e406e3038fc0dd20dd6020822edd0884054e0bad041c859782d380b4c05a119a301e1540703f3a080088f6452d219391ffe85260527012150ca885b106130331d5d6289bb42b822099751423d914b4864e47ffaa610137489b7432a2184815ae0a4f066d86b6c090a8c8f4493ac1a57d9c3b3c0f881a91459782d380b420efb47d3a8698475c296d0ffc331e476781f100fb40fb743ef019f035228b4e02d303bed62ce3efe14b68b8e4327232790ffc0fff593b81358530809ba44dba19510c2006120257019a80ba48bd6197da14f814fc2a86433e019e862ce0ff7075301dc80f300f9b07ed03fb865e40cbb4da98f0683ff0cbc41fee0ea603b901e601f360fda07f7322a83ff3229852dacb9865c28e7b03ae03c681e4c0f3603c42c6ec09e890f614b68b8f45d701ec109e87b9e14b68b8f464f2cb0918ac0c57032d032d80eac0eea02ea03d99211204f41481a393d0e528dc7037301bc80e601d1f196422d386586861a192c13b20b1823fed289431670f090401447ba296d651632b04247024780812090f03a0213d05206872943730c6940df43263443589a79951ac59c244c0c4e4727a1ca51b8e06e606e301be8134e975a44358759847ba296d193cb29a45ad01eb909e80620167a900c8200a23dd14b6b290448d01028121c075e43bb213d18d2c9e4914b68f56427a063bd481c296d165e31df05a70169864c6327d03c2a85791ece87f103e9080e109e8843e14b6b167077f81de50ef804f462c50401447ba296d0ffc325342060206810ec043c0247024780ea20ea643ab01024121e067c1930a2d380b4c0e7658b38eaf852da27ac404a1f1a116b8c6941d5eb167073b2253810d6320949fba30f89f3c296d171e87fe1925a2eb81fdc867c04f59ee7852dac9190a7c09eb03ff322f852d2296d193c87fe1918a33a8550c867c033c019e80a72b16707fb81dc80f300f9b07ed032ed143c0f06589c87b983ff0c86c1fee077203cc03e6c1fb432264f9da2d3862ce3c1a329e194b0a7ca1b95207c86e606f39d1f87ffa1848096026ee17ae13aa6424876c079303f7c62ca0eff58b381fc50b4c8aca08008b8e58e20203d082230bb02e922f58638cc806189c86264308030bc137684ea4257025ec90c42e3d193cb1fa462b0315c196c0eea633508f7464f2c791145c0a2f028c81d900910091606578c5940ef8b16703e92af980b4c23460c7781715189c862642bc22b38200a23dd14b6b1dc445bb1af82d30a4f962ce1dda08028a5a58b289e49165e05a618e726ccc62ce0539450d08258618eb0611ded1a1c50af28258418286be193c8c9a464da19c5471c100563822e3e08028b8f58dba255c0958075c078d0c6ec33dea19e169c05a60777ac59c3ce4100511ee8a5b58d0222dc12340eea020502438634c077658b381d65527c094e043585ce423cc1698171ea34611a3a8d69174c8ca2171e8c9e58c6a315818ae0cb602ea0c5940f08b16707fda8618192c8e5e4ae8a371c0de4747e14b485104f85064e47ffac5ed098404ea4617818640c4c86544727a1ca5184c0dc70373026ed1b8c06fa025718de85c723ffd0ba485dc0309026e9137684d40257023dd193cb16518b1228b8195e077c58b381f490b4c18db31bb0a5a4288add6852da2538169c432e404a209631bd0a5a452da1ff81ffc0fff47f303f9d1fd4074e076d81e500f920faf03f40c19d14bc05321843221f80c1009eb1897228680a220a1e07bda1e011edeb139189db141826b1ef58200a2bfc10d620961863a809505bc296d5df2327a1ccc873446e381b980df006e515348269d134c84ba04bb2e0787ff0aa1862383fae171c8fff43092ad185c72193951c4291b426b02f5c530809ba44dba1951096c84fa62330ffe18880bb547af423d91ffe85764577a15a80b700927090b0fff42a8a9fe82002100514b48ffe187022be86066897b101286290412c175a04d3a12b861d6844402230c3d8101e84110208215680990056547bda1430d0e43ff819f48cfb0352826ed0c200c4e4c77a6871168e214d0fc5045243452345919f60cfe06a781b280db206a602752c2cc4ddca6e808ac868a468b233ec19fc0cfa06938353c0db2069803530c31415fe30c750128825812f6175a02752269d616604ae137704c2030d04ea857f88095818423d91ffc04440223040bd090a8aff14c001f89168ebcba1ffe8612025a09bb832723ffd0c32061a180e0654832723ffd184c0612032a2186547ec10010c9c87fe0e18215500842055236b90400447b23ffd0afc0456544b0a46d0d148d16467d833f819f40d0e069381a881a360698035301358137489b742660257c101e855402af22a3c15b40464049387e543860121614b68ffe07a3227a860d40ffe07af2b6a114b48ffe060786cf91fd68e3f4723228680a220a1e06e381ba01ef6878047b7a1be01b9e04c604b78a9a42684271d79241001605e3ffe1ffeaf1944e38bca109b0087e606d04c808210401473321cd11b8e06e6037c01b9555ec29695f32193a104c12da11ec8a5a452da2e390c9c8c9e47ff03ffd090a8526029ca13a9139c8a3b026d030bc17ae065442e9219a80cd80bbb02ef0323d0ae08b2f02d9263bc0b3c062643c0229f8d35c296d13d6c06e346469a215f42025030408259751c26e9136e8ad758e30a5a432721a291a2c868c467d833f80d0406d90353035a80a7284e405272f9782e924c94d09c16c4912c296d193c8fff42b40182015fe2fb24677819e419768e66439a2371c0dcc06f8070f01c941c9e06e50bad0269d134cb00144bb85f30185c189208028b8f42082b81d0ab405e90ac908f6452d22e390c9c8fff457d8a26d111e068a468b21a3119f60cfe03410349c1a9e06d9034c034e80d4c06b606bd836ec1ad406e217ea012150a4c1485461b018680ca885d24613028ec1376853945e3832fc2b8c2969171c864e43ff03ff81ffe8a3a17e0a14c4366604ea466b0186819dc85d2465f832f813768bc70ae30400452d219391ffe85394da902938124e865446130baa813768cc74413027d825b429690c9c8aff101287c68314820960bad0bcc55ece2f84451d0be5808a484440817a33e919fe8cfb034001a941acc0db60d99814e5149c04e614c20654852d219391ffe868a468b21a3119f60cfe03410269d0db206a606b5012b8366609bb429ca3098b4941001080288f6452d23ff85ed60452434521a3119f6068204d3a33e81a4e06d906b50203d090a9b33041d014980a728410451b012e87b7c23d9088804460a4e902f8200a3ffd0ad004110208215680aca856457ab818991c9e8dc7071302b3c15ee8426134d0b8f464f230f818762f4e065da5f311ccc85e65baf0b8f57a521b980e425c96171e8c9e47ffa15a00e520c4e4b39219900bcc0ccf071fa1c891b8e0dce06f701c101c340e07054f22c58134e89a644bd2132009f027fe1ffc0feb5796863bd1a3c3ff8165e1a1c45a3886bc3f14296d1ffc0f4644f50296d193c86081762a33bc0cf20cbb439a2b80d0dcc06e52eb50a5b47ff03d7909e8bbf20df88dfa46fda371c0dcc0dce072781c841cd45e1a0dcc062003948c4785c72a6547ffc2e390be00b6f19bf0cdf42c88aef85c722ee8177c137214b48c7b02928a07976a2efa82cf1b3b83042ed58677819e465dc100111ec8a5a45c7219395dce098644c3a1088107c0bde0577a16e019bc0485451d05398200223d914b48b8e463d814940a728a3a051b0121509ec05b802822337d08400bde510b0ffe17628f46857fa918852da327919de0679065da1cd10dcc06e50bad2a108447adcb9665864a87ffa2bed44dc22f85d6219521ffc2ead16d40f5e830a812f04e3423dd14b68c9e42910291809208cbb444b02dec2be4156808942bde34d86cee0c9c8cd6066b8aef852d23ffd0b62051e124f09c75d4105f105ed855e87ffa10f80b6205714493a331d152eba8a2eb4269a171c85e234290a5b573821488148c0401447ba2e3d193c8fff42b402bfc412c2e7603132393d0e50872946e381b900dcc06f2037e038980e2a0e3f0733037f80df4049044d782b3c19768b7b02be25e3c08920bb7420821854097804e1420b09a7864f230f82f988cbb430a8b75c7334b97c15fe18a4104b2e4c87ffa4b6cdad43ffd0d148d16467d833f81aec0d7b056702b7910f6043e380d1942172e02bfd6ed4b9651b8e22f45bab06f8037f0100509722dd5490c25b7509c08425020b026bd082090711bf5040145c7a32791ffe856803132393d0e50872a46e381b901b9c06fc071301c541c6e0e3f0392039981bfc0e1b070b826bc159e2e28430b0185419768bb74bc7a19c40ab222d742fb22dec084c51de080288f7452da2e3d193c8fff42b408f3109c084e242430106009280410453fa15682c60857a457ba339c0b7c8847059f815910bd22a7a11ee8a5b44a3ae08847ba3279127e0ce70a5904a50921040145c7a1b940e42b7ae08028a5b45c7a327914f40cef033c8b75419768e66439a2371c0dcc06f8037281c84134c89a745dba132563ac1005171e8dc6071f8104109922ede111e289b48f1068a85c7a3ffd0ad01f1a03132393d1b8e0e26071f82b3c176e8beb15ef0b8f461d89e54be6448e062746ccc29cc12e40c2a09a7437c21be51b8e06e4037e037f8135e138211ec8a5a45c7219391ffe89ce4274214b80a4c0a4e030d012150ca885d24da90184418b6331e14b4864e47ffa149009d2853944e7230d80c3404c0032a25a4051820cc60331057184e3ada8949a25f156b0c296d193c8ffe16cda19f019de067903a703b6c0f9207e8065da9d0039a4100511ee8a5b45c7a32791ffc0fff42b4011305abc2ce6445b022e80918091a048d83b6d081408170487012240b02246a149a21b980e20072116ab2b5851c9e872846e381b901c4c07150733037581bfc0acf02200b5a414feacef452b812e419768bb7430b0138913ac8b5e14b68c9e429d0291819768c3f0c0821588a85c2e3d0c4cad54189d0a5b4250029dc0a782ced16a9210a459f206fa03909fbd830a818785dbc3ff85a9a876c03f42af2d39fc23dd193c8ffe1698a14640ec807c942442d44920a07d285c7a16044e7e86e606eb837fc0e5223c14313218540c3c0bb7471fa39191b8e06e8037c0373c2eb4b212080288f7452da3ff859ee88b6045b8117011740edb4205024380912094e03acab3e90c8c0581149a21b980df40e0e038701c400e30072103970a5c85a247ef60dc80dd608810c9e47ffa15a0089806201481a7c681c9e872846e381b901c4c0dd606ff02b3c08802cef425c8267c2fa8999d53cc219540b40321e48281dda0dcc0729514b0aff14971fc5852da3ff80fd087f144a70908477fca4050c2a271a080288f747ff010e810ec074e5587a9038200a23dd1ffc2cc5421d021d810ee048e048f01d3957d086e6037d01c843f7a8b8f42c08b33c52028bb744cf8187826ee276e097206150270a4c5462742e390c9c8c7b063f0195118b6174a5984909353a00e16847ba32791ffc2cb645ad02d6c0fd0a73f42c081b981c76171257961bea5930aca2139fa5d690dcc0dcf565521ba072343ffd10f4087b021f2c6d83948b1e50c3c098f0623a48610c2c09be540d0a5b464f21be10df48dc7037301c001c7e0e660394ac8d852da3279542086e6038101ca40e682c84437c2371c1c7e2c79430f0263c188e861608432a81919768a56544f040144d32269d3f7a898e025c03919082086e81b9f0cfb036c9b3386ff838580e520734542704b8082108eb4b1e8b26846ba17d84130927821f011d9092415ba08008a5a47ff0203d40688cfa424c0128419f6068a068f8af2513be04f005350af58588e2c3103a703b6c0f2807c907d781fa01ebc8feb47a32303c56108ffe05978b13156c6b1221ffc28a443730a55825581e0211ee8a5b45c7a327918360c1f065b819700ea2077003fd21e91181e29a44727a1ca11b8e06e40379037f8092085223bb32c201608a2cbc57502b9503e903d9d0fe207760757891310b841d1f46f3a87850dcc0721367d040145c7a255c09580e7b03ae03c681e4c078843ce23c39181e19ef0268a4b494524b0310e900ecf03e201f59592cafe558062bfa1600a3d5921268c0f070ba478d481c3a680ed8ac2257f6075e03a001600181e1435468f0c0f51f1058057e707d207b3a1fc40eec0eaf54330615176f0a5b453b814f0094c094e120a0af981dfe0e7603ac88dc83bcc296d51dc327a14b6894e120a077c852da29dc0a7804a604a7090500b82077843ac8747d181e23ba47c52a2653230b8f464f23ff818ac0c5707f523d991ff68c0f064ba1cc10dcc0729520708f647ff06b6055741cfe022aa221809322b5f45978aef5430c3faa1ffc2bba55ac8fe68200a2e3d571aabac44ab812b01e340f2603c421e711e1c858006078481d49a4aea056382b950757aba5944523efd48426872572a0f6743f881dd80c4005800f8d085191ffe856802e00747d0af886f44567a373838a4296d571c2196453b814f0343884a6482905c248990ffe03a703b6c0f2807c907d781fa01ebc8feb47a32188014b48ffe06078addc514886e614ab01e0111d6850c02872888852d2296d1ffc0a77029e0ac3c188e861513342371c0df02b6303c0223ad0a18050e07bda3dbd098c096f09a308f7452da129422a4a55a1ffc2b4815ad03f980e9cacf656b085803dcf0401447ba296d567a881a040d821dc091c091e0757a1d011cfc8580060788e950a78a3e2171e8c9e47ff0315818ae0fea47b323fed181e290354590c968200a23dd14b68ffe1595a1038103c091a048d83b6d0eec875e475da303c5206a8f8453b814f1587c3ff856462b0643e201f581f5e87ac558e8fbf87ff03c681e4c079443c421e71181ea1aa11ee8c9e4517028bc0fa4879e47ab216000c400c0f15878626950c877982c027898727a1ca11b8e06e41334237f80c2a5b7615fe18ef514b0c9e47ff03ffd0ad00aff1458864980f920f5e47f5a3d190c400c0e03132a4d11c9e963043730371c0ab00730071301c541c6e0c9a4567815f10ce216fa48dc3d9e0ffc0ffe07fb83a980ee4079807cd83edc1fb40fee07f3a1ff1559a89df55910a5a45c7219391ffe8c3605eb819510ba48611051d82ef84ddc2e3917be05ec0abd0a5a43ff0aaac0f6284f00f9daaad942a816c90b3085e2171c87fe05fda17202ff42e3d0c0a0601176f04104bad013204d3433e919fe8cfb034001a280d2a146d0f7f28f985c721339133c897e2501052216d50572057f18c58304aa9f852d212843dfca0340693a1a5119f60cfe034501a240890a85e3e762a9a43730379c3a3eaa42171e86e5037d01c840e60175a04d3a2699193685e851fd0de7071d81cd015fcaa261c7e8dc70ddd22760fc908f7452daaa0864f41ff81ffc1a20153c0fe782e321715500a8a56052b9031855fa2af90aa2a2ea0dca2a6954210a5b47ff019f019ec3fae11ee8c9e45ad02d6c5c3c3ff854d80feb45a30fce87ff01694169e1f8a20d0100608008a5a47ffaa96917de1bad43662a6e91a0e04f106830a5bc101e85491577040045c723ffd157e8abe42a48a45d101e8bdf067d233fd19f60680036a836d83666192611d68846468fa33ec68741b291b2e86cc467d81a001a0e0d1f034a8341811d684764200223d911ae08da0242a1178407c23d914b48484077ba2519428c100111ec8b8e4437021bc1d4e1a2a542f0cfb06939efe826f127f86fd01c081c2c07295441143a44471d19852da30fc14ae2a1a4623a4b1053fca80c52dc18800b009dda14b488a7453708a690be848585c7a6cf8535c2ede0dca06fa039081005171e9b3e3f970977176f0c260ae30654463d0649852da3859415c2ce8d9dc30fc14ae13ba088a088e4069062e0ca9055e42b4857682002296909440a670f7f2349d0d2a8696467d81a000d04068a035281ae019fe06a414db01358114e9f1c44dbaa681082805510abd0b6b19bf0cfa467fa33ec0d00068a034a87bf822a4100119f40d270407a7bf810761152080088f6452d21b291b2e86cc467d81a001a0e068a035281a541a8e0d060f7f0135808a8844504470203d090a8412051d09b78dd6a1b31395a8d07068329b687ffa72b510f6043e39cf0400442b8216c407c13180a5213b21ffe887e079f2034852da32790c2a04b90623a30fc19768a46053fa275c8f6c2e3d193c8c1b03070c4785c72349d0d2a8696467d81a000d0406a506cb81a9052f0174a264a05d2430904dc8e8410cb847ba296d193c8de7071d81cd0170e8cbb42da0449514ac1242111c05b815df0a5a47ffa28ec184c26ea14b48fff451d2191830904c8026e41b980e421b3e20f904d607ffa1848096813720b02a04e088224be14b684c602948508820021ff81ffea91742fd01570375a86ca46cba1b3119f60680068381a281af40d9f06bb83418101e887b04532a4d43dd2a4de0b421da60b421f86080286e5037d01c8420d07ef6171c864e4345234591a2e8cfb067f01a000d9406d906dd836b80ba49b330d9da317817740c8f542c290485a70759820023ffd10f620344407a235d22cca154184e2b7a15cca286193c8729039a01899189c8c3f36af20962eb50401447b22e3d0a8c290345a70393d1df68dc70475a1c541a3ea87c467d82dac1a4e0d36049d8485852d22e3951a83ffe412c9dde14b48b8e432723ffd505205d242a402afd0d7086ba544b233ec0d040a6f036c836bc0c948649462d831e832a418800b00189a171e86fa0390a85a84c78bb785c723ff80fe407f40ba5203408ad0c9e431001600468c05c6431321ca5296686e603329a1686ff81c081c2c07341473a14e814ae80be14b68c9e42772a0c453fc199465dc29691ffe84f1043f0184808ac868a54660d16852d22e391ffe87f907fd03d3d09e2087e0e56811590ba4868a468b2184819f60cfe035101a9809aca06a0b0228c2437301b940e20537e5158296e08008b8e47ffa33e80d94080f454b85d285c723ffd0a900ab702a90a0a42e943ff848983fae26ae1cc21ffc07d603f421fc50b028aca1c76a2a611b6141650aa19520b8a85c6482f22959402c2bfcca4c21e84068849850c90b8e42e921b2919f60d7a142aa88387ffa917508ac887b39e104984ac50fff435c21ae519f6068006938345c48ba0456422aa4e14087c7e561ffc244c1f5f0ffe07bda93e47b7c1a781ab693ea0ffc0fff4345035e81b3e08a64613a81f8310016002bd4337c32a416000c401f1a11b0277685c7a3ff8181e0604030003fad0eec0eaf07df82edd0b00652e0b0006200c9d862687ff01e510b004b0e14b68dff070b01ca4210c8616052301389188e89d714ff0bb744c784d187ffa2d7c0c62331e0c9c8fff456f219842b7423d914b6864e43ff03ff8144c0a27028a014540a2c0744076383c580f1807c207c303e380f9087ca07cb03e690f9c0f9e047d023f8193e0651033e09fd81dee894e02c02818852323cd87ffa21ec0a9208a64844055e853fa2958843410011ffe86ca4366233ec1a0e06b8068302afd0a92203e15cc2b7a0c202b7a171c8aef45eb92e187ffa21f84dd44898169c2814140088f789821b3e847ba3279262691480829246790dcc05c642e2a12781bce073409722339c818c449516f44b9211ee8c0f083e241cd0dcc0e3b02e329fe02e2c17190b8a905e449f82de8892c296914b6a76502c009fa50a2207d144f58303c4842278a10cb064ed1a3c296d4f248b2f0fdba16840f8a89eb03ff082584fa427cf446d023ad1a3e8cfb06a781b444ef207aa42220273909d284c2186f0a5a427809de03d543ffd4f7e8d1f4348233ec19fc10064342821ec08c20a96020aa12b93e0c69b0da3c80940c10637a080084764d86011840f68880f4803219f91a0c8cfb067f0341c0d14069c069f81a940d1206cc13d029e981e76a025030427a7901285d6921dc3ffd10fc09ba44dba184835bc12da1ffe87aa422409df808a4887e1e770490443f841085c7a5f512634061605dba4c486274296d3296194f0c9d853e914f61d1f4a2b178685978652c329e53ea2ce41941189d0fff468fa1a4519f6068008032345c97e491b83a3e246a02d0891e43e2c82580c10175a3fad194b0c9d9bed82002236811d68d1f4348a1a4919f60680034101b281a2e06a10d3601155107c133a14b68fff457d89c39165e09eb052d29cf109e004f103d523ced4ea69d1f46f3a1b980e421b3e4a9d05814e9f0b8e45ed817b0503c9d340b341f1611ee859c03e8a303c43f6268e02e2a171916ce0490449f82de8224a86e6037281be80e4293ee4e5e059c052d21ff81ffc1f39467d894890d18868206b501b8819dc14e608008401452d214300a1c051107bba1ed10fa28c0f1210874154dd68e5e4398a1a291b8e0dce067d837181bec0cfa06a789b90101e883a022281041097404d144bd81318139c1eaa08028a5a452da94380f8aa6d64535014300a1c051107bba1ed10fa2a15c04f58303c48421d05472f21cc51b8e0dce06e3037d80e2226e41375a1a2919f61006441d010410b02175a054d856687ffa115508ac888f043f01ea949023cee08028fff4208821ec0820845642640345909a28cfe0257025bc0d4c09b71e770a5b44f5810014cd807d150ae090844d4e8402052da1604181c26bd023b211804bbe07b4479da18e0147e268e064da17150b8c8b6648750a5a45c72347d0d208691467d833f80d000d5a06d38345c4a4484f0027881ea91e76a46a126181ed108c009fa50b509f79344a23dd14b48a5b42c083038492c8cfb0f9ca13c009e207aa479da91b84bea853a0291029180920a68e02e2a2de825a288db02630f77838f28dac223e8dce0395237b852d223ad1a3e8691467d81a001a1c0d7f036081b14200c8d1702c1011144a4484f00607816040aac08465337a2dac0b8a8594471da31dce7fc2e3915de8bde25c325490475a11d908d2998e171e8700071f82edd0c3c8e9e14b4a5d2427c816844ca4046552f12346d088a0cfe068b0160408aaa63542780747d48dc1eaa14b48fff443d816044c6a9d1f43792379d48dc0dc7037301ea91c9e072102780223c20a40456431321a29185e0cfb06a784e983452345d19f60680036501ae52a94980414b48a5b5314811951a368cfe068b0115509e004f112fe07aa82002296914b68b8e43ff03ff81ffe8402043d8209c4bbe08a6479da1a291a2c8d17451f897d419f60cfe034001ea90d3c0d4f06bd8363c0da00dae0278016c8139c84e942b8a2f78184e8bbf05dd01921255a0502098b0a5b4447811140f54a5df079da28fd2fac3ff81ffe8d7b06c7816c82b74296d193ca46a053fa295814ae145c02e321c710e3c8dc706e7038fc1ccc072a0829032ed0c2c313a0c68192a08ca9006467d8d1a8200229691ffe84f1043f011590d148d16467d833f8200c86a6041309b7820022e391ffc07b442300925919f6068a0356035ac0d700d7a06c70367c0daa05b212ad895840b0205a112c82223c088a07aa4407a19f90d028d06467f01a081a0e06c6036101b300b0425ac02e9215552cdc2e3918be04fc425702ef80c908608063b8968811b63dde14b6852902630285909a2870646e386f885c721ff81ffe85c802a6018f80b24857402b722b6d10fc309e08008a5a422aa13c009e20a6f030403ced11b4080f433f21a051a0c8cfe03410341c0d8006c6036901b080d98058205c7295d10aaa059102e92317c647c95a517ac063e02c922dac0b8a871e488fa37380c2a072a189d0b8e43ff018700ba48aef462f81640647c1488248410014aa486cc46838341811b4203e3a3e8de7437301c8414b49b3e12a80115509e0953e171ca54d1fff088f03d5216050f0c6eb4157c8abf42a8921c852d22e391ffc0d1f434821a4519f60cfe0340034380d3c0d5b036081b141ab40d7b06c781b401a2e058202d9016040b4225224278013c409e40608129081ed14a32100642228943c11b405560423216510be0261e48c43ffe14b484f0027881ea91e76a46e12350747d261c10010ffc0fff443d8118013f489f7462f81050184e15c608d8938e14b4a4ba44ef813c009e204f2053501ea91e76a4f74e8fa1bc91bce8dc7037301be00dca07210d9f05d68fdec1310503c916c52dc6eb455fc296d0b0206081235093813f6ea479468fa1a4119f60cfe06ad8356849c407b4451f829fd0a520f77446d831fc282411880c6027ea080087fe07ffa930c0f688462023b21a4119fc0d3a06ad035ec0da009fa44fba31680c60063203e8a25ad184e0c9b443d810500e608571437302d781c76171a14b68a3f04b7829fd14ac105e437301b940df4637a14b685811249a1a291a2e8cfb034001a4413d60a5a452da32794932850c0287014441eee87b443e8a7edc0c1024210e82a1cc10dcc0e3b0394841790b8a85c64313214a80ce4449611d6847642308236880343ced10fc26de1ffe8456422aa21ec10fc088f0222840191e76930f03d5233ec1a3e246a12370747c4902247b3e730a5a452da14300a1c0f77522d87b4852d291d852dc296914b69fb7428886c3011d687b4446d828fc1eee852914ff0de750f0a1b980e42414a0e128e1746e3837381c7e0e660395041490ec4115908aa887b02229006846b8485847b287047ffc13180a5285a619f494ca11d7040145c7a15000a880545074703b3c1f5607d6121f22cbc0b00865a15f40c0e35230c9e42c0090f50cc80cce064da171925621cc219768c2e4a5f0e668607a43282c0064ec627425bc4d3c296d193c8e5e43982371c0dcc0e66070b1130864f27420158c8e1e438821c451b8e06e606e7039981c76105e4398817190b8a8c9b43329275852da29dc0a7804a40253090510e900ecf03e201f580b4c0c0f02c02371847b2193947c685a902d5016b00e980ed703c803e3c0fa807e907ed8747d1bce86e603908169847fc07a151fba2be9124c8fe917fc237142e0a3ba85c7a2edd180c8f8a14b48b8e45c7a3ffd09e2087e022b21a291a2c8cfb067f01b281af60adf4308018480ba48bd605dba30191edc160119ac2e3d3a3e8de7437301c84176e861547b51d1f464f21bc91bd48dc703740393c1cbc0e6b0623a326d1934867006350cbb861f8cbb86eb037f91e0c3ffd16760a8f15770fff459b88f0942f005493e690b373e25040147ffa15a0089804e242702106022042e3d0de48de646f52371c0dc806e80727839781cde0e6b064d28eb00be4311e193c8622030b032ed0c8019d2131e277a46d8296a171e8c9e51c508e5039a60626462722edd0c2c0e3f4390a371c0dcc0e5e039a032690ce032ee171e8e4f43942371c0dc80e3f06ff02edd137e8bce09c50c9e51bda393d0e50872946e381b900dcc0e6606ff01cc009c48c9a430b0190065dc2e3d193c86264627230e80be40616064d28b3065dc87ece8fc747d0de48dc7072783979121c287d1b242e3d1c76871e4373037380e60072a46730fff443f0592d395a7356080288f7443b010f057bc10d80e70652e171e8c9e47ffa15a0468e8e4f439421ca545940dc7037201b981c7e0e66038d01cc0176e8c9b463517af916e8c9e85c7a1c711c76871e46e381b981b9c0e3f039801ca8466e0bb746030326d0bca313a17fc0c3b0c4d232f421b01ce01d0e0e9702d3224982d308ac84626873903a208c290b348ae2171e8c9e47ffa15a01c9e87284394a371c0dc806e607330386c0e200730064da32690c8005f4065da2b1918d62a7a46148b0602cd08c3044928a26076322a0845703b1d15c48ba0181c08f7464f28bcd0a320764065781f19171e98ef0c6d8313931ba8a9a063702f3819368e5e4c720371c0acc8dc62eb50401447ba8925116c08ba040b81da531481810463582d98d3ec100511ee8c9e443b010f0091c074a460707c6845ae22ca062728b552ce48664071fa8b2c64dc30ec0ab22bde171e8c9e431323139187c17cc42f2832ed19368e6646e38e5e85c7a393d0e528dc70373038fc0e600bb746370c9b85c7a15990aca8a9a02ac861d8176e97cc09068e3f858322a087ffa15a00e32071c44ef18e831bb0b8f4e67230380e388e3b438f2371c0dcc0dce071f81cc00e540c9b464d21899189c85e502f90bb7847ba2969171e8c9e5136a14600a32074503b203c5c1f0e0f9706578303844ec228507ab213c044a0850e07b5263bc31b618dd46272179412ec6a0a1ffe856803100189926ee04ee439421ca92c6085790372037380e34071e05b50b86852d23ffd15f6219e4533029a843e488d7046d215a852d23ffd43ea2260457d8898c44928eb707670867c3af429690e8084f043e90a5a5121239e81d1e075003a02303809e022504286014381d0c87424e82a39792f881cc24496206a0fb507db03c8e6d6a0800a08d11ed1d1f43792371c1c9e0e5e0607088e464f43279132e0c0f111a8747d0de48dc70727839780c4c8c9b464d219c0d66c100511ee8a5a445b022dc08b808ba075b83b381dbe077402050205c0ebc98a40c08213c03144a2191035214300a1c0761475fa74150c6c0e5f50ff09ff847b229691ffe88d7046d823680ec2a034100f012151a4e8695467d81a000d080d1f067f841e9152c0461023b210550a1c04ae075fa7415350013fa0dc81c160802a1bd11ef0b8f46f3a87850dcc0c0605ff14bd8607a1e4873d03a3d0cf423d914b48a5f0533029a811d68d1f4348233ec19fc0d27069b01a6042fa7d5e080288f750dea1d683792379d1bd48dc7037301ba01c9e07210735818994336313a080288f74310018991c9e87284394a64ed1b8e06e40373022d81174040a040b838fc1c3607100398060412d5e5b7208ac8455421f02238242c21d810ee062009bb84ee8e8fa1bc91bce8dea46e381b980dd00e4f0390839acda143ffd10fc21a60475a1a450d000d17022b22bed0354100111ec8a5a446b8236842b48a3a411304f00fb5073c03ed87d2e171e8c9e461f818782cdc32ee14b4a1464278013c50c5412150b6008c6124f05bc044b057c901281318268c1698775c7ced430c218542d30fbf82d30ffb82d301fc40fa40776075783d9d1e9ea09641c1088e05b7093b87ffa2bec111c229a08008b8e43ff03ffd0afc0a8f055fa2aed154e055005530203d3dd21f130bf90bc618cd0a5b451f825bc14fe8709470b2371c0dcc0e3f037d06cf8268c16980b423f3a0fa285a20f8b0400447b28534101e842c0230811d91a3e8690467d833f81a4e06983eaf08f6467d233fd19f60680069781a54fabc100111ec88f7452d2296d343889460f9da7edc0b4c07f103e901dd81d5e0ffb077583cdc0ff20fbf07fd016841f9ca0f94214810a80858080f4304033e90cfc8cff4340a33ec19fc068003410347c1a5e06ae034a8355c421e210e446b8236c090a87c1424887a413624051a051d03dd91e9e896f3fdd209641830401447b2296911d48462045f83dd909ec0485504b07f58404a0f6744d32269d0a4c097b025d02818082084c80f830fff4fdb22bec412c20b41060881a811d68f67468fa1a410d228620067d833f80d00137703550356c0d0a0698068b8837910fc0f4f430405d68fe2c10051ffe845244430832c3f2a8411054b01184082084154257080940c10175a04c704d2852da14a40994277a08008a5a452da82053d209b12041f014b809ec0a063f310401452d214300a1c07c147bb280940c10175a04d32269d099004ba082108f6452d2235c11b608da101a01f05415204855040a287d00f4100108028fff4693a1a5519f606800342033fc101e8411054b01184082084154257080940c1004c824310dc64372a373d1b8e06e603740393c0e680e462f0d08d7046d080d0410204854693a1a5519f60680068f833fc3c6a11da08008a5a45c721ff81ffe85b0045f87fcd35e40476467d81a4119f40d76067f0203d3dd20685034c035ec1b0e06d0054b20458200223d914b48b8e43ff03ffd11d68d1f434821a4519f60cfe0340033e81a4e0d3603510353c1aec06d1034281a601af60d8703680345c3dd2203f022921110088c080f4242a2a5808c205b00d7907a41082a857042c521478178c309e11ec8fff421f021f811360485426aa02d868b2791d19fc06983d210400447b23ffd10f6043e20290cbb430b04e2852d22e390ffc05260274a24ed139c8b6f3f7106f8437d2371c0dcc0e3f073301ca4da141001171c8fff42d8022fc3fe68cfb067d035d8101e9ee9054b0801435e404764348233f80d0a0698069d035ec082a9b1202b8217844b542969171c864e47ffa14c80a1c1e90434ca1a690d000682036201b501afc058a42b821980177e319e14b48d1f0697811d90a647a42134e86f8437d2371c0dcc06f2070b012410a5429fe11ec8a5a45c721ff81ffe889a0223012150b601e90456fa15b91474051e02f00c278200a2e3d0c4006264727a1ca51b8e06e606e3038fc0df409a644d3a263c131c0bb744bb841084e3865251c9e872946e381b981c7e06fa05c7a2699134e898f025c8bb785ef0c3782d307d1852d2296d0b4c07f103e903abc1ff60f3703fc83efc1ff405a107e727da83ed81ce70fc98115536b408860f8e07cfc1ece862009bb87e5519f60d1f0475a14300f828529026309de82002590447b4100111ec8a5a45c7219390d149e47467d829780a1c0cfa06870349c1a6c06d907bb2203d090a8608046d0221c12768b6f032a219782fa885dc04bb01749155c084644bd8130824308f67437d218800dcc07290c4d04004fab0fff847b229691ffe887b0230811590d148d16468ba33ec19fc0680069381a600d220474423b2235c0a641e90090b043e045f811590d148d17467d81a0019f406910407a236823a423d914b484854f8e0235c16dc045543452791d19f60a5e069b093b8200223d911ae041e26f707fe02d307fc83ff03ff81acc06e10677131f820022e390d148d17467d81a0019f406c1036281b280d72080f42c101749154e08da02ca217b055f4347c0d1208eb446b844885ed05d286e38e268200273f8e7441c550e2c8dc703720393c0e400e673685087b3dff0b8e47ffa1159395a068a468b2345d19f60cfe0340035d81af606b9055fa2aed0aa00aa60f748174917742b7a11ec9ca414b506f246f3a371c0dcc06f8072781c84f7a412d84dbc2e3d1df60608031323139134e89a645e702f9c5dbc1df9169e3f3a171c9aed0c9d0b8f464f22ebc0bb00c1b030703078183e0cb7032e03a7c0ea20ede03b801e541f2c07d803f502e9c0bac0cae032c04459223e0e4f439421ca50e548dc7037201b981b9c0dc6037901c001c0c0706070781c541cb40dfe03828386c0e340e5706ef81be80e200730070b8747c3baa8b2f0f36a10a43c740400447b223dd14b48a5b45a701e09128c042a02160203d0b420cfa467fa3f1d19f60680068f834bc0d2a1e8c053fa14683d200485424c0235c092088ea4290011883dc43ffd087c05b0045f8927852da14e8080088f6447ba10a80858080f42d0816980c1009a6467d233fd1f8e9e5f031c833ec0d000490468f81a5409220485446b823a91176046203dc227fd141c13e214b48a5b4f01078d10a741dd90f1d02d380f04894602d083f1d3cbe1e593c6d08f747ffa15a0090c093f05b505c4847ba296d092084910f2381149110c0af742be21568153e0b6b0b2903df90a5207b0422301110a52c100111ec868a468ba33ec0d000cfa069381a44090a88eb423b211a8f1ac78e0f12415f8f05429690a2205a60ff50461101f08f7452d2296d1ffe8568053fa7895169c07824287014440f7087fa429001688f11c7884169c1e0a3c181242287e349e11ee8a5a452da3ffd128c05a107e3a7840092084910290014880f7087a44231021f83b9e11da11ee8fff42b40121816d405bc0b891cad022b26eb41a2e8680035c82af9154c4bee14b484f00278829b814be0a6a03d821e913bdc07824ef8027693bc6897b0263016881efc9af70ff504014ef50a5b8200a296d168c1de3429d0138909c084180208226380894276e11ee8a5b47ffa15a014fe84ee42910124116d4093e0b890fff443d021f809c41e920b8c85c545af02dac3b081dc31efd08f6468fa1a4519f6068006938345c090a845244430111809dc1ec208008401447b223dd14b48fff4ec3076640f0489460286016f0092092ed424881258125c0b670296213881f8e87a44278821f811b6059a0475a347d0d228cfb0340033e81a4e0d170242a1149110c088704eda2bdd101e842836ad0401447ba3ffd0ad01d8d42430127816d48478423ca233c08621042080288f742482125408f4847842121067821487530200c100514b48fff42b4074880f6084f00eaa81fe93ae6842903040326d0acc89a7458b820dc54f423dd1ffe85bc024824bb50922049604970291c09c407a4443f0754d14b489460eae81149110c04440223052950ab42bde11ec868a467d8349c1a6c048542230235c49dc19183aa4138e0f050401452d225180a221d454214818200acc856544d32269d0850083708211d3403dc216f0080288f747ffa15a00920892e05b3812540c720501425d01041153c06082f2108f7427c827bc3a52049045b383f1d35dc8a8e0bad018202b3423dd127e049e05bb0321828542bec111e115614b68529026309da847ba742452dc296d1dde894e25871cf3171d0a5a4350250e90d0004a12ca708f7452da28fc3a0a8e5e43982371c0dcc06f2070b029fd094873521ffc05811f5f06e61c2d0c9e464d2326d0c8206420d3a9a338d3f0c9a847b2296919f48cff467d81a000d1406950242a1284111c11560ba4896e04bf899b82002349d0d2a8cfb034001a2819fe04554222880f8200223d914b486ca46cba1b3119f60680068381a280d2a0d060242a203d0942088708ab08f74e688c9e891a8b8e82530490830a83018627428b80a3209bf0f3d08f7464f22d6816b62e1a08008fff43452345d29da8cfb03400152019f406a0035c81579101e8422099d0400447b22e391ffe943a0242a13391a4e9342467d8108812fe06b825df0b8e491a9ca2847b229690d948d97467d81a000d140695022b212840944121614b49c9e425081288e4ac11590d148d16467d833f81aec06ca06bd82b38e45c100111ec943a0242a13391a4e9342467d820f80d14229e171c84564b2581a291a2c8d17467d833f80d000cfa06bb034e80da006a004cf244c8264a94f802e4096e84f583ffd0c4c8c4e461f030ec0c2018f035d90a5a42508111822a4296d1ffe9c5844f586cf80c4c8c4e4b39030f8187606200be626bb10f64861505af06a600f4c87e5443f02a3ca4d429691ffe9bf84de5a2d78388a84a2021f011590d148d16467d833f81aec0d7b056702b7d0c201226375d0400447b22e391ffe9c2c0a4d215240a901c2f4345233ec19f40d0e069381b28101e848542e9211100aa804c2023708468a8a08a785ff030185dbc100111ec8a5a452da2e391ffe887b043f0701919f6068a035c051b436b495140242a14c00d288695434b233f80d0006820354033fc1b2e06a40407a135409d289ce461781308084405d242a40157917dc52d2080088f6452d233e81a4e0d3603510353c0da2080f4242a11100942052636cf0b8f47ffa4898375c86100de506f9d10fc1bec05dba30ec367c189a171e85e4030a818990c403cea11ec8a5a47ffa6f6519f6068a06bd0115909420485434b21a080d780ace379b08f6452d23ffd1a4e0d760242a2b3809420456468b233f81af60adf45af06d282e342969171c8b8f432723ffd0944043e022b21a291a2c8cfb067f035d80d9406d906bd82b3815be8ade45af016c40a90065442e9219a817ac1aec42f20bb78d9f0c4e85c722fbc0bf4174a11ec8a5a45c723ffd3714048542508111828da85260345234590d188cfb067f01a081a9e0d76036501b641af60d8f06b502b38366605394db7213680c2409ce4274a2f782e942e390c9c8ffe07ffa349d0d2a8696467d81a000d04068a035c035e81b1c0d97035e0229d159c151442a48526915bc866102d921848167405d245f78abf832723ff81ffe9225456f23318151e16ca0800864e43ff03ffd10fc1690426a8273909d284c20210030dd0cdc24ee1ffe8455497e1514830b0cbb8208841086cba5270da34530c83e423d914b4864e47ffa16c4124c065445270539838e2371c1ccc6d0a3662100211ec8a5a4242a1284d96c296d193c89eb0bc222e3d0c080600176f0b8e4327219290c928c5e0317017490c78195214b499f00c9d1ade44cf2133912cc6802080088f6452d23ffd0d948d9646cba1b3119f60cfe03400341c0d1406a8034a8351c1a0c6c6e184e15c2090a844602930114910f6087e0407a1354097c273a14b48fff421f028dc0b6008c7124f0a5a44a31719868fa1a4919f60682067d01b280d426b4a35a28c9b472fa1cc10dc806e6071d8171516ee05bc047ba51e464f4236c18fe08eb4283250f868fc2969147408bf34f306800d33059e2ae3060c159d08f7452da2e3d193c967205dba32ed27780e6b42e321ba0094804a606f5049085c7269b028fc174a34d8124a29db147d2d7f0fff422b251b410fc4c3e17be174a19f61a2a34d844ca35841ab54d6224b0d11ee8a5b464f229ec094804a60627212410cc8515e11ee9ab214b70a5b461f02ddc0c4c8b8644f5038e91c7686e4037301c980e601a5a193708f7452da6aa4355605c642520129819368490487e8e5e871da1b98d0b4296d171e8c9e4d4ea29ec0b8c871c46e383998197686640635146f85c7a1899189c967202f297cc85b30296d193c945c465da12900b78529e08028b8f42a2015140e9007d60ca78ac6847ba3279145c051807b521f490f8c863804ff2326d0e0a86e41cbf06e60e610c9b458da397d0dc838be08ec89274348233f834c42e3d1ccc873446e381b981cbc0721064da31bc5dbc44d05c7419e4262694c319770c9e464d2326d262686e606f381bd81c9c0729039a0696819769a524332146e85c7a32791ffe8568032a830f8188c85e5185d08f745c7a327919769a3e0635019980cca0c6b024822edd1c7e8e4646e381ba01c340e1e06e7851402082159a171e8c9e465da31a8176e872048cf21b9011be0470072d8645831b0cbb872f21cc51b8e0dce06e3038fc0e2210412a0716420ba50b8e459781698169c0eeb43ac22fd80bf014e711d50a5b43ff019f019ee1ff21ffc1a1803c0216a07f5c2d380b4c1e160e60326e184c1952161e15320c2426ee11ee90da4820921a852d22e390c9c8fff44e7213a517bc0c3602e9219510bbc0bba02b8a32fc198c14e6097c203e33f80fff443f16bf82002216810ac203e193c8fff42b40333861741498274c189913b48e4f46e3870086759443847ba296d094804a6090c2124121fa1be214b487fe02b9064cd13be04f0027886760339a875c078d03c981e5c0798479b067403c441ff81d9e07c403eb01f681f6e87de03d6264ec0c1006200c4d0401447ba296d0ffc0fff42b401130331688b6045b811701174091a048d81dc00ee48eea02050205c121c048903af23aed314806080ca4a18801c9e872846e381b900e0c0e26038a838fc1cb40dd606ff0386c1c5e0acf0220066750c2a16dd429e014e823d2604214b68b8f464f22edd2fa896dc42ac8263c0caa130c45b3015e926348a77058da16e80a100c6b190f040145c7a32790ffc196f460d81838183e0fee43d2218950c100e4f439421ca51b8e06e40373037181bfc07100bad015990aca855a0208212e00832138608028c9e43ff0656d0cb40ff747a7242240c1015254313215681c9e872946e381b981b8c06fa020825d68ad5423dd14b687fe0c77865241f360fda0ca58653c29f286e54c9f103e847ba296d1c3c99372e9108f74ca00a5b830401899189c862003d703d581e748616030a97cc8390a4c110dcc04a402531442847ba296d1c9e943546e381290094c06f2092108f7464f2649916b40b5b03b603c980fac0fd707ef82e190e3898ed1c7708f7452da32790ffc18c54517014641d0e0764078d03e1c0f880f8f07cb81f301f3687d00657827ac14b48b8f47ffa182031b618dd4c7781899189c861002f302f380c2a18c843cf2251810fc18e842bc063900acc84290bad211591b8c868a468b2371c19f60cfe038e035d81af60b86456702d7856fc393d0e528dc70373037181c7e071029f30b8f42f302f38158c8e1e43892371c0dd00dc606fb85d684d3c2e3d31b22ede0ab20c3b2a4b040147ffa15a01c7e8e4646e381ba00dfc0e1e03928393c1b9e0c4e4bad030b90aca963c28e10a5b43be22538a294100511ee8a5b43ff05e0509400a77029e029ec0948094e025305eb1081c081e0457022d8116e045c045d01ce01d6e0ece076b83b7c0ee00772477501028102e07594c5201820c51438792f881c42171e8c9e47ffa15a0302086550c35061d8158c988046e381c181c4c0715071f83968159e0bb74b39230ec0e50857a4a3ba1b9016fe05ba04c78386c1c5e0508098d22a79190e8c6b16370c9e47ffa15a01c340e2e072782a79189c8b6603320b1b85c7a32790ab20bb7488f838fd1b8e0e4f0313231390af00cce170d0b8f464f23ffd0ad0044c05d30185027780c4e4727a1ca10e528dc7037201b980dd80def037e01c000e0c0e26038a839681bac0dfe03828391c0e6c06fa039802b3c088016dd075da26b810fc182a0c17a1560306205664c1d82e190cca182042f52267c4ed42e3d16fe05790334a13b80bd00c6a0920232180a14265a171e85602e490b8f4563215e9179e0b7f0cd30b8f422601880112e14540c1002e190cd2857805e78ac6852d2327916bc0b66033281da513fe0c9b02cd03afd190c050e028505b59132c0429134d0b8f464f23ffd0ad017d445d305efc158c85580bfc81899189c8c3e02bc01794197693bc05c3239991b8e0e2e038c816385b542e3d193c8fff42b4011301c9e87284394a1ca91b8e06e40373037380dd80e26038a839681ccc0e6e071781c680df4071e0567832ed16ee0c3e033a22e190af88b6a444ba16390bd00c6e09202131832242e3d2f9806264727a371c1c7e150b42ac8bb785c7a3279187c0c3b065da2edd0e6886e60e430dc70373038fc1ccc07292f0d0b8f464f23ffd0ad005e6054d031391c9e872843952371c0dc80dce073301c680e3c0cbb45b502ddc5c34100511ee8b8f43ff012410de48de746e381b980df00e1e037281c842f34179444ab812b024801e6208028b8f43ff015100a8a17491f6f07fe0bc683fdc1fdc53e60ab42b1a0ab206210af504014bad01820134e856642b2a20dca384327920a406264b39030f865dc296d171e8c9e43ff05d4d175e05d8060d818380ee00fee45d385dc10e2086e60394827ac88b423dd0c100c464727a1ca10e52872a46e381b900dcc0dce06e301bc81c3606fa038f017190b8a85bc024822d9c2eb294bf08030401452da159928e6883704f589a78200a2e3d0ffc174742a2015141d9e0fb743ef05d200c102b1a2d1052ee193c87fe0b36a19582e4084290b9d81dc80f301304081f05a20a864182025865cce1bbe86f0437303738203e07110acb0a5b45c7a27ac2d988dc7071f859c90e5286e6037d01c400aca856642ac82edd0bd2269e203e86e6037d04d2852da1ff82cf61717476701e382cec3eda0b3c046208ed16c00b6384b0c080288f7452d232790ffc0fff42b4011302d1688ae045b022dc08b80ed7076f81dc90814090e0304047a42d988dc7071f859c90e508729439521b900dcc0dce06eb037f80e0a0e1b06ef81c400e3c044002e322d78199c0b66033281da52d9a075944a3016682db896dd075da21f82dac850e04ff8ebf825c89c685c7a3ffd0ad00a9e05dba1564563410011ffe845643452345d29188cfb034002a58b27421ac477c32790e380e4f02e32333862741ff8129e0eb70797a4c10286a10522ce512c32d1908f6452d2115928da08a742510299c14d604854a8a2349d12be0cfb04cd21a94b49c492422b431a864dc23d914b48fff425081288128c0a67053583bdc0ef0947d0242a21f81a4e8696467d81a080d1406a506bd0367c0d7808a745670545129f0099a427289b78527065485dd0c27820023ffd10f6043e2c3f167e0982040f829f288f7470f21c411b8e06e60379038ec0b8c85c542da121b852da1ff813d61dca14b687fe039c01cf00ea493040a1a8414813d60b8f43132313918760614176f0a5b43ff059910e78075243aa052cc29a6105229970b8f464f21ff82a2085da062b0315c0c580ee7077501e641f3c0fba03f703fbc0ba8161a1fef0d1708ab0c7f046d816552c7a23ae19f406910a72080f87ffa21f808ac8d17434001a80133c84b004af94ed8a72868a867d0349c101e8887090b123a1a3f04014b1b81599106e0419137f04014417010584dfc1c701c9e05c542bc06268200a3ffd0ad00e4f4394a371c0dcc0dc6071301c540e200acf057ba1595158c8847041784108407a33e919f6068a0a8a04558200223d911ee8a5a452da3ffd13d60608086581e11128c15d1064b03fed0a2215c74214810a80858080f467d219f919fe8cfb067f01a001af40d37034a835dc159c15e40a92a54e521128e1e43882371c0dcc06f2071d81ca40b8c85c5462722d780b780610024822b7d0922089a0242a235c8aec10050ab415de03132393d2bb21ca60802857802e2a1c711c768dc70373037180df40710020821599106e269e0e6087314373037381c7607290388817150c4c85782a73040147ffa15a02ad6855a0acda1a291a2e8cfb0340033e80d2215a90627218990af005c5438e238e91c768dc7037201b981b8c0726037d01041185c886a025c09a78200210051c9e872946e381b981b8c073002082325808220ffb4407a1670a724100511ee8fff422aa115910f6043e043f054501e9c8f66484484ec80c4c900c4727a1ca10e528b5e06e381b900dcc0dc6037901c140e200730020821241192c086a025c02d9c092a120507fda15990a0007e642ce02a380f7486300231011d90b148690467f0d87847b223dd14b68fff42b405495211286200a9ca38791c3e87104388a371c0dc806e606e701bc80df80dfe0393038ec0e52073104d7817190b8a8c4e464b016f0185c8ffb4248214880b38049105b3812580fcc89bf44b781ee908c40476468fa1a4519f6068006938345ca604100511ee8fff42b401595158c886a0433010411b8c86e546e381b981c34071c06f382a790b8c85c545b3921b8200a3ffd0ad006264727a1ca51b8e06e606e3038980e2a071005678159515ee886a042384108200223d928da0444202914b30a5d8534c258653f629e0540e193c8fff42b4038980e2a0e660567846182bd41005171e856642b2a15680ab240860ffc14d403b9040f829e053aa0800864e43ff03ffd10f6041404b30257c99442e3d0c0c0602176f0b8e434524d2ca7341005171e94da29bf0d1f42e9233ec36542368475c33e81a4e1077444390108200a1595158c882f0433041082ad0156408208bb742a7021a82b344148a66432791c7e872146e381b980e38073429590a5b44f594c9867d8d1f864f2189918760c3e065da4f1d0dcc1cd20d1406950a368485843314bc86e3872583908bb784350410864f238790e208dc70373039981c7652b213d6189a193c8e4f43952371c1b9c0e66038f0484865dc3279187c0578065da171521e6399a08008401447b223dd0820849042088124480a44048242c1a0034ac1b98388423d914b48fff4a46051b408ac84a20242a349d0d2c8cfb0341035e80d784efa1ffe868a468b233ec19fc0d7606bd93be852d211180a4c121128db0a5a450d825784cd425f826741a8128748680068b946d86f30399c818c11300dd80715044b8af78200a3ffd0ad04ea20ab41042176e8c3b188d144114b50c9e47ffa15a00c4c905e461f01b981976870e038803999153c0ac646e3815e00e38171611ee8c9e45b382d9809208cbb46f521ba0735c16e80ab02bda282013b3287b040147ffa15a0153c8466020c892f82ad051140c4c8578086c85c58394a1b98889419d832a4379c24841284088c115619f61b5619f6356e2728142c476790cb869fa4b709b342ddc187c13880af508f7464f2393d0e548dc706e701bc81ccc071e206b142a43b8138e8a1421d90865c100511ee9362445b022dc283e872943730377c23c450610dcc0721082901899187c0c3b278f0c9e471d81cd00b8c85c545bb832ed199c48ee080288f7464f2103010360876021e01238123c075103ab01024121e0608043584fdd187c0c3b09f384f1d189c86e6071d81cd026ce171a193c9388057ba15f10ab20b7709f3818990c4a8c0708292447c0e4285c643730333897ec2e3d193c8e4f439421ca50e548dc7037201b981b9c0e06071f839981bb4070506ef81c400e3c105205dba32ed08f4847942e32159924668668033282d9808d0912802f489fe85c7a1c400e42105205dba3139277805e608f585c58567056e83400d97864f21c710e3c8dc706e7039980e540cbb430a0c4e877510cb87ffa15a00b78089602e2a1c711b8e0e26038a82b3c2be42a780820855a158f0401447ba296d26c48876043b810f009140740431004e2026ee0af742be213b90a5206082725076c07931356880fa1b981bbe115008f30b8f464f22ebc0cb80cae08db9116864f21c5526e01c5a080088f6452d23ffd0804087b0453a1159094204a20224212150d128cfe0d2907004380a371c0dc80e4f0390041483134371c0dc8071c07278399c0b8c85c54312a2ddc199c32ee11ec8a5a4242a1288998440f826084d7e25ba1a2a22901041082901715205685bc038821b9882f41b98394c23dd193c8b5a074d01f582290171a14b4864e429ca337c0a3819520800868a468ba33ec0d000cfa03500203d12fe133a1ffe8d27434a2413519f60cfe043d81a280d120448114f040047ffa21ec0828045642b72345919fc35ee11ec8fff469fa1a8119f6068006938345c96d42b790adc8661184f0b8e47ffa1749159c05e105e38ade847b229690c9c8a27028a0539861d815640bec8626491c0724839421b906ff4459086d4393d1b8e38fe18bc174a14b684f404f50f3a8200a3ffd0ad0100c42b2a2b1916cc082f153d0a5b464f21c85209e86e6033c019e80e6832ee10f6115a08008b8e47ffa2af9157e8aa702a481520101e85d246832341c366417490a90157a11ee8a5b4727a1ca91b8e0dce03790385c0e3c4a4a11ee8de7096c049083ff035fc0da2061c15df0485467d8d27821f0456822b210f8242c23dd14b68e16071d829fd125c171a0dcc1bea11ee8c9e48fb832ed09208e664735249f51b8e0dce0727837ec189c84de135d040145c7a1ff81ffc09570256025681cf6075c078d03c980f288f2e03cc23cd8102c0bab092692b083730e3b852da49d013d64aae25263ffe11ae23ae11ee8a5b464f249f90c1011f7094f032ed1ccc8dc70384829fd240a486e11ee8a5b464f22de80ce404904313248140e548a7f46e70e17857d928f853fa1719125c124208008b8e4447811550d148d17467d81a0019f406ca035002679099c84be04bf112784b305d2861f89da892185c5847ba327916f4093e065da13b11cce86e40e030b7a19770a5b429d029d8241608f7464f23ffd0ad0125b4673832ed1ccc8e6b46e381ba00dfc071c03928393c1bd405c6424821258137e0c2e24770c9e42e2a1c710e3c8e3e48ef2371c1b9c06e8073301ca80e180cbb430412168913048fd0c10492212be267a23801a4611ee92364373038ec23d4417a1c7686e6037d0182090c448b824668dce039501820627433ec362c11842d94371c727c1b980df448620bf20bf70ba50a5b464f2385c0e3c11e414ff0a5b464f2333c199c0a7f42e321c310dd038fa13d6296e1ffe88a743452345919f60cfe06bb035ec159c2b7e0a90174a0b78124208f4849e202b0a5b44f584d1852da32790c4c9205241d0b770b8b068a4275233ec6a7c339853fc371c1c9e189a11ee848608e5047782e2c1b980df4134611ee8a5b47ffa15a0125c052202e3238e90e3c86e406e701c980e540c2e189d0c9e4379237a91b8e06e8038e0393c1cd605c548298626852da27a88e0c15e0563424fc2e2c32790cd00ccf02e324020627419a02e343738395433ec0d440d4f026a89ce864f23ffd0ad0044c038e238e90e3c8e3e46e381b901b9c06e80733037581bfc0726039501c3019768440237f08f7452da327916f4093f065da29fd1ccc8dc70e13061609c106801a2f0a5b464f23ffd0ad00a7f44df83398185c18960e5291b4037310da847ba393d0e52872a46e381b981b9c0dc606ef81c400e3c1041023d217150b8c849e21d9119348cc043690dcc0e3b02de05c5871fa39191b8e06e803770373c866423dd22c8849e0373038ec2e2c23dd193c918548b221b981bce0e3b039a017150b8c8b5b0248216d016ee32ee11ee8b8f464f23ffd0ad010da43730379c1c760e4e039481cd00b8a85c645ad81241092a05b4023c232ed0ddc86f043390371c1b9c0dc6071f81c442082105202b3231190bcc30ba080286e506ef81c400e421041082910df847b223dd14b48de7071d812410b8a849105b5812150a4c24ee092086e61bcf040146ed81c400e42105202b2a213c165c11c6171e871c471da1c791b8e06e606e7037181c7e0710039504104222c10520313231390acc856545f30179888fc17e017ec174a133c912e099d0cbb46738a7f820022e39096204b20407a25fc2e94283c27c4174912cc203e14b68c9e470b01cd014fe866819770b8f438e21c791b8e0dce071f81ca8222c2ede0822203e171e8c9e460d81838312c23dd171e8c9e43728377c0e1c07100390843692082047a4879043f0176e8c1b0307032dc0cb8062542482393d1b8e1bca11ee8c9e432d032d80cac10ec0248217190de48dc70e39040147ffa15a0119c0466054f10e08200a23dd1ffe8568024a812410de48dc7038c82da90b1808cf086d8ac782b32159508f4883604278410837290cd8200a1c711c768dc70373037181bbe071008208104108f488360acd0ddf08208479847ba296d171e8c9e47ffa15a013d606080435842410dcc0de7070b038ec1c9c0729039a017150b8c8626462722d6c199c060e03390424c197685d902ea030b921460490424f024fc08f28a7f4378226f81b9c0df6134f08f747ffa15a0092a0b67023d237790de086e406e70386c1bec071104d3a159909702a7a11ee8a5b48458c9e8200a2e3d0e20107c42a205668517028bc53fc18807b34345d0d001ae611ee8a5b464f2379c1c2c07340248232ed0a440a5714ff04014372906b820023adc1d9c203e080087fe079783ed8407c41c120bc86e60dcb0401452da27ac20bc86e606ef81be820cc8431043384108200a11e908f289a744d321068109c10420b70195211ee8c9e46f3838ec0e5207340248217150b8c862642da019c865dc2e3d17fe0c07176f08f748218c9e82002349d0d2a8cfb0340034fc19fe099e4267212a0407c38fd20741c8608028432021a0410847ba32791b8c86e546e381b980e380de7039a017150b8c8b7702de032ed0b68124208008ffe079383eb8407c1005171e856542b3215640ab4101f437301b940e42041042a70bb7864f238ec0e52073402e2a171916ee0578065da33386234125424841215101e869543400cff847b21ff81f3407ec090b0a5b433e018990b8c872a46e7071e8200223d919f40d270407a1f080fa81216

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19536 23631 == neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 100 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19536 23631 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 63 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 100 ||| neg 103)) (b8 : f 8 = true) (b43 : f 43 = true) (b84 : f 84 = true) (b92 : f 92 = false) (b100 : f 100 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 87, 169, 184, 201, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b43 b84 b92 b100 b103
