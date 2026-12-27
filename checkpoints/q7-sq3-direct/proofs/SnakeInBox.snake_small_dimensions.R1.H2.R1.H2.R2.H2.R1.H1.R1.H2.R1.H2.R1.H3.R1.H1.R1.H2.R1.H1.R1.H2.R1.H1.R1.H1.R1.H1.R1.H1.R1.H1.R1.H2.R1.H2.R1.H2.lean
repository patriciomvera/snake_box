import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738254851))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9329238147))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898509)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 29139004465157) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84122774184073) (.fork (leaf 101715094446217) (leaf 119307280490633)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080595979) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025421))) (.fork (.fork (leaf 51129237069837) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 33538124849165)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64325524299827)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 103915996881045) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 65425170161703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 127008023044231) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668906181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 113813212455051) (.fork (leaf 138430640403999518663131274) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 139639713815582235803861190)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (leaf 44535523123217)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085573325) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 119311307530389) (.fork (leaf 121510330785941) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 134705007239381)) (.fork (leaf 119311307415701) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511432038939215052822) (leaf 122610110881943)))) (.fork (.fork (leaf 135804250415303) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 135804116066455)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426865737)) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212065)))) (.fork (.fork (leaf 123710025179297) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 138005152948451))) (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (leaf 66528440393817))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)) (.fork (leaf 136905775554745) (.fork (leaf 136905641238713) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607277) (leaf 68727732084845)) (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4292877))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4210999) (leaf 4260151))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4227397))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4292957)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4227437)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (leaf 4358523))) (.fork (.fork (leaf 4227453) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (leaf 4440485))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4538829))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14362001419) (leaf 14362435670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (leaf 1794187))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16644137080) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (leaf 1925267))) (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11275624488) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825761358)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 11274772520))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))))) (.fork (.fork (.fork (leaf 113260972589096) (leaf 117659019165736)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 12550766636)) (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 16308863020) (.fork (leaf 12550783022) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 123157382692916) (leaf 15772057652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 16308928564)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825957966) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13826023502) (leaf 14362894422)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 117661166649416)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 16309141582)))) (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff81ffe4aeb27de2db781fcc0fe703fa21fd40fec074403a283af81d7e0eef03bc01ec40f6407c303e201fa00fd33e661ffc4fb327d6214380ea4076d03d481ec99ec83dba1ffc075c03ba83d7c0f8007e967b207ee87ff03ffc95d64f9707f303f9c0fe887f503fb01d100e8a0ebe075f83bbc0ef007b103e181f100fd00fb656410feea7b513e249f228fff03b933e2e7ab43ff81ffe4c1a26fb21f750b533d5a95d605a91dff4aeb021493d6c9ee0cf6367bf873f01ffc4e38457b4f7ea5759d0aa7ae92bac9eec3c01428701ee93e248c1777c54aeb073781ea40f8a07cc5a629d2a87ff83edc1d5e077203d601ef5df343ff81d9c077d07b781f280ff8bc0198354f56421493d6c9c78875c03ba83d7c0f80f0060c22076103bc83d9c0f8cef9a1ffc4f5243bc930683fc43ff895d64f49449b039780e9c076d076f81dd670542e991ffc4c1a26fb23fdc0e90074903b201d940ef807b607b701f200f9207ed03f703fbc9c264e5e42ba0d590864607d447e333c6d09d004e903caa1e350a184c2b4304818100bc087124713a1b201b2e070e071f81ca00db8072603263397c3dc339860ba48ffe0cfd86a2c99884f0b428001430142c050803c6a1e811e9c97401287b3525e1cd3bb409340ba6677ab3be49e0405e045f393bd032741c491c4e871543640365c1b3c0dae036e01b39d57c3ff89cca078d4ba04ec58326238fd0e4686c806cf0363c1b6c06da755f0ffe2769019311c7e87204390a1b200d940d9706c7836d80e0c0724038481ca41c3e1ee1266d83f390afc0a9607ff049e03c5a878d42a085d002ae41268174c8ffe273681e352e804ec52763a2f9c18ee4c9a1f9d0ba6674085e082e923ff80bc205d6454b815710a824eba431e83d390a027ee21ffc0b6e2749232989d280b9e6755a1b200e504e5f10bc01e550f40849e028184c4823b222780dfc0706038682b380afc05ca4f16a11e4123e0709438521b281b2e0daf06d381c080e54047242b63397c117c110e0e1ccc1e1c3d4e88436401c180e48057e065b278b50cd2070949788b9e838401c38162e8b9e42bf219a43782383a174c87124713a1c510d900d97036681c200e1c0e2f071f81ca00db807260707819390c1c8bd6272db3091d7a42e999cca1ac04364038fc0c9c8be7273205e08304cc34838aa36780d9c49e2196c8669995105b9664f20a92024130ce72d415f8f16c1434174c864e432622f9c0bc08bd6024d0501d1b2e0e0e0385139190b7205d14b0023879146c06ca06d340fb823b22db8162ebc3142b6a2c7d0afc8486031d0d39c65b43ff89c6c0764077b81ed80f90f00615ec4e1a270e938809c504e2c2714a14380ea407a978030455075301d55e00c82a6712c14f40ea807a878034aeb254212c240ed207ba7803072d039b01ce5e00c1d340edc077078034aeb049b039780e9c076d076f92c2877fc3ff895d64e07449b039780e9c076d076f83bbd1dee8eff457b4b0aa6fb337e998340fe603fa81d100e8a0ebe075f81de00f6207b203e1cde887ff03fdc0f900fef9be50ffe257581ff598343fba1ffc4de603fa21d100e8a0ebe075f81de00f6207b203e201fa1641411d9174c8ffe260d01d200e92076403b281df00f6c0f6e03e481fb49a0c855a26a4217e40c9205ea064b136e909d004e903caa1e350c0805e043892389d0d900d97037a81c380db807260f7082db818ae0b9e465b233580b8c053c428d048085d323ff89b28078d4302017810e248e27438a282a50d900d970366815d086460708038701b700e4c0e0f07e327b8433f6047647ff02db818ae4cc205cf232d91f9c857e02e302a580900855c42a0811742c642e9912fe4d5802f022f7c0be8049a07ff135d50d689a8b033a83f190d2043231e2a0508d0e1c86c8039203ff818ae0c5e25a5232d90f408a4e02928140c1e6cbc141e9d0ffe062b934c90d20ccc4033a83f190d320d7621918f1502846870e436401c100e484b4a465b2147419ac066405270149415ce8618079b23d39088804b009c105d247ff01c49415286c82191838bc1f8c860e4d459331017be05d666a4831783d04140d01ec17491ffc4d00268430c8c1f8ccd29427486a2c2e804cc4269aa1400142c050802622130d0f4096ba1e9d4d3245b70315e691c1749174c8ffe0316831780bc087a045ef8140d01f43ff80f1a850c05b70315c9a3687124713a1b201b2e070e071f81c9875e42e7a174c862d062b817819a1e0cb6431c819351c7e86c806c7836da684c1c991c9e8d9706cf036580dbc1278766d20a90286cc3187ff01f516ac820a9267e133fd0a7533e2280e8d97037eccfb9b428ba685d3218b4964a17821ffc4c3403c6a13a499d807d45ab2016b4986620a903272126a618c3ff80b524c9d07e73334c0c9c8e3f439021c850d9006ca06cb836d80e480729070f87b8408ec8b6e05cf2170c0b840480465b228dc331c3ff8994e1ee1263403f190aea1a8b2660019351c7e872143640365c0e480e1f998506904acf3c3f85b70315e613411d508ec8ffe031d018f41e9c85011009219e00d0a06890a700566c114e87954224811201e6c84784240812010a4c05c309c402db85cf436d90db886de43640365c1b3c0e3f07138393c985e19360b204c9a424d4c8687ff019391c7e87206619a1b200d940574219181c180e120fc642bf02a5833f61a8b0ba002db8162e85410ab9040042e923ff81ffe4c6807e32f0e00aea0a960cfd86a2c2e800c5e02ae21e810a062012433c01a140d1214e00949a11510ce8881f033a81a400d4604c442f48544a191811d9174ccc331e150501d2846a0a92024019351b2e070e470f21c451b2c06d8036401b281b3c0db6037001ba00e08072406df81bd00df04c4402f0218e40bec1bca065b214f10b72255a7889047645d3218b818ac05ec02f6832d90cd2066a029e250740900851c59880bb0169ba13360b5330ae1c7e9f600e43062d062b944e85d3231dc0c742b0d0bc10ba6424d0681433e41a1d282b0cb642e10b9e823b216e4173c866342e1828dc24041b200d940706038490b387ff92bac96fe897f25f3a2bd80fb40fb703ee03ef80e78073d075781d601dcc07ad03de81ef81f7e850c060b816a497f8cbfe0bf581c90196c99c94ab706390ce4864d85d3218710e348e37438e21b201b2e06cd06db01c480e48072106f787b840bc0864e4326a3158196c866a0f56053c823b23ffc95d605aa25ed92f4908fc08fe039ea3a3c1d2e4b930e99047647ff92bac08f8047d03ac21d8c0ed04b930ed50fff257592f24975487aa03df21f081f2e4b930f9b0ba647ff92bac0bb805de0308819600cb2074603b081f180bb2065503ee23fd90c3cb30123a601430182e071a471ba86d50d900d9704e781c780e423cd74326a13e0320d2bac9716cba447bb21430182e898e95d64b97465701ff90a180c1709c8a38fd0e4286c806cb836d81c3ecc4695d64b92477701e01182e7ec295d64b8d460b8404d0fe482a63f3e942493d90fff03ec81f681f6e07de07df01cf01d5e0ee603d601eb40f7a5a761ffe4aeb257f12dd109d20f1f43c601e281e1e8af602d4bc1885d323ffc95d64b4f4308818480cb0065903a303a3c0ec2076307b381f180ff407dc47fb21e3115ec330102d4908fc0fc4850d25a8a15d433f61a8b0ba012d500fccc74c0c3d0a9602ae21505e1b52bac6d243e9e9690874d03b701dc01ddcf5de78848c570c994b43465703b381ede07ca7aef0fff259e81f681d5e07ac03debd77a57582bd80b544b33422a81cb40ea4075403ae12c283b4d2bac9652853d073781ce40eaa07a903e001f1495da1f3295d64b1503dd01fc9ebbc151496448a9f0ac10b6e02a2817450e1c8e1e470fa1b200d940d9706c781c040dfa4aa90ac94b11423aa23bc0e82f5de9610850e039b03a980f500f5f07b34aed9054859acf8dcf5dd0f8449ec438721c410d9006cd038901c702cd630fa1ffe4aeb02d801d000e840eb703ae81dd80f6007c103f503f581fbc07d943f8a2bd80b5220a90b35a03987ff03ffc0c844ade42d801d080eba07b003f423f580fda8fde1d7087d987ff03ffc95a48e5e03a701db40ee487750777a1de41dee877d75c305d2464f23ff81ffe4abf42ea018440ca20e8e03b001d880ef407b407c703f5c1fde87f907f332ab07dbc1749193c8ffe07ff92a710baa0620032803a580ecc0ecf03bf01ee01f2c0fdf03fd03fdd0fea87de5e008339c15ed2a7608028b6e02a2817450ac0870e421181b20081a86fe041302b382b5416aa36dc3ff81ffe4a90428701cd81d4c07ac47af81ec51ece07b647b7bae187ff03ffc94f6873903aa81ea40f7a87c003e1a1f180f9087ca75c3049a0a03a365c1b2c06fd1b0383ddd10bc4a6f0f0b0ffe07ff929b908aa072d03a903abd0eb80ebe43b081d911d9ceb8641531b6692a84a6642cf11b5d0a0a05aa07ff03ffe52f43ff81ffe49d84280014140a080502252983f9c0fe887f603a201d141d7e077803d901f100fd232911f6d0ffe07ff927a4948807da03ee01f751f7c073c039e83b980f5a07be06739275cb4ec100508ec8ffe251b21028102c047e047f03a3c0e928e970398a2bd819cf1c9a1ffc49d7251723b781ddc0ef603be23bfa0bf43ff8943007fc07b701f240fdc07f803c6a1e811e9c849a1f92b263d0e4887264727a1b201b2e0d9e06d7036580dbd284a174c8ce71faeb2845177c0caf79dd127874914a0c439a81ce00e8207468d8322764306128010cb00659030f23e9d0934423e23a601f8993481f9a93e687aa03e101ef10f3887a2424d0f585280ec9a406cb83dfd0db0cc2620268712436401bd40e1c49ec112fc17e823b216c816cc17360802847647ff03ffc102e040c04578116011ee047c023e81d610ec6076543b41275c19cf1cc692a31b5e1ffc0fff02ba127410eb08ebf457b076587ff03ffc937607da07db21f700fba8fbe039e03b980f5a07be1ab2015e019ce07ce47d7b256093483f5d637f07d887ff10c8c936c8778457b077c87ff1259115ec356403fe01d201edc07c903f701fe01f8c87d464ac01e3509340a1724d2126847e74168035ea8a5e8d530ffe237a0626c74fc498d64a8a14100a0407a047a7222fc11ae047246d721b201b1e12781d23a19c419be32da0ba48ba647ff11aa514bc0a5f0294814b00a0805020d45867ec0f408f4e496c022fc11ae0abe42af278b008e4854c02eb236b91b5e85e115b9217980d9006ca02f02ac3057820de606df825d818fc0795479b281e1145e525a1ffc0fe703fa21fd80e8807b203e201fa40fc2857a03e92ca4509d2050505ff12545e10410a477cc074482f5047647ff03ffc8dd447c403fe01d240eca077c07b701f240fdc07f803fa21f7591fe8a76053b819c419be0cb6439221c991c9c8e4f43640365c0d9a0d9e06d7036f80e00070e06cb0389c1bfe06de248883f39922a857402bc90c8c0fa88fc64c4d81e3509d20bfe16aea6a2c5bac1bb843caa128463c007a04240222fc08d211ca1ffc48cd03c6a13a6486c10051ffc05a0217e07d485b7011d91ffc05ce42e08170c1f8c8ace024023ff847e407d456eb0c7803cad21b44152049a07ff0501d78540d9706cb01b600dfa0e0e038501c300e3248cd03c6a13a4918e85f924672156808da0ba647ff02bf816dc054502e8b233c0f40c8d602d1216400afc12f64db4a17a80c1ac2d742fa023782b0c1ac50d648675033d019d00d680d2640a7050a29874150174d0ffe232c81f510b400fce450b9812827482db80ba2870e470f21b200d940db6037001ba01b7e047647ff084b50b400bfe07e7322750a6a0a6f0507814281e9c87a05e0881e5563c0048042348170c124cc8a61e250fc68200a225c089a040d4266822f808820471420a04d68200a11d91ffc3aaf643e01e552a68952b0f18819e029c00fc64342834d80d4406bc18d3017041e6cc87e02402117408e488d7021083d39081abc11041301e810a30245a08d2331063a30401423b2c7800900846902e1811c9244c84230210016690b38892642c4019aa023411d50ba48ffe07ff815d00af2432303ea23f190b400fce424d02db8900e483b03c6a13a417fc2d5d56eb06a2c0f2a9bb84bc53189809420bce02f4012880cf007a0467f81a140d1206a206b381b080d8a08bf02850538025920472422a2841c11ae087f47a72120c197ecc2208ec8a17237a0626c74fc132505cf217080b860cb64240228dc08ba482c4364482586d7036f80e100472448b22cb8159e16320802847645d32363c1c5c181246d7a1b610d940d9706df81c240e520e1f05cf217080b860cb6424021174122c8acf02200198d0b18840d462f816540b2c17e90bc105f923e7a285c8de8189b23150e9f808ecc7ec46c7a1b201b5c0dbe038401c388b76047245cf211a4165c05c20240216350b188cb6433082b3c48b411d9174c9812493c036bd0db086d95d2381b281b2e06cd06df81b8c0e520e1f06e782e790b8405c3065b21201146e045d048b2f0ec088005e044af017d44c743ff80f1a84e916eb0b5750f2a85e10308238bd0e30c6230e3305d247ff91d681fce07f603a283afc0ef007b203e201fa41f6cc7a142ba02bbc0af407e143e92c62c1e2c84e905ff0b74d60b69a8b05d3830d82f14b290433c01c910d1206c80a70037595f4d1d6d14dc0539053b029dc4b8687244392a1c991c9c8e4f436401b281b2e06cd06cf036b81b7c06e2038001bb81b2c0e27037501b788f0a07d2481746908200a11d90b4007e55e1aac62c1e2c84e905ff0c0f58ed00f274266054d12a561e31033c053800fc28685069b01a880d7831a603cca1399089a0420123804808200a11d963c004804234811c9117c08bf0206af11c084004220844a7788b01329087ff8339c8e8a8658032c83a3c0ec607dc457b018790e34871c436401b36259411d90e34871c6119a1b200d9a05c326b7047647ff91cf50b640b6603ed22bd82c0617360802847647ff91cbd102e040c04578116008f8075843b402bd87aeebfd33f610fff23942397c1dbc0ee6477f02bda0bf43ffc7ed11c967a5e7e7e08ec8fff23872287c0a2207aa03d6a1ee415ec3d77638983d5d0b400f5e424d0285c8de8101344cb060c21b8089784412853a26610fff238521ef91f2eeb821ffe46ee07df05a750ae80af702bc01f391f5e85a003ec2f5dd09340a17237a0404c35248fff04e7813a01e5e9a6f0f250712438aa1b201b3c0dae03671812857b0f5dd82fc8a1779dd0ffe07ff810d80e58072e039a81ce00e78874103a221d180e90874a067382bd841523d77480987becf0fc3ff81ffe46a9421b01cb00e5c0735039c01cf10e82074443a301d210e943c01067382bd88d5c0e76635f81cc10b5420a908099f1b82e9225fc09d20bfe235504a1d0d0686855a31a19d40cf006b4036001a481afc12c9201784c382d40cc144152102e187f092779270ffe07ff905e88868468707f381fd10fec0745075f81de00f6407c403f483ed90fc2c68942bd1082083088724436401c68187e8a765e7f303d60c2213a40e4c8f1646cb8389e32cc1f49652518561ffc0fff232c219b014ec0a7706738337c0ce207fc03a481d940ef80f6e03e481fb80ff007dd47e3232d90e48872647272393d0d900d970366836781b5c070006cb037fc0dbc0ace232d01f518c7e8575027481e350b541a1d42fc8cc8080de3f3a6ac918f685a707a61ffc0fff22cd01ff00e92076503be03db80f9207ee03fc01f751f8cc63c03c6a13a40934463f5ab2016a08090463d456722db82bb01bfa1ffc46150fa90b6e47e5097f02d503ff88b3a07d442ba91855139e04e8029903cd90f2a849a050b918650bf2332007e7318988b689812490bc5bb86d7236bd0db086c803650365c1b6c0dbf070f811d916dc31e00e790b9e8d0290b08343a45a68c291a8c89870c9e47ff013688b8285fa02fe04b610d6886b5435b235b9351686750677019e00cf405320295014b40d1a069e03570347c1a7e06b0036101a740d5a45e407a7227580a463ccb62f421894189e065245b701990196c8a36029e2198d2bfa1bda080092e042782104025243ff88ba207a062ecaf2bc0c540fce42be916d108b420510b090ffe02be02db8173c85be22dea2a580c70164608008c9e427601298145e04ea0985814f1149c0cb6465b819490c6c04fa44fb2107425ac3ff887648532199003f398b68847645b70604908ba0b9e46cb2170cdcec11d908e484744234849e11b1e8d9643640365c1b7c06dc0240214680b7441661b5c86d9436401b341b1e0dcf093c01329876e13266ac820a92169c2dc87ff915840fb407dc07df01cf40eb00ee603d681ef81f5ec57f42fc916050ab412d84a5026a2d139e04e80797a1e490b54049a050b9a6f87ff85bcc3e743ffc8af817330f9d0fff02ad1130d0aea09cf0274013a40a640f2f43c923c3d664007d842d201268142e1a6f4809a1c491c4e871543640365c1b3c0dae036e01b3a037c11d9174c8af622499133912fe454042ee817780cb00659074781d8c0fc4861e438d21c710d9006cd06c7836d80e201ee1223e83e9d866c857502990cc800fcc85a42119add782e8c2e998a328bbe05df832b8195e0e9703b403f1d8a6a860c434f07d66261a15d40a64332007e7a2d380802c1eb46cb836580db0049a050b849e011cebc35423a223581b6c86dd4206a1b200d9a0416020c01c001bfe6a9a080284766288a205c0818047c023e90f5d052d14290cb4074303e10fd210b543d1088bf45064306082951cdd11da8a02c4c344e7813a00a6313fe1cee0f576607047642d511351143e05100288839b81dbc07aa03d7289790f228f2e4809a15d40e248e264713a1b200d940d9706eb01bd40e00070e0377037f809b089ae484622b38087804c6026284a0d09c68b970222015a508a285410342a48e855f410053f60b3034205020587aca404e8980855a22611130d09d20f1e039881e100f1407501993417e9fe9416c83c6213a619b5128889608658032c83a3c0ec6061e43c621c690e3884e9036401b34866e0db603883311a2558f5dd0fa2849a02d737708200a11d9102e040c04578116408f8047d21eb0eae85d32188c0c480cae065783a5c0ed007d645b7016a025ec85450f70a2c5d80dc36da174c85f92240a2ef8177e0656065703a5c0ed00fc75ebba86a125b09a8b461fa1c690d900d8f867b4454623da3a3c0ec70de60b5010af71cf44666238882951cdc0ea7076f01ea844ec853a02d44371823b216c816cc074303af03bb80f842276429d02e7d0b510dc288bc20a543a181d780f843f4842d5014e89cd411d9143e0511073703a9c1dbc07aa03d723d5d44bc6a328896134322269113917fc0f57414b0784414b0fa745ff078c82ad1110d1d1e0763061ba87440e3885a8352f4441621d078aa21fa1ea908cc82951cdc0ea7076f016a10f4c13a425c686b6433c01a2429c086b60802847647ff03ffc0adc44074205020580872043a043b021dc08fc08fe039ea1d151d1e0749474b90c8c19ce440b0398a13a488348bfe86e9403d05b7110310ab405a81b032151484de053802b5239990e0684d846cf06eca19f8e77a204218080c18cdb2406c6df61ffc0fff21f701f681f6c87dc03eea3ef80eb00ee603d681ef80af00ce70b4ea16a01ffe07ce61f925281142efd361ffe433f42748f350787c100508ec8ffe219190f45102e040c04578116408f8047d075fa1d8c0eca8768067390f581d5cbc40219fa13a4414a8750610b901382d406da5407287084af8902e87ff10f190f5407c203e223e3c0f928f970673816a86602f07e1ffc43bd476f03bb80ef08ef603be23bf819cecc0e1ffc433461d881ff01edc07ee8671040145d32253c129c19740bc1424583cd0476467390e290b640b6602da019680fd807f0047b10e410ab4439221cd03c99873e078a430624bfa137ad380807a879842fca238910ca40b90e2486c8038001c380ad28abf0b9b04e91999878a83e8b0e2c867e84e91e68878a88539343823b30dad143e051103da81ee40b54437207abb0ddc86f8897f05ff0ff4a02541e1186f085f9050ba2769fe9402182748897966681e120bf241d625c7319043d3133043872387d0d900d97038941e9823b22e998670865602ed10cf8868689cf0274013a41e6e8796478f218790e348e36438e308f90d9006ca0366836d80dda06fa0382036fc0e020def038807b840b500a1705a70f37d0a34048042e284229089a11644091434050d3a1831ebbc1f597fa502a20bf30cea142e149c493c1aee82d5108f861f416aa190416a01f4ebfd283ef0ffe07f381fd10fec07b203f49086d0bf240a952e1b085c5114101303e923c5909d23fd281d10ffe057702bbc3fa43ff8845842432175229d814ee42f646738337c0ce20fce465b21c910e4c8e4f43640365c1b3c0dae06fb81c201b2c0e0e071381b780afc42ff216081f5185f48ffe05ff068743c6c17e485f4840158c7b0b51d57c3ff8848a84e91e70078d87ff01fd10fcac2e752e1a17e4842e288a080981f491e2c84e97fa50ffe2172902a43fa4c16d09d3087e1ffc40481a66082a466040fce6169213a485b21e3683d28d97036e1f5d824d0285df92c10052700b804445f15c19c340ba6a15d812681ffc14074a11a365c1b2c06fd070701c280afc42c103ea3091517fc078d450b93258200ae44136d2854504138bcd42b042e991ffc05f91f6b909150ab4049a1e150501d28468d970387238791b2c06e4036401b281b6c06e8038201c901b7e072921510e1a03c6c3ff812fe425e213781e5585040f36426690a40196c86641f7c013110986b2f74b8a2538122c21ada0802847645d3216e4146c3c3b1587213610bc0c24a0417017d00900c0fc081b428042dcc27685d3232d90cc80a4e1f7c0f10909868be704af8b59c2f0411d9174c8a361e1d81781849405f55a250400423aa3ff81ffe15344a95819e029c006850356015d8114e8454421f021f80808844508f1047645d3232791ffc05c502e201201196c8a3702dd032dc787605e045ef909280f2a953459f7a19e00c6a931e08840916426ca198d40787bf61ffc3fd20fa90ffe03fc23f9d19ce061e423b21c690e38c233436401b340b8a0db60388012013dc24d620e34871c436401b341b6c07100f7085d087ff01640842084e9211221fe11fce8ce77ff30ffe210f81fd10f1a85c183d9417e078b3085c2026061d438d21b200e4906120e248e2743640365c0e34072612e1861e87ff1081d0b820fe703fa2c16d0bf2417b60c3902e85d323ff883e8861203fc23f9d19ce41f642fc907dd153c05714382244e90d90092f2961416c1f4f0c3750e8bfd4a0f2307b982fc305b42fc818320bdc3ff80fe8c0f081e906dc0f70b76386cb01bf4215ee4421ffc416c0fa90ffe20c681fd10f1ac1cf20e922a7883b48cdf03389f95a0ec07e44a03c7b853f2636da0d6c86780344853810cfc3ff80fa88bfe82d90ba660d522eb80bd40bd6207810120829c0c1f454f10684080284764a11a501d0e1c8e1e46cb81b200d940d96037e81c281b6c06e006d30158516dc40fb42b6b0119088204420206a120108420420829940f005d3282a4829c05e0430822a9c17ce41a048969ee18200a11d92846940743872365c0d900d960386036d80e08059c4573a123808480b6e02a28120123221036174cc18320bf03c594d7605e04713a365c0e4c25c365d3417f42fc8c16d19ce80e682fa8ce76605305b4607105b03e943ff81ffe04291df303f9c0fe887f603a283afc0ef007b203e201fa462163eda174c8ffe07ff900b081d007fc03a481d940ef80f6e03e481fb80ff007f443eea3f391f8c8aee02e08169081e040481054903d00f1ac03d20a5b0538183e8bae0c210e2f4f84bc588527892685d323ff816dc05cd4387238790d9006ca06c7836d80e080e2e039201c240e52411a02f022f7c154e412703cab04a4196c8a360331a18940c6207a0594d08248098884c3432424bf0bb4c19900c7c94a61ffc34e019f7acfb52d6e0f36463389a040bf084c4425e05abd4a343d3a0802847647ff02a3c820807955a70054d12a5634d1033c053800f408682031902c7d08c20462024021035122e083669d10401423b215b5088204420206a12010aa8089715cf040145d322a3c0bd4056d458fa1059a67c1268142e1423603a9407853b8337c0ce20cb6439221b200e1c0b6e0b9d0ba647ff902d514dc0539053b0337819ce067007f381fd80e8a0ebf03bc01ec80f8807e907db21f8560b68cb6457781c910e4a872647272393d0d9006ca06cb81b341b3c0dd6037881bb81b2c0e27037501b7820260f16535d8a0912bea8bd702f50bf2c0986b29a079f222fc4f7c3ffc81500fe703fb01d141d7e077803d901fa41f6c87e1457785809974c11d9174c8fff2044a16c816cc05b4077701f080fd807f003ed21f910fc08af602d2017350e1c8e1e438821b200d9406cd038201c480e02071c0b5d817810ad28bd6187f0ba647ff901b5177c0bbf032b032bc1d2e076807df23f3d1f8e8af602e08f5dd0b48049a050b817416ec6870e46cb81b201b2c06d806db049e1e1ac1b203844100508ec8ba647ff90058809688170206022bc08b00459023e01d610ec60759475b22bd80b82337f45b7016900b9a870e470f21b200d940e16038901c240b348b3642c6a17d80bd417827fba8af61ffcbd77838024b1997fc2db80b4805cd4387238790d9006ca039201ca5994417490ce88cef467b219d40cf00cf7034801af40d840d6f0261a4b24191e864842f9082882eb417490aea1a8b0cfd878b0157c85d655b922f3c0ce8b2ef19df047647ff9005916cc0eee03e101fb011ec07da43f022bd89004100508ec8fff20032205c0818047c03ac21d8c0eb28eb6457b016a80b820b6e1e8520a58200a2e997fba8af61ffc8ffcd0a7c0a7e053f83dfd1efc85c105b73341832c83a3c0fcc87e2430f217059bb411d90b543feb476f011e81ebc87ae42e092008200a2e99414ab30346078180808140e7f439f217810b820b6e0389248402e6c3ffc0fb80ee603d681ef80fb08faf42d2015e0b4ec6b5038e4285dea2c3ff81ffe05901f6b8b1c835ea3fc843ac23afd7f381d961ffc0fff1fdda1ea80f7c87c203e223e3c0f928f9707bf22bbc19cef56608008ffe07ff8fe841fce07f443fb01d140ef007b203f483ed90fc28aef18c583c597dca26bb1f3e0a3a57df0054d06370130d0988b4ea408f0ffe07ff8fe6d0f5a8f6e4673bd739f9a2339c7eb63f5d5f728f9f07df004c342622127478263f691fc621958195cf5de1ffe3f8703ed01f701dcc5f8a174c8af61fbf0fd9d7aee8a6f061301e5134e2187a08ec8ba642d902d980b6807e0424d02e7d6660870e470f2387d0d9006ca06cb81c100e0207190b15815a517ac307a1ffe3d760e7b0ba647ff8f5dd175e05d903ee22bd80c3ca27659a88e3783c601e29ebbc11d91ffe3f52447f01cf51d1e0e97039f22bd9a624285c1ffe3f4d47df22bd9e7743ffc7e903f43477323bd9d7043ffc0fd807da457b0f44113b43ffc7e7c07dc07d7a15e0b5ec2bd80c3c849a038d238dd0d900d9706c7836d80db0f7aa1ffc0fff03fe01d240ef807ee03fc01f751f8cbf1e057701e3509340a171f8f816a8280e8d9706cb01b6024f0e01219bef7d608008c9e5f728f9f07d9a3ef80261a131178263ef9435a21ad50d6c86750677019e00d06068d035081af41a3e06c2096481949738e0c8f5a428192118dc0c4f032f0129514ce8402040f025b909b811420934fbda0d20a07a7d2305d247ff0130d098897141e0985da41e6c879543d021428145e3ee2429183d39414620b60bad14e04e7c231b93d7c14f10dea86f6436401b281b1e0db60370037781b7e06f27d2906744677a33d90cea0678067b81af40d840d6f0964b95d8336029b80a720a76053b8337c0ce20cb6439221c950e4c8e4f436401b281b2e0d9e06d7036f80de2070803708379c1b2c0ddf070701b780afc3e910261a131112be3ea4433a233bd19ec8675033c033dc0d7a06c206b7b95d87ff0fa510d688675035e81921191eb9c703128319c1e9c85aa05b70eabd0b1a846e13ff0ffe0b8a0fa3079b434992d5e867a0637035fc647c11d91ffc04c342622f04c093a176903caa1e817c6a048042e281134124cbe341ce11160823b23ff81ffe06640336818d424c034631a750323d0d7a86be46bf235fd0cea0cee033c019e80ce806800687834dc1abe06b406bb01b180d1c06a206930f3350ae83de94537014e414ec0a771f058f8c40ff8074903b283db80fdc07f803fa21f750f1a8fc643388130d09888cb65e0985c502ed207244392a393d0f2abcff079b21e810d9006ca06cf03d391b7c06e1036f0f8d0090085ba292105c50226811a049343ffc19ce067007f381fd80e8a0ebf03bc01ec80f8807e907db21f8560b68f16465b2130d0988a6bb039221c950e4c8e4e4727a257c2e2815f5436401b281b2e06cd06cf01e651bac06ee06cb01ba80dbcb59e1ffe3dff467383f9c0fec0745075f81de00f6407c403f48c6087db43ff80ff8074903b281df01edc07c903f701fe00fe88671065b21c910e4c8e4f43640365c1b3c0dae06cb01b7824f0eabe08ec8ffe1eb90f78511fe07b243da8f5dc7b743ff81ffe3dd503ed03ed90fb807dd47df01d601dcc07be0bf10f0f820023ff87aec3dbe07f381fd10fec0ebf03bc01f100fd2305b478b29aec2bea84c342622a3a50bc23c130bb4815342e2a12961ffc3dba1ebe81ff1ecfc2e991ffc0c26032c01d8c0ff0878c430f2130d0988871a471b21c7109343c130b8a05da40d9006ca036681e5179fe0f3f46db0375c1bde20880f4d047647ff0f5f40eca07ee03c6a3f19098684c4424d0f04c093a17140bb481e5579fe0f3643d023d390a46050a1044a4e200dea86f6436401b281b6c072406eb832d90b720b9f53a41cc49ebba11d90b640b66024d0580c5cfc1269e49c3ff80e8a8749424d3c5a823b23ff81ffe3d611eaba11f811fc073d43a2a3a3c0e928e9719cb073e838922db80d90070066590fff03ab01ea80f7c87c203e223e3c1f2e05aa024d3c1f850b8100508ec8ffe07ff8f50d102e08af022c011f008fa0758475fa1d8c0eca876802d50829509343c5920270ffe07ff8f4e41fce07f443fb01de00f6407e918c58fb687ff03ffc7a5a8ede03d6a1ed41edc87b9113b216a82026849a786f0ffe07ff8f4980fb407dc03eea3ef9e6c4f3b8174cbd09513b2f4410bbc0658030f21c691c6e871c424d01b201b2e06cd06c781b581b6c06d806f781c4024f0e65208ecb30342d5016c816cc0eee199e85cd87ff01df00fdc07f807e3212680b5414234a03af394387411d5147e0a675e7a811e1627e048302750114124c413ea0ba48ffe02e0011900cd08b2642f8061a85d322efc195c049a02d502db80ba2870e470fa1b201b2e0d8f06db01b6024f0eaba08ec853c4293012010b74044208a405d1877316bd83cd21e990a46f2e21ffe3cd103ed16bd823b2cc0d16cc33330fc1045455e608a787ff01d940ef807f4479b21e551e9c87a0424d025bc094c2089437aa37b90d900d9706c78373824f0263a174c8c26030f21e690f4c871a44b781b200dda139208008ffe02ba82a58664092d842fd01ad10d6a86b646b7a19d419dc0678067b81a901aac0d770354033d8156e9f7902a101011111c0ade456fa2df830cc3ffc78b407d907db81f781f7c073c039e81d601dcc07ad03df03c3d09d205aa07ff85a750ae80af702bc01f391f5e9a8b0cfd85d00324e191f47dfa14000a02050303d221e7934be966b43892389d0e2886c806cb81b341b5c06f50384038fc0e4c0e0f1e30015f80fb08a9656ed063d046b8f15508e4862c04f39288857b3c3a9ca30472823b238bd78a21c660a1a193208ec8e3f4390a1b201b2e0db6070f817410ba285c526e305750d45878c96aec1005174c8414784704805986a43e865b2171090b417e5052c1a410d248675033c19f682dc914682d53c2284b385d6859f20458a02871285b732f88200a11d908e8b0a811cf05d14387238790d9006ca037f01c050bcc37591bae86c80365036d80e480e1e20150bd7095d0b6e0b0185d18f161d098200a2e990a7c0a7e053f81ce878143dfa0ea00f1e03c201cc5981412c0261c10012a58d1222a561534592e2289829c00678028f2f378a11a1c391c3c86c8036501c100e4807011cfa907587ff03ffc08523be6430883a380ec4077a03da03e381fae0fef43fc83edd19ce0af6024d0efa41e2ea4c0042f082a41f4c902e3ea912f84809a16a8815ce1847288395c1d763be1857b1f8b87ff03ffc08da049a1de8219680e860eee03e101fb00fdc87f003ed21e2919ce0af6050ba4b987ff0eef077988ce777850fff1de481cf5ddec3ff877888f6e43c222bd9dd5c3ff877820749777b0af61ddea3a3c1d2e7dfa0b54eece1ffc0fff03d501ef91f1e07c947cb82bd819ce7e2e1ffc0fff1dd521eb51edc8784457b0339c142e898e1ffc0fff1dd0a3b991dec077c477f02bd819ce7dfa1ffc0fff1db881f640fb807dd47df01cf00f9c8f0f46738b1c9142e1325033b233bd2b2a8cee033c015e01a2e068907d7a538077068db6436e21b201b2e0d9632e73b7f43640363c3030eaba08ec8dae037301bd411ce847442652118c76900b9e448784119123c1b820a790ffe1d848eda119ce0671066f81ff00ff01aba0f1b0ffe1d8903fdc0ff8074803f681fe00fa8878d56392ec0810ac042c033a219d919de86750677019e00d4606a4035e834381a2e0689036105380767a8d8f4364036b80e1cea7608ea847642df0247c378a0480429e212040a3a04784224048d87ff0ec510ae80aee07e32ec9c0ffa8b6e1d57236b90db086da43640365c1b3c0724070f81c8c173c864d4327219a49c943ff8257012c91d57236b90db286c8036681c901b9e3b190d9083f3916dce9e21ffc0504028101e8125823d3a280e8d9776150af60a5984cc40f1814075d810365c1b2c06d8755d0ffe053b0285c1e3c078c03c6a2bd8fbf43ff81b6c86dc43640365c0e340d961d780ebd9142e078d457b15d987ff0ebcdd76c18e865b42bd861bc32d90cd219361ffc0a760673865cc3c6c3ff81ffe05f91d6f83c781e1e878c03c501e100e62078d467382bd9981c3ff81ffe3a3607fb81ff00e90074903be03db80f9207ed03f701fe00fba87d442170215808582c72433a219d919de849a050b819d419dc0678035181a900d7a0d0e068b81a240d8414e01d56219c419be0cb6439221c991c9e86c806cb836781b5c0d96036f016a80802933c08ed0ba647ff0ea5c0ffa8604030482d780bc087124713a1b201b2e0dae038701b7011ce8474423b22db808ba12f9173d0401423b24b2475163a8d02d50501d1b2e0d96036c133c86db21b21cbfc3ff80ae80aee07e3216a8749807a0428206c841f9c8b6e0c4d8e9e11b6c86dc43640365c1b5c0d9660b90475423b2327974c686d85d300365c119c0e1f05cf216f80b8405c3065b21201196e04810329211e108900522091b04764473ad33423a411d91b5e86d843650365c1b7e0709070f82e790b8405c3065b21201196e0a37022e824594ae88acf03128b1f9d23a36d90d900dae296312c508ed05aa045f82db808e88dae46d7a1b610d9006ca06cb81c900e520dee070f82e7972c23188196d0fff067381808181e0c171cfea15d015ec057803ec81f680fb807de07df01cf00e7a0ee603d681ef80f9c8fbf47d7a404d08582c7243892389d0e2a86744677a1b201b2e0d9e024d0285c0cea067806d701b980dea06dc036701a8c0d4806bd036104b2474028504028101e790f48b9b4737f0fff0d9081f610b54605a08028ba647ff8e7c90a7c0a7f03df21269cfa416e42b4c2db80b54cbe2174c8fff1cd50e625177e0620031181890195c0caf03a503a5c1fbc0fbe43eb21ff958e486744677a1268142e0675033c01af40d8412c902d50e700738a07a1428202db80ba2870e470fa1b201b2e0d8f036c0604862740fcf47a7a16800c70323e16dc08bf0979858d8200abc7423b450146db4100508ec8470422e011780900840d4292012e82472b2ed0a790401423b211a008d404804206a14600950053c44fb898e85d323ffc0bbc0658032c83a3c0fb8861e438d238dd0e3886c806cb81b3409340a1706c781b581b6c06d806f781c400b54047642e8211d111ceb13a0de28247c6282046c5138053c8200a2e991ffe397d420501cf50bc087124364012680e1c05aa26610fff1cbb01f681dcc07ad050b816a8b184e5b91dbc0eee19bf212681b9c8d9702d5140785d3217810e2486c8037a81c3872cc0a1772c7047642d902d988f7c897c0b5482a608ec85c6066b0ccb42404d3b0647c100508ec8ffe07ff8205c081808af022c011f008fa075843b181d950ed00750467382bd83f18849a050b8404d08e0871243640dae82ad0d5900b500ba647ff03ffc716a3924453b0339c0ce20cdf03fe01d240eca077c07b701f240fdc07f803eea1e35196c8724439321b201b2e06e606fb836581c4e386837150ba647ff03ffc717a390f03fe01d240ef80f6e03e481fb80ff007dd43c6a82a4280e8d9706cb01bf470d036b5174d0fff1c7c8e41c0fb80fbe03d683c3d0c1856de71e48e6e076f01ea80f6a07b903c221830254a86c806c781c48717e940e0dfb047642d903bb80f8407ec03f804cf43c542e9970ca38ea47c783e5c176c1f685054903e85d32e39c6eeae322174c85de061302ebc0f18860c030f24aa0254a8e36471ba1c7143fc86c803650365c0d9a0a6f02848363c0dc60dd7037e81c4035e6056442e8a1321151c0568026c095e85d3282a4280e8d9706cb01bf4717e8bb7081f1f8b85d3240b9b5ac100508ec8ffe0457811600eca875043061f81823b23ff81ffe0a77029d0e29d08f8047d03ac21d8c0eca876803a821830fc5c2e991ffc0fff1c4781f680fb807dd47df01cf41dcc07ad03df03c3d2bbe9630036e242b535e812a306cb87e100ac884ca4713a20b87ff0e2190f5407c207c781f251f2e078643061f6887ff0e1dc710407ee70e704765c3fa23f9c32c11d970cc85b205b303bb80f1485cd430621bc87ff03db90f08860c44c70ba647ff0e1980ff8074903be01fe00f1a9ee150548870d0c1406050bc13301474783a5c0e62860c3efd097f027482178085a371b0a47219d10cec8cef467b219d419dc0678067b81a400d4206b1035e834fc0d1206c206b78dfe009340ffe07ff8e0d914ec0ce703388337c0ff8074903b281df01edc07c903f701fe00fba87d4465b215e5afac3ff81ffe37f903eb01f510faa07d0075703e9c1eae07bc03e7239dc0fa20771057b0dc2129c0140746cb836580db00e0e03850e0706d8e3eba0ba48ba64321014142592303f1c022283c0a141f7a43d1a1e756e9030c342d1218940c52059005b7017590afc0bdf058ba2f58afac100508ec84744473a2db8117c045d02e8a10350e1c88cf496f35646fed059e0f7d370887ff03ffc6fa40ff703fe01d240eca077c07b701f240fda07ee03fc01f756e1094e010548501d1b2e0d96036c01bf41c1c2fac42fc8df510a0a12c9185523ff8141e050a07a72dcc43d043ff86d6c1ff61ffe378803ec81f680fb807de07df01cf40eb00ee603d681ef86e1094e01be10dad87dfc11d90a0a12c9181f8de7c0b44b7ae0ab9240b90e248e2743640365c1b5c070e036e011d111ce85d0422e92f982e9232791ffe0a0f028501e910f3c86381861a313c0c52065242eb228fc12cec1061ffe0b3f03ec2de5d141e050a03d22dd203cf411d92ae4902e43892389d0d900d9706d701c380db804744473a174508d2090f208d0401423b2dddd102e040c0457811600ec607680238a36b90db086c806cb81c481c6e102e186f0ba65bba2188da9f4ddc06ed48e6e05b73615823b216c80e860eee03e101fb1b07c2e996e5685051baea184816dc054565f10476436e0387c0ba285d042dd1cf28200a2e996c0c20a90a03a365c0db006fd07070dc803efc85f9081721dd80efc37084a7004b246e6a04745ba388e7831530c3823b22bf816dc045d045f816890ba28ed742c801c390afc06c8097b236d80c4a04805861811a03b64283c0a14076c476bac30d0c4a062a02d1216400afc4bda6e5037275b5b074c9b5b0ff68200a2e994152140746cb81bf46e3c853e053f05618fbf230580f0040ba1ffc0fff021b01cb00e5c0735039c01cf10e82074603a421d2849840e7642bc8339c0934102b081712a487ff03ffc291c86744677a33d90cea0678067b81af40d1206c206b78db310a00050502808140c3a1c049a1b6f0db7c0fac07d447d723ab81f4e0f5703de01f391cee07d103b881e8d0f3a8af608158501d2cd60d97039099a79ab236db87ff0339819ce1ff61ffc0fff1b5b03fd80ffa87cd03b503efd0ffc07f207bb01d300f00102b081714ee82d50d9b06cb48ce6024d03ff81ffe36b603eb01f511d5c0fa707ab81ef00f9c8e7703e881dc415ec050d0815859aca27cd591b59c15913744846a1ffc0fff02868daac6d0607dd47df03058ad04100508ec8ffe04578116008f8047d03b181d950ed00474490a230581b5c86d8436d21b201b2e0d9e03920387c0e4605d14326a4fc03274da3d182c14102ae50ba647ff01ff00ef80f6e03e481fb80ff0215348158180c0c10178208028ba647ff02db80a8a360602e8a1c391c3e86c806cb8363c0db006fd023a2239d24508564445f0213c14fc0c1603be040d82e9232791ffc0fff1b24218800c420622076781ee01fbe07fa07fba1f79191c8ce7057b017e4fb643ff81ffe0ff603fea1f340ed40fbf43ff01fc81eec074c03c003eb919ce0af6024d040ac205c7db2607e12c90647a192118ce06251a760100508ec8ffe07ff812686b44856e1ae5ad4016ac8353e1ab9011d91ffc0fff1b0f01f680fb807dd439e83b980f5a07be06738d8880ba285d045b7816e00b8605c2266d070e436401c48205c56de08ec8ffe05b7015146c0c36151affa2d9c6a701fba1ffc0ede03d501ed41edc8ce702e8a1c391c3e86c806cb8363c0e2406fd08172fac8200a11d91ffc0439043b81d2519ce4d2a1ffc35ee453b0339c0ce20cdf03be01f240ff00cb6439221c990d900d9706d7037dc1b2cc2aa08028475423b22e990ba292f64387238791c3e8540036401b281b2e0d8f06db01c240db006fd058fa1585117c045d045f82cbc0aa404804473a1035122e0a0f076ba11e10ed88a2706379d3487ff03ffc0fac07d447cfa3ab81f4e0f5703de01f391cee07d103b88339c15ec20a90a03a2db80ba28d970387238791b2c06d8038601b200d9406fe038082b380ad2840145d321520151e040d42f0223580aac047145878b378200a3ff81ffe357a03eb01f511f3e8eae07d383d5c0f7807ce473b81f440ee20f9e467382bd82846940745b701c391b2e06c806cb01b600e14070c06db0d604163e847142a4180d8200a11d9117c045d0206a1201119ec61a0802847647ff03ffc6a00b5641a9f0d5bd08b207585a9c076587ff0d59d16dc05451aa92339c1edc07ee6aab0fff03ed01eb5ab043ff81ffe0af702bc87dd8200a11d91ffe353e1aaaa339c6aac8439043b84d2839ecd4dda96c3ff80e9207f86a5b040145d324bd90ba285400387238791c3e86c803650365c1b1e0709037e82c7d0ac288be054f015480e7cd406174c8ffe07ff818900ff88fbe467392f685d323ff80c2407f843f12339c153c05c102e82484199f43ff81ffe351c03eea3b980f7c0faf467382a780b8205d043872387d0d900d970389040b92d5c3ff816dc05451a87a339c0ce20cdf07e3232d9153c072442b0a1b206fbc1005174c9407497b2365c0a800d96037e81c280ac28b1f454f01548117c0ee7081b0ffe07ff83ad81f9c87d843f303f3c1efe0e7f03ba03d780fc80ce7057b015142056140748170365c0dfa15920ba4b485202906a4517c06a682251209823b21c911c9e86c806cf01c380dbc73162a561bbc4a7022428200a2e990dc006e5037681c10242c8926484522b9d109e0bee5099049e194d04c4823b22279983411a49c4c1bb50ddc86c8036501c381b6e1ee128470c1766ff064219be216f80b8a05c102e20ce10672c33721a5aa17e417fc337b474f81cc095c410010ba4b4814214810b010ac085e074f81cc00f12b37f42022126868b60674433b233bd0cf28cf6460f219d419dc0678033d033dc17be06bd035801b080d5a0d6f0964817593af8078242850d21c0c88862802be016490b5408bf02318501d2422239a193c8635681d0c9e4647a19210c6acc4e080084755a138d175080608ee0398239f909d205051a3a0d120686c1cca18dc054d1a3184a1d092c0a660647a1af51afe8675033d01a181abe0d2605932488912ce119a0d068685433a819e00d800d7e2d71337f59bab3f9823b22e9917ac05ea030f21c691c6cb305436401b28172c0db6039201c040e52056d4240232d90910198e08008475464f2cfbd2a10b3ed431a819e02d5e06980361013110ca4a681428b0197410dc0438134d0476430f21c691c6cb305436401b280b980b9606db036fc0e0204804221014688a44100108ea8476422b022b81d3e875a42748141468168c6e031a85abc0988849d1a0201d450c3c871a471b21b200d940db606eb89d20240419490b540cb7283d059246afa1ac10cea0cee035e81b04b5c432792a10b3ef433c018d40d840652465b832d9093405aa26f133eb065b21c911c9e86c806cf01c380dbc1ee102d514238b5b878bca8445adc2d44542208028475423b22e99196e05b9030f21c691c6c871c5982a1b200d9406cd02e60363c1b6c06e8037681c481b7e0701039481c4009009cc8024088e3c0cc691460206a18940bc09148441b02f7c0bea043c0221013304ab21af719d9a141424a0a66a033c0538008f086850361011412592088f032425adc3c8411d5193c878943c0ace8914be053019a4811e1111e04504341a1a150cea06780360035f99a1411d5193ca0760a70011e1111e04504341a82010cea0635036006528200a11d9086c043a043b81cb466feb389436501c040e4a0cb642dcb32c85d3237d80e0a204f42fa05729981a10d80e5a337f4301336c8fc620a58200acdbc5d34cde503643a7c0e60829666d48566030f22db999dc2e990bb00bb7183d071946cb838dc30f424dc09380a17131d04014205107099b3a412920041c1266c2061e438d2cced0d9005b9241d0ca61981218790e34871c599da1b200d9a05ba06db01c100e20334f42b8a89a40b28485a1b2e0719183d047646db01be80e0804804b15a274864f2343d1a2c8675067b81af40d8613320c89333e436401c002b4c1c102b8c404d2be21c3a0e34871c436401b341b6c07100f708b9f93679013823b23bb811ec480244ec8c3f429d107a828c053c8200a11d90872087715af0cb6451b066383c4215d466248532052f081510ba48c9e454b0157940b606a44647a19210cea0c6e031a81ad00d80c2020c4c194a3c5873723dc24cc208ec848e044b92268200a11d9471e048646a908d7378f180c0b5fa57482430443838d27c24808c16a8660090743dc310110c3d07004380a1b200d940db6070f07b84805448902e8c10012e2884b1035a210110cea081e03419498833a819e18c54100513cc04a8099b847087f301fd40e880ebe077781ec40f8607c403f40b2081fdcb10b18c70ca406524305b42fc8c62c1e2cb2ce42e9215e815de2dd343e921f85174e74260ba4a6bb1474a2e9c6322907405d3215683c5815f543f0a2f5c0bd40476430f21c691c6c86c803650363c0dd006ed06eb81ca46556851d029a090f0090085bc13a40198c1e4e8cb6579a24c897e58130d0d208d26594d019d40cf40f3e4360035fc631212c9065b2323d18ce0c6e167412168348234990cea067a035a01b001afe12c95ea904e918c58f1682cf0c9190a74328b4274afb8982da17e45f70897f194201f490af4c6420ab405a003f2a283c0a1407a5479f2c93064f20799483a327497b8212c029c084c34a628d0f823b22e9909b4325c0793a18790e348e36436401b280dc006ed070b036fc1bae31dc18f0057d5090085f502fa02f9c21128491244f04754a9a254ac093c0a26033c053800d2a0698035101b08132e12c902682299d10fc4c320ae80aef16e9a1f8509421a8b3771047642e922e991ffe2f1b42fc8c6081e2c84e9190da15d00af40aef16e9a1f490fc28ba702f086a2c3c62178a4ddc257d50cf004a202fa833fc0d0a06890a700afa508a888a746eb221fd088804490364012040f328db60376842242404100508ecb19142ad016800fca861e438d238d91c6e871c436401b281b2e06cd06c7836d80dc006e8037681c101b7e06e306eb81c040e120729036c037bc4a2c31d00793ac7800900846902392239d117c08bf0206a10800844108903cca133463ce15f5425702f7c4e828512029a1c1485d32178417ae2d5d13a0a1f850a68bbce08ba05bc02210146848b411d9174c85e105eb8b5744e9007e14240211a4089a0b8f029309268200a11d9174c84ce0f18854d12a5604cc03f0a19e029c00685069b01a880d7831a603ccac6b50bd40bd618d9222f808ba040d4240223580aa8089605c789568493411d908e48b1f4234816f024042e992bea8bdf02fa813910a3a053448d504004200a17495e68aa7845d3824fc0d20869152eb819d419dc0674033e01011081c043e02a181035082488d657fd07d25367902e89bc840182800141463043c5a142ec60a0d7a5a8616ee0631028c866382aa02e3c0b3885860b3b3120189a217e42026860c0389238991c4e871543e921b200d940d9706cf0367c1b5c071a037701b700e4c06ce128b0970c60fc1278030f215d015de07e158ab0239d08e0ab7e44e781e65117c0401423b210350970045d024021498112c273a0802b143023a2adf909d005320793ac518081a846a046b01e950fca8638054b0816c647c253808820548083504014d48a11d9119e4e2608ea8c8f57ae21af5144e4516080284764473a11d108d40468614d0ba6582dabc6d139e04e812e1a1e651e4e8724439326595563206c806cb8253c0dcc0d9602f0249e0097213260a04050403d2a3cf962302f1b5875268212e1c404d0e248e27438aa1b201b2e0d9e06cf836b80db806ce128b049e187ac10a461ce85000282814080a080f1643d2a3cf961d4901343892389d0e2a86c806cb836781b3e0dae036e01b384a2c0401423b222fc08e0846a023401035090084a802a40110020d4bc6d258292c74b87305a42fc8c1f06176afb842e92327909d2148e433a233bd19ec8675033c033dc141e050a034801a840d7a06890361035bc0f4a8f3e4a7004b24618686290627817590ca48967051f8130509dc299e0ba4864552ba231bc0a2805d64bd401284260cc2841e2c885e03e9240b90e248e27438aa1b201b2e0d9e05ab836b81bee06dc03670945811ceb0a408e908d6023481035116e120208029228445f12d582e9232792026860c03892389d0e2a87d243640365c1b3c2c7246d701b700d9c06744677a33d94a2c0675033c033dc0d7a06c206b784b2460fc06484647ac1700fca86350637019490c4c175a0b3c05a0356f057402bd02bbc0fa487e1442f010b058e48f16433a233bd20268a17033a819e00e248e27438aa1a8c0d4806bd036101b201b2e0d9e0964836b80db806ce0d90894580fca85a63025303d42148c118609c857a03e9221781e2c8a17178da19b014ee2f524b87304b442f0bce478b41f495e7e8a760d7a02d5ca6b44ae00fa4857a181f8bd0078b413e909da299e25c692b0291d30194493853811a1e8689433a819e00d200cef035b0c094605a92d8097183c59142ebe36605625b15e370a17028503c591e7c94dd4bb484c382ba015e815de2f3d03e921f8556fc2012078b2285c5e369a1d4b872fa9429d029d80a6a300842ba015e815de2f3d03e921f8535160a17028503c591e7c9e325ba71af417dd0bedd0802847645d32bf790b3c05a003f2a285c141e0f1657bf81e65187c871a471b238dd5b6e86c803650365c175c05e106c7836d80dca06e8037681c101bae06d816ae81f855ace84be446b0108822c8847145c79389850b83c594d7628244f1601f85187c871a471b2b6dd0d9006ca06c7836d80dd006ed06eb8bf202444895f02590b59c3ccc1a411a4c8675033d01ad00d800d7f096481921191e8c6f0f9381e950a0c3cfa5f6e8bfe050b8f1683e92bed0142ebe320b3c148b061f21c691c6e86c806cb8363c08028ba6508fa5ab978da19b014ee25c3439221b201bac071a17ce2bcf45f1a8bfe17a20f1682e92be240c3a857402bd02bbc0fa487e14d45867ec2d7e1e2c055f21921179e175a5e7e1f4a1e2ca6bb14e3a8dd82cf018750ba4857a057781f490fc29a1d078b2bdc56e9c17495ee02f1b52e1a1c910d900dd6038d018750af40aef16e9a1f490fc28ba757d304754507814280f4a8f3e428f012c0098686904349219d40cf00d0f036001a8825920a6745130289c24f8483614ce86a14351219d40cf006b40360035f80c909f27191f057402bd02bbc0fa487e142160b1c90ce89a1d433a81a8c0d4806bd0d909d9b979f24ae00fa4857a050b8a22d78dcbce50af40aef03e926a303f0c96c4142ebc6e0d4406c22b5d0550081b2a784a9a254ac0d2086780a70019d40d0a0698035101ae80d8406b402e923279558c05d65772212c80a50051615b6a18583294117808b84ce2174cacd816ed81e655c908bae02f08ba581e2c850516eaa1c691c6c8e37438e21b200d940d9703668363c1b6c06e0037401c100e480dd7036c037380dfa0def02668b74c5df007d242a32dc2842f02ff859cc2d5d03f0a100508eca516029e214485da0aee40793a1468146c0480465b217205d8090b25abd0400553c254d12a560690433c053800cea0685034c01a880d7406c21563019d0259204044533a11180a4081765d6e849d176503c9d146c2ec0196d04764a958127829c00f3e5121214600b3c05a00d5f84808200a11d90a3409af4240211040b90040d44679202823aa11d9193c94dd0262253800d2086924693219d40cf0067a036001a881afe12c90533a14840a3c0520032921e9508f08cb70240832d9090085c802340485911ce8c6702cf0c8f82e92668c5cde07d257368ba050ae80aef03f0a6a2c0bac8a9715d7253810d10868a4677019e81aac06a90fbcae4d8951830fd44c82ce6038d238d90d9006ca06db036980e020729093c04c154a2c053c4f6d228dcf66c15e825468f260ba4ac72433a219d919de8cf6433a833b80cf00cf70350835580d1206a80361035bc29c01f790964817595c9a12a30982aaeac0952094f03d2a3cf91e4e8502028f02898533c15d015de07e14224830b8d5c4b77d17be251316f82b7c40fa4ae2a171922bbc0fc29af503f2a92d83346061c438d238dd0d900d9706db01b604a2c604a25460c3f438d21c710d9006cd06db037bd2c3c17490852042c1639219d10cec8cef467b219d419dc0678067b833f80d0606a1035e81a680d1206c206b785380259205d6570884a55702415d015de07e14224822995c1417e50993047547ff86e210a50048316ef087f8200a4a8c187e93054264a1c691c6e897703640365c081a8db6036c020bc09502516023a23cf90b3c75f20af4a87a1e2c850516f1a21780fa4857a061fa1c691c6e86c806cb8363c0dfa931a5bc007d242bd25a985ff2db88d7d0ba684af86e21133c137609b42ce7078b214143346b73610bc78c60bc20c3f42bd02bbc0fa487e1442f02ff96aec2e995b7807d242bd0acf1175c0546061fa38dd1b2e06fd16df0acb108520b570ac9040142cf291d82ad0217817fc2da7030e22e990e348e36436401b280e240dd702f022f7c4b6c8574057781f853516178a4d44abe98200a11d90ba48ba645d7017845aba07e1457784a8c59cc1ece061fab5280e348e36436401b281b6c06e5037401bb41bae0701038b0b59d12be1222434821a490cea067803400343c0d6806850a70017595ae204cc027321110089a044c022821201081a84be421e015240ada85bd024281228f73c1005174ca76e42f70255c533e840d42cf021384a2c239e08028476484501391139c84804266211304e908957081b040042e923ffc0aea1a8b0cfd85e29377085d6433c02a5c3c58868902ae2168429c004110bf3a6be42a2411d90c38871a471b238dd0e3886c803650365c0d9a0db6037281ba00dda06fe0392039581bae0701038b01b401b9c0def16888b47d0ae80aef03f0a6a2c2f149e310ddc219e01e4e849d034281a244e9014e002402229d0a4c0444139d0401423b2227859cc04e444e72133108400435420a0817d4e900ace484504808200210050ba4889e04af8108824448435425f21a410d248d26420701050082a25160291819d40cf0067a05ef214f10ce80d0f035a01b000d0a0d7f031281984080894e002eb24b24196c92560322a1f8518ce0c6e066ba2e383f2c6b05672c14d144fc668c59be17e505d32132509726bea0802861c471ba365c1b9c04c9563c84ca85d32273c09d004e903cca3c9d1e2cac9d45778b30c35822cca02f02253cd47410050e2487154364036780dcc06ce56230401423b2944c0972061c438d238d91c6e86c803650365c1b1e0db6037681bf80e480dbf038081ca41b9c0ace0264a263d4970040d421001395139c84d5029b029380a4c0cb64240216f40ad88916458b06638200a2e99252a12a3061fa1c690e3886c8036681bb40e240def1642a2f7c175c2513025c81325497004290206a946108400536139d0ba642f02253c982c19080ce42c6f563c01f4910bc0f1642860305d5e1c12a9587c15e8182c050d05af857644a2ca7820800842c042b0404823b2af1d0bf20c160b35a305c0fa4871247132389d0e2a8f16436401b281b2e0d9e0274836b81bac06f5038d01bb81cae06dc037481c980d9c2c37449381250092a0a5f0a702343d0d12850d033a819e00d200cef035b0130d0988849d0bb485c501e7c8799561c83c9d145e2748029e214982404174953d45ae65866850002840afac3d2cafb5583a861e42ba02bbc0fc29a8b054b8aeb80f32852315fd880490cf006850bf3a229d0ce88444033a827390d20949e57fa079942668afa90a060f3e528b082201e4eabce4200210050ba49a8b125b0ac300bac97e7449f819e00cfa06920261212c40808840e02a1810f8081a84124235011682394148c57d48476428183cf94a2c2089029e213300a320518065b2120118ec04e642488cd783d2a140457ac2bce42e9215d43516178a42eb219e00d0a06890bf3a11512b360674421e03c9d0cea06900262212743780136612ce04c3434821a490cea0678033a05f9c0fc28aef0c3d040042af22af90838081f08092b67428002978574cabb002d62ab382248229d0d068684433a833b80ce80d1e0697812d8241a840042e92739556e4854c02f21adf85d322eb958141124185c2b01114f0401493c04c15099284aa24e90f1642808140c0f4a8f3e4200a174956dc857402bd02bbc0fa487e14d45867ec2e802b7e0cd3a38fd0e408723436401b281b3c0d8f06db0adf10e2c06da128b017840c5c05d6454b815710a820bde42560103508d46f1e0b3c1e2c496d0ba643890178117be24b60ce499a782ae2150418bc08bf0b1d040042af22af90a98605e0b58ada608008674034c84b902024669d51d61c8608028ba655370ac900fa4857a159da14d40a180f164274830fd0e348e36471ba1b200d940d9706c781bf80e240701038b01bf4567c8bae02a30acb10b3c1e7354d681591081a8414041302f7915ac864a062b02b390ae0485a174ca5a90bc125a93db72b2b078b213a44b520ba6461fa1c691c6e86c806cb81c480e4205e0559621678cf9ca71d474c2e99252a12a311e4873c40bc08b56440b2b0744e7813a009d207994793a3c590a182b190d35069885d3410050e2487154364036780dcc06ce093c013293df8132609701036146c26ba18ac32da0ce88cef433a819e00d066f1a08da050d156122f7c55dc85ac55f90683433a8353c0d541f7915bf0ba65559aa7fd4a2c8db6436e21b201b2e06e6071f836580c9c927802f684ca8200211d51ffe0f1645fb816b055908574057781f85351619fb100922a5c3c58867802ae233fc0d0a06890bf3a566c08a88674433ca207c0cea067a043fa1a340d20069e035181a74090404831287a5e9426242e992916a9ce08ea8c9e47ff03ffd4e9416b00ba48ba6554f2aacd175c05e114ffa17594a2c9a8b06db21f850d900aef254b17e51551a944c555a25160ca8aa3985d3236d90db886c806cb838fc1b2c064d493c02fb8264c2e9953fe85e0528b24b20713c11d50ba48f16553b215d015de07e14d45867ec402485d64ba0019e00d0a06890bf3a1151114e8674433ca11200cea067a023c21a400d5c06b1035681208090804c45051017a40ab88abe454b015f40b0a168e51c4893e0989148b12b082e990bc08c3f471ba365c0e4267ce080085d2449381250092a05310a702343d0d1086894286819d419dc0678034801a900cfc0cef035b0a8700bac85e114f101f4954840f1642ff0828c098684c4492821e952e28083e049f85da40bd207994793a3cf90ab8852302ba08991044ca8e115de07e1525b0687453fe99f20ca886f283346668a174c92950951849e00992895f1510a2d3c0fca948c4200210050972097604bb81e650f4a840d420701011088c054e0232883f85d32a7fd33e46ae6252a12a339e30bdf14fca167853fe0f16550a01f490af4a782080085d24ba00943d53d404c444b3812c817cc04b40793a5da40f4a8799481223cf90a4604111044a15710ae88992174c9a050cf9017810c9c85ed34c10ba654f2017810e2486c8038d0a7940fa48c3f457781f853c588bf7078b216b0d02c5d004a1e84c4425a024f8812415e9471ca77c0fa4857a05af84a9ca74410010ba4a9d4078b25d004a1e84c445f3012d00aba84112049062d02d619fc849f010f808a0888f023c21454134e84d04613a1970136e299e08028ba642ad0a60c1e4ea88b1132030fd0e348e36471ba1b200d940d9706c7836d80e240716037e817810a8c29aa07f72a6ac081a8b560200aa094f39c255cd49c174917ec299f0261a131112ce04b202f901e950f328523533b0690503d2992824e82f790c4a0c8e435ea19d40ce806b40bb483cf94a2c8226193c86904693219d40cf406c006bf8323d0c90863403128194917bc8c4f04ab0f3e8200a11d9174c889e02670a3c85228079954aa219c814dc25c347f721c910e4a87264727254d10d9006ca06cb81b340cf006d206fb81c000ddc0df6071381ba81bfe06850356017810998054610e582b3815ac856942448110d080a082602b1215910b4a1566174c8c9e5021030fd0e348e36471ba1b200d940d9706c781ba00dda06fe0389036980e020716037e813300bc0854614918a4690cea0694035a01b00132e291f07f7254d125c612c9033c0130d0d300d26433d035fc191e8648431a018940ca48bde428b01974093a134612be096702722148c3d2c100516ac1e7342b22108c9abc1a0c0d200d57144f01301093a2f7a377804b207f7219c8521c28fe09810ffe07ff81a410d248675033c0343c0d320685035605355111e05200453a1381185c15da093a049e079f2285816ac0ba65473a15180c5c0bde432726ee438b4249c29c0952b07f7219c816be050d29e30d97071b8c3794120a3743e9417810e2486c8038d0c3785af955b82002552109868d6f4258a5b4944603c9d080085d245d323ff8511425c3030f21c691c6c8e37436401b281b2e06e8037681bf80e240da6038081c581b9c06fd026601781205c05e102a3017590d6886b646b7a19d40cf00cf7034181a401aae06b80344833d829c028ab03cca6ef029308bff021f073cc261c3ff8513c0bde424e8131109808bff44af8190809c88534029a814d91f7c100508ec889e144982b382a6ea1cc42448110d0b1208260ac9056e10e5a5031149c043c065b219802b6ca20d4b868724439321b201b2e071a0713840b830ec11d90ba48ba6430f21c691c6c8e37436401b281b2e0d8f06db01b800dca06e8037681bf80e0807120392039581bae0701037e81781205c05e102a3017590d6886b6433a819e00d060690034485380506aa84213a4012010a4c284b026ca2b590a700a360567232d90b90044d08452335d22c80926427f04be8200a10f0088204504206a1110139c8428021105628200a127412ae04c04206a257c4fde0ace0a9ba10f009aa0450422204e58200a11d90f3284cd0a4c210f009b08ad65031028d80a340ace4206a32d9090085c8453904230ac9055a139f83c9d4f5e14e013d8010050ba48ba653f2a1c691c6c8e3753efa1b200d940d9706c7836d80dda0712039201c040e52072102f02178417ae05ed04ab817b80bac840d435a26a2c0cea07e143480131109808bfe04af83fb90ce427ef03cca12c00f4a8508064ba31d8196c8a3647570476422604228139c84e542402293809aa0cb642de856d82e9218790c3a867202fc89cb4afac100108ea847642e922e990e348e36436401b281b6c071206eb817814e9005e1024021759122e06b4435aa35b91ade9a8b023c219d419dc067a067b81f850d060690034f01a040d3a0cf613baa130109b404b1025809d05080889d60289028bc1e7c88b613bd049d4f4904004687a1a254b828675033c01a400d6c17400928220f8261c1749174ca79802eb217840bc08712436401c680c3c861d433915f58200211d90d6886b5435b235bd351606750677019e019ee07e1434181a400d020cf613baa13684ef0061e438d29d050d900a2f028d036d81e7c848042500245c080884b124af05390338033793a341e654edc867207f722ff82444895f4c3d0476430f21c691c6c86c803650363c1b6c06e0037681be80e080724072b0375c4e900480448b811340a4c108a53a7013650a700a36065b2172015ce8cd74493245900b3215620802843c022081141081a88360895051a022104d9865b21c911c9c86c8036695fc838d257e871b413384e5285d245d3219b00ce40670066f03fb9196c8bfe039325adc1b2e0648471389a040bc084c442f081a4125b2175a080085d2536703fb94e12849d049f81278127c05d6479f235bd19ee0cf60202220d84e2ea6cf2cd7040145d3230f90e348e36436401b281b1e0712038b010350bc0854903170bde936b81311098085f90ba02257c0d6886b5435b235bd351606750677019e019ee07e1434181a840d340d770344833d829c026de03cca30f94084071a471b21b200d940d8f06db01ba00dda0dbf03808133009c88534029b029384ab232da0800847552eb84fbd08088515021f207782e922e990d208675035a017590bc205e04801071282e922e990c840bfe0a9a25adc0cf006c20964819214d0204c44348219d40d6805d642f0817812bea522e0800847542e922e99193c8bdf05d7097690bf205f50300018040be80fee43e9274240fc2a66a0a70099b12a6896b712d9819e00d180695034c01a880d84099709648323d0c90a681026221a411a4e96af433a833dc199c0ccf033a01ad01a9c0a6742eb214540bca0bcf023c213494210055d455f2227c0808841e091b040042e923ffc127e093e02eb21ad11ade8675067b81a400d4606a4067b0130d0808883e02aea151115fe058141fd0f27530f266482e921a2529baa076433c017a0a7f4100508eca63c4336014e40ce00cde065b21c910e4a872647272393d0d9006ca06cb81b341b3c0dd60382836580dd406de026681361135c948f0220812740900840d42622225c1a4c96af4573a19e8171e0d7f0b1487e5830f21c691c6c86c803650363c1b6c06e8037681c100e480dd70394813344c5004c4424e826b90a240534382b0d264b57a19e80cc8066d06bf832d90c908a360312a3ab823aa11d90ba48c9e52f9818790e348e36436401b281b6c06ed06eb8422809008481028d0110809b2849d0262253740d2086914349234992d5e8478433a833b80cf0067a064f819b40a4406b4036001a800d440d7f0533a17593af828ba080284764537014e414ee0670066f032d90e48872543932393d0d9006ca06cb836781b7c07000377036580dbc108a04e721201089891c24bb0a5b14b5325cb0fa50c9e47ff012c424ae844602900114109c084dd44cf018610cca299e0c3a871a471ba1b201b2e072406e7096d50ce00cde196d05d24687a1a250cea0678034801a900d6c05d64ba0073e426244a8c4a269672255e10124484950329c10670066f032d90e4886c8038d061d86cb01bf4ae2c30f90e348e3743640365c1b1e06fd12cea1005154c040d45ab935685ab95c592a4895484ac20fee45ff030f90e348e36438e21b200d9406cd06db01bb40e480dd70394837bc4ad407e152c30945928c414d40ba4a570465b8283c0f4aa0a005bb8198d0c4a2574436021b090cea06780348033bc0d6c82de193c92c90329218d8322c32d94ad807e542d0252685c7018f9020417493516057502eb26ee109422516079f2142928c414343f4e8c3f471ba365c0e420c570c9d22f008ed0401423b2422809ca8480422608e3c206c14000a0a0501028183fb90f4a8f3e4cd3a4a9c390c16784a1c8c3f438d238d91c6e871c436401b281b2e06cd06db01bb41bae07290390837bc4a5c85000282814040a060fee43d2a3cf90c78062c192f251007f722ff83a1225260fc316af02fc2257c261c94584a308a0f028501e951e7ca0a0128d093b02d5e0f27424f04c48336818d8647c14f10a3a92d608ec8498049704808289029bc0a707e3616ee4ea22e80130e252a1d9c03f0a30f90e348e36436401b281b6c06e8037681c100e480dd7065b2199049b60f275276016b01fdc850505ff05abc0988849d1278214740a680536496b04764e02812010930871a08ec850005378283c0a1a07a547f722ff846ca16af03cca48890988895f024e8422840c01366099c04cc126ba1414ebec9345149c052503cca1e9546ca75f60b580fee4a8182ff829c016af11210488940c21e66149c1e660d84194a0852085e03e922d5cdd141cc110bc749e39943c5e44700c3e438d21b200da80704214b05aa296511ec0803162c0901059e3b390476461fa1c691c6c8e37436401b281b2e0d8f06db01ba00dda06fe038201c481c5c072406df81b8c1bae0701039481b60484407d252482273c09d007994793a1498149c0480465b216f40884243e0cc70401423b291a81e2ca47902402124809200a4f065b291d0081a8b770200a198d48fa0ace0d5b220b856bc2e9915ce85f605f790578200a91cc196ca38f0206a25dc97bc10050cd4246e0206a16f101e4100512ee05f8421184c98200a11d90a0a0bfe121e0120109022454065b27b9c0cc80a4e03d2a1e6546ca859e02d001f950b78045d0239280f0c06c100508ea85bd11c78198d081a88360928219e00d0a06890a70011e1487c843c02210114109980444044781e65097a13960ada8b16122d0475464f2245c0a480526052781e950f328cb64258032dc244486904349219d40cf00d0f036001a8829c0047849648194914ce8636051394ce823b2156845961cf1078b213a447900cb65200812010a48052603d2a1e65099a151e025803c9d09b089ae422081274095c84c0427601a410cea0694034c834dc1a7c0d76027521128200a16f4471e06634206a8fc5097a23f245672113009ca84cc4221013653dfa245a0a8a15a60f3284cd47850ba6502107b38187e871a471b238dd0d9006ca06cb8363c1b6c06e5037401bb40dfc0704070b01c480e3c0da606df8375c0e020729037e817810bc2233511d521568459605461166a8f241e2ca3c811e08cb688579ede823b22938149e07994266812012a3c8c0a0802847651d9812010b7a238f02b6a1035088405520793a13300ac49bbc47170ba6429301e65099a151e0793a26b90bda0b770cc70401423b21f49466ea34651ae08dd1194c2382078b2141417fc238e0206a8e3c09008524029301e950f3284b011b2a48890cda06360693249a4647c16f501e411d90aa8238845b70799421001088272c11d90a480492048f031fc0b4c16720802847651bc012010a480526026688de5080a8b6246d01006080285bd101e050c093941005196c9ee703320293819ac07a543cca140846ca0f1651b388b64206c42c822c8132617fc04b0091121a411a4c96af433a819e818de8bda0802847642cf08d44090085bc022e880f008e884724210840d823b214900924091e0527831fc166c8472465b21620161c198e08ec85d2456701f850aea1a8b0cfd8175925b00a9702ae215040ad28b7702de1eea83f2a1681197c273c09d004e903cca3c9d34f03c5a465a1af50fc30ba6461fa1c691c6c86c803650363c0da80db6037401be80e08070d0389036981b7e0dd7038081ca40bc0a3124282814080a080f1643d2a4a2879f411d945e80f1645ff08c040900a2da065b27b9c149c07a543cca13340c701cf811210523c793c14900a4c07a543cca18e0096012224348234990cea067a0360035fcb5c411d945a222ee02402124809202b9e08028476444f011e445c40cb645270335815ce844e4212847f48f741005194c05bd02e4880f0286011ee081b048042de905882551fa885bb82e99113c06634a18017b0135c413a080285584211810a0264c1568458685050281014101e2c87a5479f24a5408684a2608ec8ba6514d2149809240490052781e65196c8c3f438d238d91c6e86c803650365c1b1e06e8037f01c100e240dd7038081bf4099a05e042a308a790802a29c0573a10353da60f164a8f03c9d12ae26ba159c0b770ad310b202a8056282a28100508ec8ba6461f21c691c6c8e37436401b281b2e0d8f06db01bf80e0807060389036fc0e020709037e812010afc05e042de087310adaa03c056721218081aa03b02a8032d90ac48cd62165226550e892ed82e2815c515cc88970ab1047645a7089ac0ba08492090105ba02d205d1823b241c815cc849009012263448f13941bdf0c3e438e21b341bde049a2507040145d32273c09d004e9079721e450f088c3f480181c691c6c86c8036501bb40e240dd704d722538129e040d42f0212f4831411d9414a85b205b3016a90f542ff82a561534433c01a140d300d36035101b082592889e174c8c3e438d21c710d9006cd037401bb40e0807100266088280ae28b9f4850214d817de139208ea8c9e4ac98323d0c9092d44294014800a4204784904a194910fc09b72d790401461fa1c691c6c86c803650363c0da80704038082b5d0882040d510510a582f705e082260ae690fe21ea80f840f8f42330712438aa1b201b3c06e606fb81b38dc541c69437438de43e021f309b0087d8186e85a8436b047642d902d9883dc1ea40f8007c6423305a810e8811d943d285b205b3050902e6c100516dc0545061f21c691c6c8e37438e21b200d940d9703668363c0dfc0701037e81c400ac8856042e6a108c081a88260f74056a832c01964186e9ee14b16071a82a3129787ff03ffc0adc05760aae04e6861fa146841041c721b6c86dc43640365c0dcc0df706cb1b8a83872387d0d900d9706c7837380dfa6e2a08ec871a438e21b200d9a0db606f781c410d2c3ff81ffe219f43fe23ef90fac849a02d7201982e8217450b74048042490797429e43ff81ffe2182473703a9c1dbc07aa03d6a3db91eae849a02d7055c9187e840145d321c691c6e86c806cb8363c0dac0712036c01bf42bac135602f024e2c206c3ff81ffe2176439b03a980f588f5f03db27430faa42b382b4c14640b7249ce08ec8ffe07ff812684294214007ff03ffc42d007da03eea3b980f7c16b02d3b047647ff0859111fc84da42b687c203e8a16b829ec8a17028681e2942881fca1ffc2152105281f240fa8878d42d70285ca7b43ff90a743ff842881d0e101c81f240ffa87d4428694f687ff03ffc0b6007ed43eca84643e8411d91ffc0fff109e211f40eb08765508c8eae823b23ff81ffe2134447f01cf50e92a1191cef047647ff08461425a85b205b3041ec3f741005174c8ffe105281df00f9207d442d7040ac280e8d9706cb01bf42b8a93560206a10c0154c056442a305e082d7203987ff03ffc0fb407dd477301ef8c1943ff80960151e028f0265809f484dd426f218d808921862087c134a08ea8c9e47ff8229d08a88484023c216d9091882920ba4a0f01066a4b250cda06c0436125abc0cea0678026221ab80d6c17160b05040042e9232790c50062a0627017590d6886b646b7a19d40cf00cf7034181a340d2006a1035701af40d1206c2067b0130d098894e0096481949417e8c8f466781008106e0a674252a267c228417490c9086bd435f235fd0cea0cee033d01ad01abc0d2602eb216090bd213120800a0bb0202210402c1c10010ba4841102f492b2905185d686378259c098686904693219d40cf40d37069f035fc09d40c8f452b84fa8713a40ad1b2e06dc3dc305aa40730cbe14cf2095080105d242f11d0b8200217490d7a8d7f433a819e80ce806b406930175925c604c3426222598b87c17490d7a8d7f433a819e80d680d2602eb24b8d01ec1418b4f411d90a0c0a2f029e213610a4881820d9a0def0a7906834342a19d40cf006c006bf1f998964a19d4360428384ffc4a6023c4343d0d128d16433a819e019ee06bd035b01b0c25b05702187c871a438e21b200d9a0db6038201c4020941ee1209b0957135f095f09c904420901044102a48ad68a9a219e0904c1af51afe8675033d01ad00d4c12d80abd05a40f1304c34bb484c482a101290278c100508ec843a043b8203c0e7c85580ae5055815cf04b40bbd055d8d45873ed2e8078b20e4886c8254b0c3e49a9121682eb21284262443f8200c317c151e2c7a3f602034424d1a958200a7bfc23b480450a740a6f0950a365c0da006d803850808d0802847649aa0713508028476445781164db4c100508ec889e100c07135115e0458040701020086a11c625ce30fe0e6293a342748133838e2050d3fdd17402f15200e472f83a78f8dc7e383f849fa70ff2a15683fe4049a0950a365c0dc81c4d4200a11d90872043a043b021dc0e6c073903a103a58080c073143a62550c2aa084e902829c8c8200a11d9115e04593f4b0736039c81d081d2c073143a6239dd1ccc9e310e7d0c3e438d238dd0e3886c806cb81b341b6c06d8038807f282660892f024c814e03df693a3439b01ce40e840e960398a1d313a600e774274078c48214100508ec889e045781160101c0408021a88e6861fa1c690e3886c8036681c901bde0710065b21268fdb45d0012ce130e0ba08cd6029e27b2d0e72075520230401423b225fc3f3e88af022c01268142e6dc612fc263e36de86393f430c3e471b21b280e126da6187c95890c9b04014fcc214e8389a840a040b133e896486468f7c07db50e747c6e196c87244364037dcfc7c365c0dfa05450ac112a20da105343c3d04290200a11d93efc88af022c016a809347e06174c8bef0d7a05638950a365c0db011c60b541f7a439d01268e26c7dd4f8dc11d5193c8fff02d885658200a11d908140439043b87d6910bc0731424d133e8200a11d93ea61f5c3e37040145d3214f80e7407bc42b2237dd0dfa86c806cb836d83dc2501e08720877073ba2db80a8a056442b52469837e412689524100110bc042c042b010110ce88cef467b219d40cf00cf7035e81b081ade1f220fa007cdd0e84049a25df0475464f228780e6c076e03d401e0d25460a173e211f31424d0142825428d97036c14b18f8e24ae0259206484647a7c9c0f048ed7039a01e70f8f41749193c9d7c0627862a82eb43a580efc0f9603c721268142e55ea3e347c623df64a920934050d2915078003e681d301e3e849a050b94b283c1a2178e8644a54099484c94a21030f90e349f074364036d8f70c2e990e348e364f7a21b200d9405340f0f1ef7821c821dc940413d0257412e0931c5764f70c21780b5c1f4225383b5a0e2407010f6d05e0838d21c710d9006cd0392037bc196c853c452783358841432d9149e12020ae02b3a0e34871c436401b340e480def2511047644978126424047b4c0a8c1ce7187f148c174d047645d32132936dc85ee0245012202b6c100520bc9aa54255010a0206c4a9c36c46db90cc450c20802847647ff87a1036ea040147ff87ae908140816039ea3a3c1d2e1c89457b013a4391679fa174c8fff0f5622ef8177e065607df2788115ec04e90f3f221780fac92a72ad51e910f1e211d9174c9e1f4613030dd0e348e37438e21b201b2e06cd06db01bb40db0071002e8a1741091404804248813980f3489cf0f3f210a4de2c3ffc15ec0af703ec81f700fbc0ee603d601ef838b49c58427482178f1443ffc0c220e8e03b101fe43c8c3ede1ffe1e77472f83a781dcc8ef6077f1c4d8200a11d91ffe1b753ce505460ac10401423b22e991ffe1e5d440b010e410ee073d474783a5c15ec12a146cb8389c0bc08c3f471b21b280e020a8f15ad0fff0f250793c3ca61e51457b02bdc0fb207de0f1407ce831003f78f22c3ffc3c9a78e20f820f963c8b1e1f47eb01fe8f2043ffc0f588f6707b782bd8f0fc3ffc3c8087be47c783e5ce26c3ffc3c6a1e3b457b1c5687ff9e3887ff878dc3c5207dc2b2b0fff0d4c0fbe82ad078a115ec78a609426ee20a0a152b376106780b500c8f85b70b1782ba867ec152e157a25ce30de1ffe07dc07df0565538b4857402bc071707d7c713878f4404461fc11d9174c8fff02ec81768176c0bb705ef82eb83c1e85b205b301fa50fb48af620f70fff0e61a16780b540fe603fa81d100e8a0ebe075f83bbc0f6207c303f403ed93bfa84e90dc98f168ecd077300b580fee4ee6a1005174c9d9c03f0a2bbc187c92a3094a81c691c6c8e37436401b281b2e06d606db01ba00dda070403920375c0db00cb64332077481e2c9305493c0132517dc097704bb04859081a8b8e02e4020bc08d811c20a0a0bfe0e0aa5abc093a131216ae1f4a146c05190793a3cf93b6c07d242bd04a8c187e871a43640363c1b6c06e80376873c41e2c850305ab03fb92a5614e038451d9c03f0a2bbc0c38871a471b21b200d940d8f06db01ba00dda0704039201b8c1bae07010ed004c141e2c85030e0a9d7d8200a2579105c041937291cfb02d307e582002174908521d5d42bd02bbc0fa4885e0216021581e2c8404433a233bd19ec8675033c033dc0d4206bd034481b081ade14e002eb275e10a320f3e4ebe016b07f744b6025920629028206488200a32790b580fee496c04b24371004c9437321b201bcc06fa071701c90196c86640329218980c90864442810319c0f4a85f844ffa235c109e2aba0802847645d324a8c3a7007d2442f03c59252a04ca4264a2fb812ee0976061f210350e348e36471ba20b8083204a804a7020bc0d9006ca06cb81b580de80701036c06e5008e0851c490b211e4164e11b216be0fee4e9a074c478b4141410ae042a3a4d129539e30c3e438d21b200e0807240839904a83c2a21780b5c3dde0b5c39da08008404433a233bd19ec8675033c033dc0d4206bd034481b081ade14e002e92327925c612c902eb21921191e8a6743130333c329416b816bc3eba0b5c3d5a0bd0131216bc1da60ba48c9e42ba86a2c33f60abe4e7f218840c440c8e4e7c16bf82e925c58ddc42d7877fc17490aea73420bd2157614cc14e04647a343d0cea1af6096210120b86120208028ba64d5ea4179215e097705f781035187c8419071ba4be82b1417490d068685433a819e00d6806a502eb2732c55bc17490f1c0e9f039806a2c33f605d64e6982d383c4c1749152c1ccb353b1a8b0cfd86a75152c05d642f1855e842f016b87d3411d90cc40a3705cfa171424043ffc38989cbc0e5c23a380ec41c4d1f6f0fff03a101d74389a1f660802847642e923ffc390e8409021b010e408740876043b81cb41cbc0736039c81cf51d2c0406057b06e3c352a12a14e3881d311b2e073e43720722512fe04e902828722c391e857505ff06a2c377085d649a8824fc29341cd21cee95504aa185478733c21782ac239de0e629b8235bb1c790e4121d381d4c0ecf38ed0fff0e3fa71343b943ffc38f61c764e2687de87ff871343d643ffc0eaa1c4d0f7b0401423b23ffc38b21b7538d10c3e438d21c710d9006cd039201c40196c85c40ba10fff0e2681cf01d5e15954e2c215d015ee057807d7a716909d21a8b0ba01a5f87ff9c4f8dbc1c5587ff8565515ee1f3a1ffe1c4d0acaa2bdc0f9c885e0787a6d9cd6ec2bd895243ffc1fcc07f503a201d141d7c0ebf077781ec40f8607e807db26eec35ba0f164274818710e348e36471ba1b200d940d9706c7836d80dd006ed038201c901bae06fd039086f281fdc85050e12a10a410bc1ba50fa51c1503e9215e8ab5411d9146c0a370793a1330090095344a8f0245c0cf007994904a111027342ff808ec85d24dfc03c9d145e0a36028d03cf9196c84804e0281f850aea1a8b0b021bb88200a2e9915de05c8090b217d817dc0ae748450225c099a040d422089af82e9232791ffc0fff0a9a254ac2d6e06780a7001a540d3006a2035d01b082b6a12c903f0a299d37ba8cb7028c819491e7c8ccf09b2219150bca309e08ec8c9e465b219900ca49bce090b22e380b9007e54240216800a30064846278f3e8633818f8191e85a00fcb064e4326a1984bf4422fc23941a24acdc11d908e888e7448712f98ca10cb6849f812841e4e8a2f1e7d05052a3d1b9e0dd7861c836507208282853742f1484c44a70019e00d20959e2fcf14e02b6b0401471b238dd0d940d97037181b60374884140417847482bd1ba28257228bc256c10050ac88563454715bf8dcd861c86cb81b7024041c691c6e86c806cb8363c0db00dce33d306620adb09cf027401e6535003c9e2af2064e4326a19840c726dbe215e1af320bd0976025c81e950f328502028f0a6787ff86de036ce873d474b9a9e861f2425015cc871a42e2120f8200a11d91ffe08af022c01d6115ec12a146cb9a878d5d8cb684a7812a40a388c3f49a586f482a282db82c64100108ec8ba6464f23ffc35f007d907db81f781f7c073c075781dc80f5807bd0acaa15d015ee057803e723ebd36041b114214810b010ac0404433a233bd19ec93250cf906814343a0675033c033dc0d4606a4035e81b081ade1b1207dfa4b6025921b1e0d9081f61344686640653017080ca49a2a05cf21781091404a90d1d21e790d900c4f06db01b800df40e160322a411918ce6a16152c05a00d8b8ab687ff814080a0807a443cf2608c13cc11d20ba48fff0324249c0179e151236102e9a174c8fff0d2fa6a2c25b00fbf4cf906814343a064e4326a19840bda0cb6431c85e085d323ffc139e04e80797a1e493500094f0d3805e08acf06a3857b133184e7813a03c8415d4d46c4a8837ec10050ac68564421402a38206c1005139e04e8079ba1e59187e894e038d238dd0d900d9706c783738081a84b809930404421f09a787ff86b091d2e076803fb23ef915ec1ad24a029ac0836681c402e8411d9099486e646e72373d0d900d970366836d81c3e06d902e82174509140480448f88e78d509a908bf58363c93c4239d08d21f960af41295354712940e491a1d196d0bee0c9b0a9715bf18120fcb0401480184a8c187e898f426521c691c6c8422036401b28081a86fe038082098082a0ace15ad057a080184a8c215e132a1ffe1a9a439ea2bd899f467ec0aea0a96156f1a94457b04b9c61f41b340e204cc20b724e5a1ffe6a1a0c5a2f7a3518697e117c10360e8a0ebf34c117e509951895496c21ad92e7e8678034494e0836c047283ac1a608200a11a4244e892642130aaf825c869f42fca263e09a8061c427221c690d901bb6129e17e346cb83738131e84e1030e24d304d745fac38942e99340a1a6044a7817810972061c438d238dd0d900d9706c78373897bc1781129e149c0c39047645d323ffc339e8a6f029c014d034300fbf4c4a8649c0fb08f0f49928681434468ca602e102e7909141a2a02f0268e90d900d8f06db049e0208c84690473a36bd0db286ca036681bd01b9e104c09950dae0c0921b251b2c86ca06cb837d81c2e06dc08232605908d2085f023922abc161c166a0c7c0cd7490b2395d0d9006ca03649a00899286874196c99ff46db2686c36e41c910e4c86c806cb83658d0042e991ffe19e60787a67d02fca19f20327219350cc21a0502f022fb80c7204c9465b249e10e4c8d971b2d0712438aa1b201b3c06ce093c19738331028dc2b382e7a33e4193a0d4886a5433a819e00ce80d0f0a7017e78cf9018b4327438fd0e448723436401b341b3c0d8f06e781b6824f008e74cbe047487ff8647d0a06050103cf21e910a3205180cd3a38fd0e4686c806cf036d81bcc0724036d04119196c8468063b027f909e411ca1ffe19304ce4214000a18191f1e1f17e40e430fff024d0668c334a0f0f4c8fa140c0a02079e43d22669d1c7e87204390a1c890e4686c803650365c0d9a0d9e06db01c901b7e0dee036881b680a788524029284119196c8b762af7064d431e15788992865c0cd145fac6c7c2e9924f01973436401c480e3c198c436c21b650db48d970366836781bdc0dcf0391814f10992864d427e019a817dc1906174c88e7423a265ed175c197c46e72373d1b2e06cd06f701c880a78864d427e819a8320c4c68200c1005174c97e502f0213290992882f04bb840d8200a36b80dcc4c72174c99510ca0819390c9a863a0caf817810bda0c56065b21c910e4c86c806cb81b981b2c4c0e0e248e27438aa1b201b2e0d9e06d701c980d9c0cb6493c0198011ce8598173d0401463b85f940c9a8e3f4391a1b201b3c0d8f036d049e008e884ca4473a20bcc06c365c39341005174c8e3f439121c8d0d9006cd06cf0363c0e240dcf036d049e00bc084ca4473a12a8c06c3ffc1f7e988f0c4a81f61093419270787a285cc9341414c8fc3ffc32408502028201e9130621e7a0934646a2fc494e04344a19e00d6c5e2a0ba493250c6e05afc2e7e180c02eb24b2417be0a970c772189408028ba6464f23ffc3136180303cf2313c0ca48664065b22dbc173c85be02e1856b508920f2f4c78849e030249316498a813291b5c84b80364010350e2447d21b1e86c803940663864f23ffc0c8a86340637819490f48989b065b832d90a4a053c437aa37b90d900d9706c781b60c09410010ba48c9e47ff03ffc092a0a66052b014b829c08d0f434421a250d148d16433a833b80cf0067a067b81a0c1a5c06a30352035980d7206bd0362036380d6c0696036181759152e055e42ae216840a8885b5040f8104408a4844904cb813400c28189b0c5481915197e06340ca50c9e47ff818940c86180303cf2313c0ca48664030a832d90cd08b6f02df0b9e839221c990d900d9706d703658c09416802d3e8a960a70215792b2c343e0ba48fff02f0860e1124e0494024a829980a5c0a5f0a702343d0d128d16433a819e019ee069e035201af40d3806b60bc501b0c1e1e8a170992861b10c4a062905e781e79157c980302d007d887ff819210c8a85a003ec260651b1e8d9643640365c1b5c06f9038401c740db807260c0b210c80a94184f445f8600d08e486310234832d9208c85c202dc0b9e82e923ffc0f3c984742f48128c0ab8854c203d0c9e47ff81e7909e289df422d0275908e48636023481949208c8cb702dc0319858fc3ffc2d3e07d84c1903c3d142e60760a0a5f8a11ae18230473a11c924f0845c06c7a36590d900d97037a81b700a788524208d0dae436ca1b200d9a0d8f06e7928a824d05fa90d900d8f0c0925f9036c4150c202411d111ce845d023490468200a49e008e888e7445f02358206c1b010d8486c3433a819e019ee0683067783458949c1268117e17f74364036b80de204744239227b924f088d70a4f06cc86c78377824f0047446d7a1b650d9406cd03790373c13dc92c113af06c8038d061c84bb85f8831c8cb6834281a24949c37391b2e0e370c39047542e923ffc12fe173642cf05a750ae80af702bc01f391f5e96bf0b9f85d002ef2178a433c01a140d1206a2036101151114e92560949a566c087804480224819d10cec867943c9211e10cea0cee033d0120c0904043d034681a400d3c06a303520347c0d3a04c34262212742f4a05d644b7217a02f500fbf4bca979f89648299d09f219160ba48fff05d382a5c12ce1744094b05d247ff8175912dc84a1027c01e79142c0c5e0bc8864e8b35a13650e2486c81bad0e3f439021b200d940dde03790275c27b410010ba48cef034901a94098684c44bbf0175924a085e9041f055c820022a5c0968055c420884048200217491ffe05120bb1a19e019de06920261a13112ed2079e451781e49127e093e2ecb040042e92128009420404425a05d6823aa17491ffe0685034481151114e92934acd811200ce8867943c9211e10cea067a051781208087a0690034f01a8c0d48069d03cf2130d098884a102eb22a5c12ce055c44eb015110b0013c22b50174a0d6886b646b7a19d40cf00cf7034181a2419ec4a4e1ffe17310b7b0fbf857b816a0b4ec3ffc2e1c172c03e723058b7d417491ffe16fb42ba015e01f5e96d2433c01a140d121293433a233d90cea0cf7034801a901ade04c442af22af9152e05e90bad04110abb040042e9212c8096205d64251040482e923ffc0bf216fa42ff02fdc0bac86b4435b235bd0cea0678067b81a0c0d120cf6094983ebd0af005a92d3b0fff03e722bdc0b5a57762de285f909a0a2bdc0b50577608ea8fff0b5ea15d015ee057803e723ebd2b6a16bf0b69219e00d0a0689036105b3908a888a74949a4b24089006744324211e10cea06260627810f40d1a0690025284c4835281579152e054c24a10475464f21a140d1206a2036101151114e92c9032921120191e8ccf023c2120c533c1af52b6635fa0b545a760cba269a154e15c612ce5812127e175a2592323e0ba486bd46bfa19d40cf406b40693150482d707ce82e9232790d208d26433a819e80d6806c006bf817592592065243130648833c019210d844b260aea56f2145e14f21ffe15f04b47a14002bba96300787a14141f7e966b424d01c491c4e96682cad15dd47ff817e42c2e16300787a13a42c66892705330295829c08d0f434421a251a2c86750677019e019ee0690035201af41b1c06b603618130d09888fff0b2fa59a02cd60fbf4b21254ac146c1e4a174c8606030005e083892389d0d900d97038701b700e4c05d049b485d185d323ffc2c9a0fbf4303018000bc087124713a1b201b2e06f5038701b700e4c053c42e8257802e8c1749193c9642465b819492c0605d042df059050be205f20cd115870c3d040042e923ffc24a085d6441f017a00bd2064842ae216800aea07d842e08faf87ff858a02c5e3efe2c48404e09d21616483a15df83640db685d3217d02b8c18d4647c2e990c0c060002f021c491c4e86c806cb81bd40e1c06dc03930577c0ba085d149b48578029e414e8b00c18791ffe071a438e21b200d9a0db6039201c400ba085d14adf03ebd0aea15bc03ec2170c0b844dae0942175a20ee1c4220041c922b58187a0ba28663470f21b28394c37580dd457da0d9006ca03740375c099a26ba174c8c1e42f0238bd0d901c4a1ffe07ce4aeea40b90e248e2743640365c0e1c06dc03930577c0ba085d145b7855f465b44db423b424bc0932411a2b2a892f024c84119252836da0d90070e0ba30401423b2283c2b8a85510553030f9081a871c443301b340ac88710020c0174108e2891f08d9040142b02158d082a0430081b12c90c910aa6081b05c502e2136b854b016802482844805bf95ad8ac42563461fc54ac2b5254d20cea0678033a0343c0d0a4a4e2592299e1ffe569a0e34871c4ac695858914959b85fb817f82eb4229d0d06867506a781aa80aca2b7a1ffe085e2b3b06750ce915720f9d05c3208d047542ba8229d08a88448240d06750d4915884ac68c3e835ea35fd0cea067a035a03498aa441c710d9a071005b785d189050e37861f21c690e3886c80366836d80e480710065b217410ba285c602dc1046822e1035899784018951072185d3219350c9c8c760316018b895043ff81ffe156103eea1cf41dcc07be095101bf408028d96036c05310081a886602b22106023a4554d1cdc0ede03d505038a7441110453c10050e2487154364036781b5c0df7036714e48200a11d926a853f629340e66461fa54dc1c6c84ae03650375c4d7c1749098884c3449f812c82eb44a00187c871a438e21b200d9a06ed039201c4009cc8cb6466b05d082a3030fd24fa2b5a08008cef034901ad82a1092e302622130d127c547e08008d0f4344a540d29ba8675033c02fd8127c069006778130d096810122a348678034485380a8ac1a480d6c15084971812c8261c1a140d1206ac0a6aa223c0d0a0d36035101ab00d841209496481480a57c17490d2406b60971849a02eb417490d1294dd433c024fc0d6c175a08028ba64a7b214f814fc07c207c7936f85d323ff829dc85de03fc230dd29d08d971c6f04764a71853a11b2e0e1f097814078200a36580db006fd0a62135787ff03bb825481df208ea8494024a84788687a1a250cea0678034801ad825c613120a8a159208ea8ffe07ff8482508f08449043f1408828081478096004c34348219d41a6e0d3e027504fa833a869089c704018200a11d90e1c8e1f49c021b201b2e045e022e0363c1b6c06d80206a1201086008cf11cf13311e3d1453254908bf08e9070e0ba10475464f23ff81ffe0a67428b014540ca48478444781141114e899e02bb230bc4dfc3ffc26823efe0d9a06f013af071a49848e378733228bc9d1c11410892503208ec8a4e0293032d9090085b9022e1059822104d882002215c9b84178125281c4a1ffc0fff0a4281f6827f61f761ffc1481439d01ea8a13c11d91ffc147a423f023f80e929403187f14570a382329c0ca805b909d3817451ffc0c370992878d87ff051581edc07ee03c6a1ff528ca86c806db01c90264a402a08ec8dae0387038fc0ba0864d4334832d90e4c937846cb8247c1b2c127811cf13021dad14530a27a4cc43c2411d90b64078a499285d189d38c3785d321781280886c806db01c9020148cb6470fa18e41b2e07210c9b040145d3216e4187e871a471b21b200d94071206d301c040e52143002f0225dc081a882e020c856d85d322278095405ed02f70253c0cc6856d451b844383e101f25274e30fa26bc1c420ba085d142e2817100b721378196d0401423b216e82322056d4206a1218216411d20c9c864d4316817810c724e4a2722872146cb8387c99843ff81ffe068306ab815d822a41b701c3e40960d90070e2661071a471ba1c71202286c806cb81b3427ee1d320e7a07ad07dfa4f2c9edc1c900e4207100327219350ba085d1433493a982002174917ee05fe042f017590d688d6f433a833dc0d0606900697033d8098084b10202210f808a089b609a112a146cb81c840c9c8c3e423b238d90e3893b8436501b340cc206f40388014710914174608ec92a146cb81c840c9c8c3e438d21c71277086c80366814680cc20db6039201c4009008cb642e305d0838d238dd0e3886c806cb81b340e48072106f781c400c9c853c42e82174519ac0660196d0c570cc70e374808a365c0e424e460802847647ff010e410ec07494733230fd2698136208ec8ffe02d901fb90ba28710461fa1b3438e4315c65b42e990c46064e0ffd043002b1a213c473c10c00a8c159208ba12020e1c87114364036780e4806f8065b228d829e410050e1c8e1f43640365c1b1e06d809a30474823b21c911c9e86c806cf01c380dbc4d660b741202085410120ac092ae1bef0492066b0411916ec32da08ec86620245032d90b8c411a08ea849e0268a4d704d3c4a0d1bde86cd038e0c3e89a2099786db01c40090085ba0ba3040d443302a382b2410e410ee4d2a0d901c6a093a049e0733226bd187e8dd743650e3685b7015140ba292230ad504300433040d8290120683c522ff83e8c3ffc1e1e8bfe0f9d0b6e084905d1823a2239d08ba08be02402233c206c1201196c86de46cf0e4f831a8652899282db82e8c4a8c252a12780264a132925428d97036c011d12630239e0802870e470fa1b201b2e0d8f036c0373824f004744473a13250994882f0427040d8264a11d90dcc8dcf436401b341b6c06d902402117423a428f823c41bd51bdc86c806cb8363c1b9c4c0e25461295093c04ca8200a2e991ffc0937024e047cc3be44b25248e1b0a1b2e1bf6123e12020b544a9224f0132616dc0545058ba17450e1286ca1c3d05b20ba305b003d812a487ff03ffc0ff087dc461ba16a816dc071c483c05d1822304e082e922fd80bfa175a0d688d6e433a819e80d3c069d04eb09df833a86b482e9217e80bf8175a109e103608ea8c9e4533a14540a2c047843292223c0ccc045044cf09bf892c0c9e86cb86dc837321b203924239d08e88468022e048085d324a29099484c94367212a412ec0d9e038a85e08200217490bf405fc042b010b00bac840446b7a33dc67b41bf50d900d9706db01c901c3e402a1b9c8d97071b8c3f838d0c3f88088c3e86e72365c1c6e30fa196c85e043932365c713c1005174c8937024e11f384478450861fa49f42b4c363d0d9049d60800847542ba84958114e8454422401011087a11e224f0127b0803108b196d0400423aa21b810de114208ec8a1f0288053c82dc830fd15ae91a61c6d088f08f104ca4264a12a093a4100510be0432081b071a187d04ba081b06300cc704ca4901898f864f219d119de9246433a819e00c6a499e0cf435fe127e13120d7a06c20329219b892442538206c1001106e112a193c8d3e469fa19d419dc06bd03608323d0cda417e088c49520aea088e114f0ffe034a834d80d784886080085d2467781a480d6c04044262212882eb43138324419e035b419d122868675033681af4647c15d4152c123844470229d0abc8685433c06a5842f898e8200211d50aea0a9602af21a910d4a8675033c019d01a1e06850202211e1087a11520cf01a160a8a158608d2167208e4921c11cf056948d30e1e85ff04c389048265809ba89be429086188200a209c11be040d42e8248406c7c1c901cac48060ba088e7470fa365c36c41b2038741b200e4832da0d28069904cb04dd86cb8721823aa1a140d12481610fc11e208f0887e08a10422081b0897124d0cd7196d0ffe08f52429c7b741005187c871a471ba1b201b2e0d8f06e7042e0264c12a82f0430f9131e8e3746cb8dce824d0b9f8859045904c7413250828263e0802847645d323ff8214e074903b281fb82274115a48b202db8230811980206a466c22be05e04255015242392853a053782e7d0e1c8e1e436401b281b6c0dbf02402110008c0245a08ec91a948dc046491b6c8db7436401b280dcc070e06fb038f81cae04ca42e6a219c230a46aa08ec860a03048464409008db646dba1b200d94070e06fb038f81cae05cd42d2116a823b24655234a464a0d941c061b6c86de4364036780e1c0728072782e7d196c8538228d0476436a244dc36ac11d91b1e91811b2d047642a484630090090724220038790d9407010adb040146db21b200dcc07000265220982b6c2d788bec11d90e248e2743640365c0e1c06dc22670401423b22e990b9a870e470f21b200d940d8f036a036d80e2407010206a457c090085e04220015242b6c22780ab00ae742272138812de429a0802842802128ae7833c068984eb84f585d32227809720bef02270ae788a482db80802847648a5812011b6c86dc43640365c0dcc070e06cb02e7d0a7442ea20e48a17218505aa2265091642c5056d88750ba6823c219d4687c32790ce88cef433a819e00d7a06c2064723138329411d90e088705436401b280e1c0db708390480823b243ed2218112a0240236d90d90070e21190ba6424c816e820e48440081581c391c3c8e1f4388a1b200d940d9706cf01c901cac0dbf0380837380df01110429a0438517ce05e045eb056d8200a42d8122c8827131d0401423b214e814de05d04387238790d9006ca06db036fc0e02048042dd01100122c84180adb0401423b24378090084990839240ac0e1c8e1f43640365c1b1e06d806e70103521640a1721d305ea0cc7040145d32263917ae05e042fa02b9d0848239e0a788cd7051b8cb68200a2e991b6c8db7436e21b790d9006ca06cb836780dcc070e072b836581c4e0e4f02e6a1741081a85b9029b014e821640cb644c72335d17ae0be70bc1040143872387d0d900d9706c781c101b9c04c944c7a42c808281036080284400417891682bf0b178200a108008462b9e0802886720b50db6436e21b201b2e06e606cb105e8849108383200cd78200a22780ae28ae64213044e8200a2e990e348e36436401b281b1e07120380810350bc085490ad3070448440705838721c410d9006cd038901c7084242db82e6c149429e411340a4c273a0d9006ca038d03898202630fa0934413608ec8db60389012012026049902dd030f9173e871c43668710836681c7030f441cc2b8c40086db4171065b412640b742e7e08028476440b010e810ee080f0809a38990d940df60382841290ae485c10ab10476428801444272419b832941005131e84c9420a010c4206c110848b4317c331c1005174c898f4264a17b4082805e04206a15542fc4110c2b6c2db85cfc253c0952147208028476421d021dc573411d91ffe073d03ac0480823b21eb80e7c07590901103a03c303b58205c3c3a174c860c060781dc40f7817820802889e0239211d1122c846a0413043585d3230380c0217820e248e2743640365c0e1c06dc0393100a8200211d51dde07b103e181fa080c4100108ea8fff03b901eb00f7a0478420221a250cf033be18dc175a174c86022001071a438e21b200d9a0db6039201c4008ec85d042e8a16e40b740cb642e3048086c7a1b200e34187a181e1782

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16339 20434 == neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| pos 118 ||| pos 119 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| pos 118 ||| pos 119 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16339 20434 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| pos 118 ||| pos 119 ||| neg 125)) (b8 : f 8 = true) (b32 : f 32 = true) (b48 : f 48 = false) (b76 : f 76 = true) (b88 : f 88 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b118 : f 118 = false) (b119 : f 119 = false) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 96, 153, 176, 193, 213, 236, 238, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| pos 118 ||| pos 119 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b48 b76 b88 b96 b106 b118 b119 b125
