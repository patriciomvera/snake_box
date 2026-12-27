import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 25840603750407))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 114910844559501) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759285257) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007061)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 57727112241161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999397) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995733) (.fork (leaf 134702859460773) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 30239992635415))) (.fork (leaf 65424633258023) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 117111478853765) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 113812943986823)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57729259986953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 57729259970569)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 51132727140421)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232238784587) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 121510599237829) (.fork (leaf 121510599237781) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 52232641470535)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (leaf 48933972287513) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928797))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007394360208863641758) (leaf 141302345441489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 61029808201775)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507057856721) (leaf 132506789224625)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 134705544077493))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 136905641238745))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 8255332443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4358455)) (.fork (leaf 4243773) (.fork (leaf 4292929) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433)))) (.fork (.fork (leaf 4309353) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4456839) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4473305)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 16308863020) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 113261375242286) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 116562057658446) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178905f087dac11d60aeb0b75876ac2f560c6b0b35823ec3b0e0a7b0bbd8341c62022fc90bbf8c0a43efd3429864a890a6161a0a550b1a4a0a63c8616d49814cb944405317c3152882f0a5f9315b512384df2617fe17ff19e48de243efd33c9996482b4c798236090b96876ac3e3627891f644c72643823d4905e14fb266d921f8913044db2617c226c98ada823ac77120aea9964c5ffc2efe22c10f8d823ec3b0e310105f085bac2cd60d07172882f0c7a922b489da4c260c16b92b498f718212446931ea504494f52642421ee296a4c58e411853549864a82afa4a93080105458562c3da60c330b6982bcc19020b211d24c7ea41a312a4985ff85ffc6b121771102485dfc3efe384985f08a1263ed62e091444481262b6a37890bc48f9c26f1316ad1b0449e26438224a09dc4c5eac18d60a7b0bbd8f6262eda0a1c96c4c5e1c6201358985ff85ffc60423101138485dfc71121f7e9744c59ac163608089344cc08462013a8986008586c12361dab043585fac3f562b710bd84e22617c228898fb5833ac41131dab0435823ec2f3631f09384cff0410123021188082f8419d60aeb0435831ac1036177b0b56884262f620b090f0e4b8266d4231009b04cc1c4176126099ae08212274131fb10b698774c3da60bd305a582ecc3a9a1e6d05b84a026180215b5054c85a642f860bc30ec187ca419b20a41060a823a42c42176904d28230c3f120a0c98f8c8d44153232410b4c4bbc64ca20b7a9b78c7dac19d63af18ed5821ac2b5608fb0bcd8b3c618020d1d054c85a6419d208e905ae85aa414812f71868882ac26ee30d2113b8c234419613b7185e982f2a56e3174105204cdc618020a61048482904136215ab1cb8c76ac2fd529718ada85dc42bda3e7185f087dac11d60aeb0ed585eac18d61d87053d85dec620224718b0e8d5841439287185528305260e32881040d481c63aa617ec9fd8c5f84103637b18435833aa4f630bff11d8856e417720cce91d8c2ffc3ffe16170edc82d9a4b63091d0b718274c106615d306198332c3f961dcd05118267255630d2514584cac61002091d0b1a878d42cfa08a105908de825163082d046582b2c3da60c3305458342c2c6a1e350ff482812466317e10fb5823ac3b5617ab0b0d85c6c191208089098c2fcc7c631ed30bb94b8c611ea163504258e8c62ba6168a9518c30041a3a1ee30ada87dac11d60ceb0575876ac2f56086b0635877ac2c36085b0aad879ec3d361e5b0bfd8206c2ef608090bf68787412a61f0905848770c178615b10eee830c43b0615810540830842b520b391c68c76643db128d19e48822d261a3157b1068c948410113f518b0e82dec2ef6086b06358206c15d6321091a8c34743efa09fd05ae4d54651021e8692a8c347460a21ee294a8c750c1125315184498554c18293e51853085f825ca33391068e4d9463da608ca9328c21ac10353a518fee8760a54a30d1d0f7187dac19d61dab04358761c3d0e15451828cbe4440a30b5d0b218224a5f230d1d0f7187f743ec62b9185298224a672316fd1ee048e463d623d918684830525b2317ab047582f824b233a210af94e6462fc20c01068e856d411820855041e82f742f853a918b5a82ad4107a1dbd05ae4f24651021f3a9648cc1842c3934918600834742ffe0b150f8a8797c6c22099f064a85e7c2e5a161d0abd875ec2ef61dab0bd5831ac2c360bbb0575820242fc2090911704d846155a08b50b0e8f3843e7532118bd8824242fc13c118bff82f7c2a8a0c95055f822b479821dab0b0d876ec10121d8d0fc885ec43fd6081b0bd5821ac17760ceb14d08333253c308fb057d876ac10d61f6b0bf58246c2fc217b104848202245c31d6d06664f38610d60b7a9670c7b8c76c231610529855142ffa1ead0b5a8338c11760c6b04c34ed863dc617fd0f5685ad471820b3a96b0c7b4c2be535618b9685db24ac30afb04358e48252c30b2106404c5861a3a15b50ee182f0c6c821ddd047d82bec3b56086b0fb582fec123617e10ec187984101130619a4085dea40c31dc305e1877743b0537a186408267477430833061987f2a67430a070683876ac2cd6161b0b758202453431f090bf04c6867f82080890d0c266414b13ea18f718e304414136a18ed58761a4d4315b51d50c5db43e121de09950c56d42ed922a18b348320279431fb1048f87efc16e124a1868e87b8c2e061f030ee1482862b6a1f6b063d85f843e12176c9d90c7ec417fe171f053f82dc27a431d6d14e04b4863ada1e1c9a90c281c4a431dab0b0d4e4863dc629218bc38224a62430bc31090c254c11253e2190e08a8825c431d53060a4d8863f9216589310c21ac2f353a218f6982fca544332c116104c8863f620aef062f82dc258431ee31be08a08248430c4b1c10c7b4c1515282184498c08617c23c810ec34ff064582161a97e0c29542be937c1868e87b8c12a60bc30ee1877747b830b7d05ae4b706458235c18f718586c3b0e29c184048c7063bda089290e0c341c2cd616eb05f04db063f621fff057385f9c16e132c1847d88b063b563cc18fb582f8259831f0904044d306152a16551fa04e3063b5628c18ec38224a618317f50eda87fd27e831fb1048e8cd0416e217bf0f3f826726683091d0f0f8227c13392d4192a0828326a831ee312a0c27b4112539418fd88327c12fe0b7090a0c7ec43bde1e3f05b84d9061a3a1efd0bbe82d7254830b0d049a4c90618020d1d0ad5823ec77020a410fa085aa42fc20b5d0b7582ef46f03166b068382f0a77030d1d057482f8416ba16eb061e859ac1a0e17c29cc0c254c2fd9298186008347411d20ce9052082d7414d6166b0f7d4aa0614820be10ad58f2063b561f6a9640c30ec69030c6b1240c2bac17c138818bcd8a20610d60ceb05f0482062cc20a409f80c20043f620bff0b8f85d7c14fe3301864082dc47a031dd31680c2f4c176535018fd885ffc143e1dbf05b84c4063dc60bff0bff8f0042efe1f7f067f8587c177e175304494f0063dc60bff0fa982b4c3bfe1f1f0b3f85bfc1125) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165b192ac76ac3b0e2f649e2ac2c3471292c558ad2834742ffe175d061482d7416320943045c834ba6f2b15a5045c821a41a312b95840085ffc1a1a0c8d0f46854fc17be389513b288a52632b2e9518808fa56552a1d86974acea545ca22f1505e14ea5611f62a958ed587dac3bc12295950a832042caa16d31c1082cd2712b15a51d2c82a2c7bca098a9f8ac770c5e2b0d070b3585bac3bc13b158ae582f2c3da60bd3055982ecc19621d511a804e45610520c291bd04c4562b6a1de10fb5876ac19761ebb04da85832542b0801048e89d94190216d3041987b4c18660a8b0fe58dee2402b08011dd2856925fcb15a5065c82f2459ca0b190bb9833cc7bcb1ed30fe9856cc136629a49cf2c7b1465c929e58ad285ffc17421e610fe787b1419720bc918b482c6265cb0bc90eac48b96161a3a589e72c289417b12ce58ad287b1419720bc910b24a3962d06099c9872c20041a421f2106404bd9652a21ee29bb2cea441a3927658ad287c442d2a173505458262c3da61fd312b2c56cc1366350118b2c292415612165840085694163217730fb9833cc3da615d30fe985b4c2b661ff30b05826cc190235010f88829242cf20b3105a887ee2774b1773067987b4c3fa616d30ad9826cc734925a58ec685b32734b0c8114d2cd404634b1d5110d2c292419613ea58b598574c2c1536a58aa28870443513aa58ad587eac14d61dab0435859ac150e17870f7d8e6a2514b1e610f6c4c296598a2f2515a28d3125e4b0c0105088584417ae23250aa2876c2464b35f90f714f49618021ee317a28bf14142216110f08877c417e20bd705cb87e143b6217eb040d876ac10d616db0ec382dec2c3a24450f7185c147f8b165304494bf1618021ee315a28b314698a08c50662829bc3f0a0c150bed820ec18761dab0435831ac2b56081b057585f842f620bb10ba085f4414812cc5900287b8a698b34e91fa28c1845ff21e1d0fc28d1127e8b154514224bd162bf2248518228d814568b1ee30ada8291460c2161d0f0e831b4448a0cf1108287f6c107617ab0435829ec1036176d1922c29442f61224594228c1843c3a34458f848e112488b1d5304494e1167f6221089422cff047ff13045860087b8c142216110ef882fc417ae16f10acb829143b6217eb0ff58206c3b5617ab0435879ec3b0e17fb041d82dec3c0e161d04498754c13da0c1504128dda2490b0c01053c8d814142216110ef882fc417ae15450ed885fac10360a1b0ed5821ac2cd608fb0ec38781c2b0e39a89082c7b8c118a0cc5060a4d8163dc63c050462833142a8a2205964083052780b240505788d3a45ff124058f71855147f823ff91002c21b446f13ff99394820225ff31ee30bb88c1842c3a1e1d0eb687c24111230f91bbc4d7e62fd6081b0ed5821ac3b0e0b7b0f038c4842c3936f9868e856d43c3a1d7b0bd5858ec17760acd0666828f43f2938f9863d85db251f321c11fbc4c3e643821d531fbcc92847d412f7984a982f0a6ef321c10bf0892847d4209ed151848de660c21e1c9ebcc94842af52d798f62832e417920b190bb987dcc3da615d30b79877cc133216589d3cc24742ee61f730f698574c2b96084b04ce82a5411e92879868e826f42bd120798b9a8e9642d2a0c809bdcc5cd44f730a9504ce4eee617c20c010ada87dac11d60ceb0575876ac2f56086b0635856ac14f61f3b0bbd829043c3a16b505ca85db24573091d0b69820cc3da60c330bb987f2c2c3220b98614826727e732d0105e54bce62f1208089b9ccb4e41012161b0ed5855ec140e24390b0e4b4e61a3a1dd10bc4858742af60b7b0bbd876ac10d60c6b0f1d8761c3e76090716ec488e63dc63c39858d859ac687308470449490e63dc608090f0d8246c163617ab0435859ac12f60afb04238d904178625691cc04b766156a0bc312b48de6273b316eb0b358341a63b31d5504ce487661002091d0634829a46f4126d98f6985b4a75b317730fb987b4c2ba616f30ef98868269b3178916484936641b20c809c6cc246c101128d98bd082d0261b324210bfa483663f62082912ac822842f42091905b88cd6646d2177291acc76ac3e36260896acc7a0c3ab135599b2082ad24ab308290b4a8228412322a9905a04f9662ba61632972cc32046cb31695045085cd274b30b21152cc795416693259840082c3414aa24291ab482cd248b3086b057d4e166178628598be18c16613062050902cc590c16b93f998bd482494147137998ede87b524f331ee310e082f0c12a622c10f3d8761c4ad20bec92cccf8c43c1539998b0e855ec3b56161b0f8d82124101136998ed5855ea4d330b41058c8aa667b521632994cc57b417c208490fb58d2663b561f1a924cc56cc16e138998ebd82dec2ef617ab0435831ac2c761f3b05758241c732216b4918cc7b543b7a0bc2968cc5a443a9935198f7187ffc118a0cc50b4f85b9c189e1e45060a898662fb62089041d4a8662daa1621110cc781c4c420a98960cc8d444ad1341984358781a4833161b048d876ac10d61d9b0fd582bec6fd32351167849fa610a20ca904d885fac18361dab0635823ec3f3623510b4c4a7a618f6157b17e4487a6179216189f74c31a413a208209b74c20042ee60af30f69830cc2da6158b13348320269d31e451524493a612a209b09c74ccac4133a0a8b0f698572a7ed30bd317b4c2ecc16e13769868e87b8c2b6a17ed04a98818246d31ed30ad94f5a615e60c330ac54d5a62d2a296092b4c7b8c72d30bc314b4c550c112531698eac885a647521f729f34c228410521e9105a0499a616421555069a4a9a62d5a2da89934c76ac44d31e7b0bf64f1a62a861e0c9634c24f416b93469868e87b8c46a217c305e18790c16ba0c3d044985a643b0e1dab0ecd4cea6172209b091d4c574c3be53da98ae987dca5b5317ff0fff896a617c208169cd4cb9442f86255105e1486a653c22e510be182f0c17c21f6b0675876ac10d61d870f438954269530c010ada8288417c21f6b1054c76ac19761ebb04da828324e530bff0bff85dc46f92) (ReplayFast.packedGroup 6 0x222d14618eb6415e61fa104ba830cc6486158b04ce85954548120238628829027f8708290b4a82d026f870ae30f51828b4157d2bc3868e87b8c2ffe0c83146187f3c130630c30f24877941012161b048d82c6c3b56086b0b3582a1c15f6084717288338c16ba0a6304494a30e5af215a49861c7b8c13062e43047d833ec15f61dab0bd5821ac3ed61d5b048d85e1c1012089305528750c1a721f590f704b90e1a3a0b5d04a18e20c40852a43936c83202648708010ae587f2c3da60c330545820cc54821e5506404810e3dc617ff0f1687edc547a16a5106e834742c36155b06238202416721ee10fde833ac16a6086b0bc48206c2a8a0bb09d41c76ac2ab52a838bb987dcc3da615d30ae587cac185627dc9c41c5ffc3eb216d91e8182024154a0d390aad876ac2fb62e031181c78b43f6d3d038f718786c163617ab0b358756c108e0d391f01c5a9411252e03855285514182926038bff8c5b43f6e0b4911ae83434191a1e8d0a9f82f7c5eba222d0fe78db747e5a0a8b0b4587b4c2ba615b30ae587cac2c660c2b169e8bcf41a5e39bd05d08598448fa1545187e876ac2fb60a0704698e3f4497a16d9127eca1c4101138fd9bbe8b2f45af930fd8400830042b56161b13de4ddf63dc617db050383054597a237d85528f5f67872080896bec200418021ee3047282d6411260b870bc385eac10d61d5b0fd5858e414820ba90f608246410520c80923ec200418020afb0f7d821ac2cd6091b053589ef610120a41054487b046a020c81041485a5415220b409cdecd2f451ba223d0f718fd743b561d8704498750c3dc216eb0b358341c60792cbd8ea18c0f2697b20dd159e492f612360b1b0435859ac15f6084713ee4bcf62b4a08b9058c820a44a912b3d847d8761c4fb9233d8bd5823ac3dc12d3d8f30824743dc617ff146e888f4787a2c5504ce8de541a5e1d43151ec7b8471821f6a911ec837411f53c3d9c1e8341c2cd616eb0f704e0f661ba27dd181ecb9442b85203d84d883054103637dd8435820ea4fbb091d068e85b8c3dc60c8304c182d741126093d04c9826743c260c29054a85c8c2bb936dd848e85b4c10661ed3061982a2c3f962cdd8b9a82cd4152a165504ce4a376620230dd8ec3883763b563f5d8fb587b825ebb1773057987b4c186616d30ac58fcb246bb3a9d1fa289a246582295d10e08f27252bb21c1068e87b8c2ffe3e9d0bf087dac11d61dab0bd58761c3cb62f9d0fe78a1641a3a16bd066182d742fba3ce497cec20042b4a1ec5065c82f24445a17730fb987b4c2ba616d30ef9832043f422e9d0eac4fa7653ca2e9d86418d5b26d3b15610ef049a762d2a17349d4ec7b04423a3f4517b68b272793b2e5105e14b276713a1dab172888c72713b0c010fb58281c2fc20a6114f28290419061fab0ee1821ac5b11231d8600856ac3b0e0a41188082984178639d90bf0484762ffe0b831fa2830245eda381d1116895b43f9e0d2f0f3085f8464aa1f6a9c0ec7ec42b4a091d068e85ffc2ee61ed30f19856cc17e615cb05b888bb416ba175d04ce859a475da153f05a1834bc11720b250eb0828e275db0b610baa85b44104122ed8ad285ffc12861e430697854fc11721fa90bb082c9414712f6d8600823ec3df61dab0b3587dac14d63e5105204b5b62a8a27289ab6cb9442f85256d8ad2822e47491296d8b3085f8262db08010ad2824742ffe24b51a168271416221649055882acc2d6609b30f698574c3fa616d30ff98572c2c66160b06798262c445a1fcf1f9688cb4595a0c810f608c8b458aa099d049e8de542cd20d2f048c82d0c3b9222750a9f88b9417bd2cad848e820a4446a17a10ebc8267413ba0b409f96c20042ffe0d0d064687a342a7e207905ef48cb61002091d14968ffd41902223504ce4a4b6123a1ec119168b634133a0c29048c859e418d21fb89916cd7341801222d8ad2832e417920b189a16c20041802091d0bff8bf94572a23d50fe78e3d479ea330d0f6082804459a099d16c68d73611f60afb0f7d876ac10d6166b0fb58246c14d608090520879242cc21de09166c20042b4a091d0b7182ffc2ffe1fff061482c6412321d650bd28299418d215c105e087f0419620ab30b5987acc13661ed30ae982f4c3fa615b30b3987fcc3e560d330b058212c3d961e4b04c58d4043b121fb90630879e4114616dd04ee85c8c1a6a1e130ab685bb42e1a08f496c6c30041a3a093d0b3482d74123209830ee4892343b5615ab0b0d8761c148208091880859843c923f149246c30042cb60a070ee18279462020bd90bc38598410d61fab05204cc361002091d068e8ffd4133a093d111a832043ba60bd305d98d404151208090b0d8246c16361dab0435859ac140e0afb042382d74620209830ee14ffd62b4a17ff061482c64123208b905d4834bc7dea08d3172882f0c140e1dab0b0d8556c65e93ef5867d82bec2f56086b0ead8246c65eb0809055282ce279eb091d1fba8267442ea2c549c7ac7ec42b4a0bcb11aa8c7527eeb17ff049e8de54446a0d2f05a1854fc7d6a1ec10b34824643b9231751e2a82f7a62eb227510bac23ec15f61dab043587dac123608090f2482f8244eb0c01068e82d746c82098319da85984148215ab0fd5876ac10d60a070bc38c4042f8533b594da85f0c13ca310105ec8761c3b56165a94dac341c2cd616eb0af04fad610020c810ee982f4c176635010544820241636166b04238bd92496b08010ad2824742ffe0c090aa48bf943f9e1e6115ca8c654752a28d518ea88f5458aa099d111a832042da61dd30f6982f4c15660bb31a808a8d6149217510658488d62b4a08290f8882c6412321d650532829a415620ab30b598df563da615d30ff98582c67ab1fb90b3c48f562b4a17730679880543da61fd30f888959263ab08010ad28572c17961fcb0f6982f4c18660ab305d9820cc6a020c81052487c44156128d5840087ec42b4a091d05008805458aa355504ce82f2c46ab3b1505e9829245ed13555868e85ffc127a16691bca82d7412320d2f04c18772479ca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22ba9eddc347455761f63054387a1c3b56086b047d820ec16ba0c150b218209469752abb8bff8568c45770abf1e5dc325414aa259a9a5dc56d42d0e1e870bd5821ac2ff61e07179dc760c2b85373b8ad2824741a3a17ff0ace85d742dfa3c5b0fdb8761419422a3b05d78bdcc14fa099d0ae5887ac3da60ab2951dc5694123a17ff04d187d8c150e1e870ed5821ac2c36099b042d8556c2db6083b060a85b14184a0825040487f3c2b320a89065c8fb6c133a0a7d18ad4fb6e100215a50b718572c17961fcb0f6982f4c18660ab30af982ecc3de60cab04198d4043c261649043087a0c19620ab104ac855441a2209990f82832042fb21ec104f44c56e2ffe2f5d1b6e8346416323f2d05d485f242c72254906974f16e2ffe08ad052a82afc192a259b053e88fcc15161ed30b698b66c73362b9b8ad285ffc175e098517b94b66e100208a114b04966e71d2091c9ccdc268c3ec60a870f438561c3b56086b0b358586c2db6083b050d83054184a080905e885c1416f209b0984dc5694123a16e30bff85a1472560c7d0b3e829f4133a15cb0ee582f2c2f961fcb0f698574c17a61fd3061982acc15160b4b0bf98332c17661ef306558752c10661e131bf587edc4dd608ad052a8e9aa6fd71fb10ad2832847bd60b7105a8886927bd708010ad28592419620ab10fa883444190121eb8ad28e3d42c920b11055849bae2ffe154514358a9ac3b5615ab0b0d823ec66d617b11cb58244410121f910bc882afc175e0c950b3689cca66d70d1d050d8844c2cd61fdd0ac382b8a72d70c010bff85ec417621dd105208295418a23a6b9aa48cac254d70d1d0f718281c150e0ce305718294c3fba15c29435c864c7556290b11d54feae1a3a15ab0535876ac2cd60a870f7d8ca4a47570bb118a5855443b560b0705438338c15c617a305d182e3414aa26ab8ac687f3275571fb10ad287b8c2ffe15b50f1285a943d4a1e530aa9834bc492608b90bd4821ac12361ffb0f03820242b860c090ec182dc4173235329c95c20042b4a17ff1e3987edc6be608a10590832042da609d30ee985f4c10661ed30ae982f4c3fa60c330bb982a2c105617f3048587bcc19560c0b0fe58551447e6218b05d78892c79961e250b52834bc117217a90b0c88ae417921f830f4c820e27997314b0ed587dac2fd61edb0bed8281c150e17b105d8830541a1216251aa58202472c61ee10b6c8a14a6a97091b125e821ac15f627e298a5c347411f6360b172882d7443260a630bd8834247665224b8600824742ffe175d0b7e826742caa1635064a82afc3d460ae305438561c3b56166b0ad58586c1436358b8bd882ec43f220c5112d1820224317091d0bff829e42f723f0b0bae8268c2dfa099d0571859542b0e16350b358325414363245055f4fc2e2ffe290b0f1285a941a5e17a90bfc85544176217eb10c98942e3b56390b847d8b942521738b31ae9830946c161dab15054d82e1a3a08fb102c8e02a541715b50eb587dac2fd617b104288902e2ac21ee09c05c34742c3608fb0623820245ca20b5d10c98298c1762178905a948fce2ffe08ad1aa4890a26be717ff17ae8a2cc59661fcf069785a943a86154517b982094182a17db061d876ac18d608fb04838b9442b8609831ae9822b44ee52f738bff8980c175d27738600834742b6a0825060a85f6c3fb61dab0bd5856ac2ab608fb04b5858ec16ba17951e99829042cc21ea9042885b0278e70d1d0bff828c419422f5d145987f3c6966164504128b2cc1a5e16a50ea1830542fb6083b061d876ac10d60c6b047d87eec3d0e090717288570c130635d305ae8298c45671f630ad1826b2596725230ad24d2ce2ffe316d05d74e2ce104a35d29459c569419720b19068c87f242f9221d89399c7c8c3a993b33860a8df744925333385b082b4410413d338f7482ce25a671f4d0bb14d4ce3d321f610fec4e4ce6dba0c809499c7b8c44661dab0abd858742ca61ded1d19c924c1012323384358246a44670d1d047d8311c6b820b5d0b218298c16a530338f7187a943aa608091ebc858724fa734d91ccc4ef4e2fb60a3b0ed5859ac6b821f7b0b0e4d74e1a3a1645060a85f6c10761dab0435823ec6da72493053182d7275a708010ad2822e42f520d1912ac8a90c2ee524d385e98774a71a70d1d0bff8f98c792617710f3082894772636530ed58216c11f62e51150982d7462a6086b0f438df0a62a7095b041d8776457260c149b29c596c2fb60a07054387764182a27e30b5282bec3b32086b062d4a14e2b560a6b0ed5859ac140e0a870f7d89f8a7727098319c94ae4e2d4a1d9899c9c5ffc3c5a0a2d0fdb82afc6d4a1f910b6185ec443270d1d0bf58286c3b56166b047d8561c65270b5d05318338a792717ff184988c0a69271dab047d4924e15f61e8717288338a61270c010bff8e04c3b5615ab0b0d823ec3b0e080912098844c5a2717b105d88774414820a2d062882afa4227081b050d821ac2cd61e070ac389f8a5427164305318570c19c61e071a09c21ac3d0d241397f18347270271f6b0bf585f6c140e0a871df14bf8e13062c6917b149f8e6dc61ee29df1c7b8c17622ae30fd5829ac10d6166b048d87bec10121ea50f70830542db236e397288338c14a615c29571c34743dc6396304048246c10d60afb17288338c14a60a631da48570a5ec708010ad2824742ffe2a8312b1834bc1172256d1c8a82c624ac717d915e14e58e18021dd1104087b8242c72e8904234f98e2ffe1e2d0fdb8e68c44c53a63850d859ac2b0d326384358a48244c71ee31a318224a58c71dab1f914d18e180217ff0ec385e1c108e1dab0435859ac2fd61fab058d828b410120abf0bd882ec418a225a38ee882902734717710f308da945e463f230ed585fac2d36165b058382a1c51463ce50b6182b8c17461f910bd84a28e180215a9066085ec27e4728c10f714bc8e3dc609830b7e8e30466452b23867587b8266470d1d0b2d82a1c79ca163d05714948e117217a9068c4a48e15c638c105434848e2b4a091d0f62832e41792) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x241f0eb18c07a483f1ee30b7c8dfbc18f1301f8f718911418393fef9bf787b8a5fdf0c151bf7c3294112527ef915785ec277df15cb0fe587b4c18660a8b041989bba6bdf17ab05c3497be1a3a0809048d821ac15f63eef867e82d725ddf3c3705204dbbe3cc21ee09377c2004190230e5134e4cbbe3cc21dd89177cacbc2b6a3caf0ae189dbc62de172906548760c50de0bfb0ed58f35a4edf16990ecd82e6c61ae1dab0bd58586c10b61e5b0404876645149316f8ada8debc1012326f0f94829843b06233d0bfd4c9be50de3cd70ed587dac2d361da9056c87b8250df0a990bcd8c35c10d60ad915914debe18020d1d0ada8586c12361dab04358766c17f61fab057d82a643b060b5d0f9482ba4148136af9e6b876ac3ed617eb1957c26c4455f09090f704f2be140e1e070683876ac10d6166b0b0d85e6c2dd60809054c8f35c765f0a610f704acbe1a3a392f0b4c830f42c7a15c31ffb8781a725f0d1d0bcd87e6c10d60c6b0f038261c2b861fdd0fb14a8be2ffe348f04a28ce3c175e1ffd16ab87f3c1802091d068e87b8c73ae175d05548d65c2d320c150ecd82e6c2f361f9b0b62830943b5617ab0435831ac2c361f1b05ad8311c16d60cdb04fd833ac3c0e0987040482a247b2e16411c1b826742caa1ee105d085d0411822e4f0ae187f743df20c7918a7821242ca61f6298a7c5e243c0a0b529f27c2f444fd12e4f8ad285b8c2ffe1d430561834bc3c7a1f390ed182afc192a1635054585a2c3da615d30f95855cc3be61e1306948b562671f0a790ffe8a23a7b1f09b30fe98262a6b1f1d4305b482a643b361dab042d8556c5d1f15990f1c4da3e716e0cd90ed58281c2b85328f8f6989262451f0abd05458b23e3da60a2a9a47c31f4128a2c371447cc1dc79ee3f0e9047c7f4c13653f0f9587876ac3ed61edb0bed897da561f0c01068e87b8c2b56161b0f8d8e7dc2d52163d061e829046fee15c305298254c441e0c151ffb820ea441f21f7060082a6418420849040485c243dc20ceb1ffbc21ac3d0e1f629bfbc581c120e0d070bd5831ac2cd609db061d85bac4bef2af7060a4e7de6b2e1699060a887de1736179b0bd5821ac13b60ceb157bc589465ef17090f7048bde19a20a049e7bc30043dc608a904c18d65c182a0a250b4c8766c1736179b0fcd876ac2f56086b0635856ac2c361f1b042d8796c3c0e087b04c3820242b861d4305298254c3b3215d90b308290410921dd1067187d8c3d4609ac983bcfcdc40ef3db70ed587dac3b3617db0b4c8305411b21ee091dbc5eac2b353db7868e823ec16ba16431d5b8305410763597043587ca42f363cd7054c4eade716e16990bcd821ac19d61e070ae185b643dc138b7866c87ca42b863cd7110c4fcde18020d1d0ada8c35c2d320a991d1b876ac11f63cd705ae87d042c861ee1047585bac2f56166b0bfd8341c5e753a37860087dac2d361da91e1bc7d043dc12c3796ab8e75c72ae2e969c1bc56942dc615cb05e587b4c17a609730af982ecc3de60cab06948d4043c2608610f418b05a73af15b5186b85a6415320ca91e6b876ac3ad61f6b0bed83054184a240a9e6bc30041a3a15ab047d8290415d20b5c986bc34742b6a1d9b05cd85e6c3b5617ab0435823ec2ff61e0718cb4b55e104a17291acb8305272af0aa904d18d65c182a0c2504128b65c3b560b5b0b4c82e6c2f361f9b0bd5821ac18d60b6b066d833ac10f609870fb18598c18f21ef91ecb8594410a209ac9ecbc56d448152d978ecd85a626b2f083b043585e6c2d3129978aa887c12632f1d8305ae8590c2b852e979e4b8268c15520ae304c3831ac3f3616989e4bc34746ba638b3138b82b8c19c61779053185a6416ba34930ecd49c5e1a3a0a871a5d876ac2c8608fb05ae4b45e100215a50ae582f2c3f961ed305e9830cc2be60a8b0f79820cc3c6a1e55064087e84582f1d590aac87ce413313817848e82ffc133a097d0ae587b4c3c5537e78ad2824741a3a16e30bff82fa461361d6f06528cb1c634e0c7d0b3e829f4133a08450b318eccc492615cb05e587f2c19c616c5043587b4c17a60c3305438561c12360ab30af982a2c17660cab0419876ac2cd61e1316cd856ac16b616db050d8819c7b760c2504128567410121fcf0544832e43d06350104308756410322a3b1cb587eda40cf0c010ad285ffc175e087904c285c14160a21eb061087edc1482396b0bd882e44101131a78bff8aa9c190a0b850fc28bdcc19421fb69553c5ffc7a4e0ca116cd87edc2da61dd3041987b4c17a60c330545820ac19561fcb0bff8892c52163ccb05d74f49e100215a5048e85b8c2ffe36dd15cd8fcb41516168b0f698574c2b6616f305f98572c3e561df30f098598c766624930b6283094104a086b0fe78246c19721e83040482a246a0208610eac825643f9217c904cc8267419022549043487e0c2ec20ba5051c4cb1e2ffe08450b318dcec468e0ca116cd87edc2da608ad0f6982954157e0a8b064a88fcc14fa32b091a3c5694123a0d1d0b7185ffc790e1d8504c287edc175e08ad052a82afc192a1e35054585a2c3da615d30ad98572c3e5608b3042585d2c18561e130b368f61c16ba093d04ce859f45cf53d878bff823ec15f61dab043585f6c12360c1506128209410121fcf054487a0c6a020861047a4f21e2b4a16e30bff8d1ec57362f5d1b6e829e47e5a0a8b0b4587b4c2ba615cb0f95822cc2e960c2b0f098901c5ca208fb067d82bec3b5617ab043585f6c3ab60c5b060a820943f9e1599065c8c56a480f091d0bff893ec4bf6099d1efd87f3c104a0c15041d821ac3f761e8711594f7ee2b4a0cb90fe482c624bf70d1d0bff856d4127a379505ae834bc11f61d430ed585f6c17f60a07060a8570c104a1d82927dc24741a3a17ff0ada828c4115a0a55055f832542cda2e7b04ce824f46f2a0b5d0697823ec3a861dab13b982fec140e2f3a973dc20043f620a8305918b8c42bba1d4d0f20828241321347b848e85ffc18fa167d053e826742b961ed305598f6ec175e21eb0fdb88eee115a) (ReplayFast.packedGroup 6 0x1dab0435859acafc16b11928587daa96230801048e834746cb23a592870832046dba0ca1121482a54192a099d0edb824f4165a32c1172882d743d460ae3054387a1cdc231dab04358d70416f6161cb308c23441901461198108f3043b5608fb18f885e6c3f36086b06358781c130e39a8b608c5694123a0d19048c832e416520a950f6e823d2d0231fff0bf39c046131a501185f0980463ed60ceb0b75876ac10d6166b047d95f863b0e1e8706838e6a2f7c308010ad2879542bea15c104e0834643aca0cb0bef0c2c64bbc30a2904ce5b786104a0c14a6f0ce9644ddd75e18bf58306ccbc31dab0635856ac11f61f9b1bf4527862b16254906198228415e60d18bf70c5fac18361dab0635823ec3f3623510b4c82a643e526ae184548f35a95c317ab0ead5cb861a3a1ee30529856f411857ce18600829043bd223b705d55d38610020a010be489bbc7ad20b18ac70c20044a923a5906405c3867ad22cb2a870c20042b961fcb0f69830cc1516083306408e9643caa32bf069b5ed86438217c2adb0c2ffc2ffe15ff05d385f5c3d1e171f0f8f85d7c14fe167f0b7f87dfcf34275a10bb88300419a66c61047282a94114a0cfd16df823ec19f60afb0ed585eac10d61d6b0fb58766c2cb6159b062d87c643bd21d990540827647b2d6c61867e8b6fc11f60cfb057d85bec3df61dab0bd5821ac18d6166b0fb58766c11b61edb0bed831ec2af6089b0acd8756c180e0a47062d85e1c3eb60a6b0f8c8ddfc3e864da12140830029b4349410f715d68619a65ec10472966828b433bef04ce5e686111a3cbeacd0c2ffc18062dbf041f823ec19f60afb0f7d876ac2f56086b0b3587dac3b36165b0eed8246c18b60a6b0f8c820241752420105978766465de0c2f0f4185a0cb142173f04468cb02b1430c01048e85b8c17fe0b0d0f7082984148229810f6083084134a176f1b578264c14ee1e131df7822ac133a15d3052a87e0c18c6162b055e5b48610020c01048e87b8c17fe17ff2720833243ffa15ff05d385f5c3e3e175f0b3f82bfc2dfe1f7f1e5f83434111a313f0b9f92b0419a65ec104728b6fc11f60cfb057d85bec3df61dab0bd5821ac18d6166b0fb58766c11b6157b0eed8246c3eb60a6b0f8c8202484020c09059787b8414c209090f848798414822981061787b0418420c7904d28dabc19f21d53053b87ebc183a3bef0f14858a4165a099d1f8087afc3ec20ced064a8e0fabd832dbf047d82bec3b56086b0fb585f6c12360c15197b82022958317713e608b6faa5831ee304498d70416a57cc1868e87b8c11f60cfb057d85bec3df61dab0bd5821ac18d6166b0eb587dac3b3608db0f6d85f6c18f6157b044d8566c3ab60c0705238316c2f0e1f5b053587c64620209bd1bbf87d0c3dc223490600915042cc26280a2a0c30043dc63d970540925063bd208930ef68598c16a541418f498784afc8315b50ec157906154a0d38b720ccb0446a14e4185ff85ffc94820aa704d382e9c46a2098d1960529061a3a0bff0bff8a2fc7b7e0d0d16df823ec19f60afb0b7d87bec3b5617ab0435831ac2cd61d6b0fb585fac3b3608db0f6d85f6c18f6157b044d8566c3ab60c07048d8316c2f0e1f5b053587c6462020ba904de88414cb020bbf04c6859facb031ee305ff8c9fc111a098d0aff85f5c3d1e175f057f85bfc2e7e55012a4085dc46efe0b2f11a483004182a16c50f7082e84f9026281852090a0618422ffebe40c569417fe16410b308b1fc48fd5481840490804180215a5048e82ffc165e1ee105d08298412121e610b848290453020c2f0f608308418f21f3904d8833e414ee1faf1df787b14133a1d59052a82a543be63a310b1a554062caa4c0104048dbbc2b4a0bff06178cbdc84020b2f0fc187ce43dc215a505ff82e8414c2090914c0831e42ede0cf90fd787b143ab20c63199f50806180217692e00cecbc14816c018b698320298030bff0bb88ddfc165e1f830f70830043dc60ba113ff8598414820c2111a48bffe3dc631c1042449ffe10020c010ad282ffc2b6a1561061782a042c821f390ef482294182a16c50eac857cc3be61ed30ae985b4c1896168b0640858d4166a176118608c3943eda0a7717bfc2f441091377f8600856d416d21769055287b8418f20a41060a859842e821599069c85d0c3bda16250f7c8758c2b462a7f8bb68307264ff0bff0bff87ff43efd2c7f84008a1fc1239247f861787ce43ab1287f8af9877cc3da615d30b698572c2d160c8104ce87954152a16349edfcfafc537d2dbf85ff8e6fc3ffa16fe9cdfcfbbc1a3929bf99608c77a637f30e5152c89bba7d7f0bff1e5f85bfc15a627889d5fcdec42f352abf960b85692657f30e5059a48afe5ac21d589e5fc347465820b5d04de8e2fe71021f18945fcb8fc627e253f19608bcfe1a3a0bff05ae88d4415fa083e999fc57cc591e0abc9e9fc7b8c10da0c6d050e494fe17fe16ff040187f7a627f0bff04c685a34107d2e3f85ff85ffc3efe080305ef4a8fe1a3a1ee30b8c8f77c2e06203f0b618e122707f16550fc18c3642c69203f868e89f7c3b5608fb1f7749f7e2b6a1f6b05fd87b8415b215829eefcc37c3b5608fb0ec38c4044dbe31df85ff85ffc2efe23510fbf4db7e2e360c88936fc347445be3eee956fc22342c1932df8b528e48245bf0d1d0f7182ffc3e0616ff04c6887043b8530df85ff85ffc3ad61f6b0b4d8236c2fb6157b05038e57c2dfe177f0569826344941395f860082ffc2ffe389f04f8857c42ee2319f0fbf87df410062351067d82bec3df617ab0435859ac2ad6093b0bc3829ac6202259f05c482f843dc20c8d0fa08290415aa1e2092cfc8a7c1829399f8b94832a47b2d319f868e87b8c453e0cd3060a87a9419fa2a9f85ae8ca7e64c60afa914fc7b84180215b50fa0823642ac1389f85ff85ffc3ffa1f1f0b3f87dfc763e25ee938fc5e442f613b1f868e8334c19fa0b5d057d85bec10d60c6b0bc387d6c5c3e1ee0908fc32443e613e1f8f298224a5c3f0c010fa0824242e121e610f84830543b52)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16170669931a62b4a0bff3f94962a4f35215650632942a44f620ccf0fd88569417fe0b2d0b5687afc14ee0a55064a87a142b0a16350bb787ebc1516168b045287b4c2ba62d570ad9831cc185e0b710430996a63cda17110f045e6a63f6215a505ff82cb42d5a1ebf053b82954192a163505458262c3da61fd30b69856cc136630e529985aaa63b561d9b3954c5a6415320aa906548a602f9531d870bc3876ac10d61d9b0fd582bec59e144a9860a9e2a63b5617daac54c2ffca15227b138948333aa1530bff3fd8902a62d5a0a76bf94c2ffc9b127d290bc487e24b65227b13fd89ee4414ed5b2985ff958a417fe7fb1053b82ec4ea1217eabe94c7b8c17fe59492f1482e243d4a712906679fec414ee0bb12494ce3042fd571298efe8a8fcda420c832db05f8a62c421de8af14c2ffcb4520a773fd8958a6199e1dfd151f877f4d8c15a298600834743dc60bff0ada90324cc92155105e8877442ede0a5528e4876ac3ad61f6b0bf585f6c18f6157b054387b842f620c15060e85d04148215610bb69e02417560a6b05ac82e3411c617ab0b3585e8c3d7a1d5b044387becbf220b5d0ab1877f414a60ccf2f208c9645b3670e1059754726180215b50ad5876ec14821d8d356485ec418a217410f70823ace4e20aeab564c30042b6a1feb040d85eac10d609db05dd829ec19d6083b05bd87b8472c60c15060e85db42e8208c10b128568c2d9940c985ff92d243b561f1b047d99d245efe176eb3a4c569417fe168506679ad263bfa2dbea5a4c569417fe15b50bf5831ec2af60bb10bd88307417a2176f0bb682a1414a21faeaca4c569417fe1739057289ec415727fb10597829dcb49216850bb782f44cc930bb104248d2642fd55a49848e82ffcc8921dab0bf582ec42aa20bd10bb7829542f5249e133c48c962c8930c01048e82ffc2b561f1b052a821242aa20bd10ee885dbc148217a90b2092784b1c267899214820cc152a0c95061997e443f960c6304ce58e263b560c6b0ad5823ec3f362cf0a6c4c7b8c17fe4509053b9fec44f620ccf298491a243d4a51898449986263b0e17873f44c76ac10d61d9b054382bec19c650d1057151a26e91216870f438261c2f56086b063582dac19d6083b0fcd9cc22d9130ca90f9485892e9130d1d0f71856d419c60ae33d84876ac11f61d8728688224c1736179b053185eac10d60b5d053d82dec3d462a7ebd84c75ac3ed61d9b0bed9cc264b3e1698a984c77b42f121f8926848338ccba20ae2a684c2a1cea131dab0f8d8761c5ffd4509a3c887ec41a3a1ee305ff9502419c60ae306919cdc43b5608fb0ec38224c14c60b5d0f518268c3d7e1faf064a890a41516168b0f698574c2b66174b05b8879b45a3154098543876ac2b567c70bc04c56d42fd60c7b0abd85ec4eae20c1cb004c7ffc2b6a0ad3397885ce415ca27b105dc85ae42fce1f6724589fec412ce76f123c89f7c43b565370bef8c30043dc615b50ad58761c1126360b3638856943ffe0ce305718598c3d460ce705f385a142f520c9524f0890a2ede31ec31728823ec3b5617eb0abd82ec42f12161cb978c30043ffe15b534089c044fa620b6724589fec412ce57711728823ec3df61dab0b3585fac18f6157b053582ec42f6217890ee8901c418395771a3c8955c4e6e21dab0b6d823ec3b0e55b0b9b8c56d4a6e317eb063d855ec150e17b1060e82b8ceae308cd0bb6555c62b6a61710ed5831ec2af60a87060e82b8c3d46176cb0b8c34743dc615b50ad5823ec3b0e7c71057187a8c3fba08932d38c9f8c2c0e09073938c5eac18d60a7b0bbd8a9faf8e30c010ada9b1c62d0e1e870ac385eac10d6166b053d82dec14360c1d05d885ec43ba24071901185db2ff6308010fd88569419421d851b6e937841516168b04c58562c3da615d30fe9830cc2b6615730425826cc15e64c9105b8556c63f6215a5068e87ffc16ba44b104b3832843b0a36dd26f082a2c2d16098b0ac587b4c2ba61fd30619856cc2b9615730425826cc15e60b712ac898a442c920ce70552832c42dd21e6314cb512c63dc668b118a58224ad16323490f71522c63f6215a50fff82cb42d5a0be704b382954192a0ca10ec2858d41516098b0f6987f4c2b6609b32998c2dc42c9243318b8882ac2fa6308010fd8856943ffe1ffd3da88259cb8620b2d05f382954192a1635054585a2c13161ed30ae987f4c2da615b30639826cc61ca0b710f36859242e22459105588320418ca17a10f04570c61a3a6dd1054387a1c130e1dab0435831ac2b561f1b047d8201c3c0e1f9b0b4c82a646b8247d105ae8f35c177a1f291a5d51f4618020d1d0ace85aa4187a0a410ae185da4184208c30f5282122dba30ce30571967443bda65d192b094344d7221d9aace8c34743dc652d10ed58766c2fb60bfb050385a64a1a2163d057d821ac2f0e08930f528294c182a368f3f208570aa5a31ee30ada823ec3b0e50d105cd85e6c2f56086b053d82dec183a08930bb687a943d462232a868c34742d326951054c5fd461a3a17eb060d8286c3b560c6b0b35823eceaa17b51868e85ab48f224a510ed5856ac11f67151060d8286c18d6166b3aa8c7e6c2b0e1699054c8338c15c669518fde858f416b971518600856d4176217b10ee88290418a20cc10b4c82e6c2f3617ab0435829ec16f62a7ea528c34742fd61d9b0abd82c1c150e17b10b4c8307415c608cd0b1e823e417457851868e85fac14361dab0b35823ec2b0e0b5d0f5182b8abf2309d30be98574c3fa60ccb0ea589aaa8f2317893dc8c2ec42fd66b918ed58d7029723157b05bd85decc7231dab0435831ac11f61d870f438241c735155918ad287a147bd545918fff82cb417ce08d10b8885cc2e323157b1d7882deac3231db7059689f4afd231f830434820e43c3217c90f4c55a46123a1fa90bb0878643fb20a390f4c87e0c3f92099cb148c20043f6215a5384885cdc99231649065882ac41a220b110b048282419020bc136085c246100215a5048e895b46f2a08b93ef0832029e230be10fb5833ac2dd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35ef04bd5fd1610125f458b0d8246c16361dab0435859ac140e0a87057d8211c73514b4585d98934ca68b15b305d987b4c17a6177305e59c2429a8b2a350ad25d516156609b30f6987f4c2da615cb06799c242928b0c0105a182ce455be16210b6a5f9163dc616ad0b0e855ec3af60b7b0bbd876ac2f56086b0635823ec100e1d870bfd87a1c49260907172882b8c888a09c314b49cb82888b0d1d0ada8e942b08b08010fd882c346dba0a55192c82a2c2d16158b0f698574c186615b30b7982fcc2b961df3057982dc4ad220861064085a54fd2217c912cd85a0c557d75858b5693862ab0b0be93fdc5961610f20d04a2c2c56d471f179858ad5876ac140e24a11d525c61610021e6d0b8885cc43c1208d10bd0832029d0b377106405da1617fe1fff394285bfc142e0ad304c682ee44f117285bbdc832142bca0be5067292c148e0a48852242979e4128a4f04a242c2ffc90f2098d0aa2829da910b0bff0fff9fc142c2e1f0d0ef35fc1617fe098d044685cfa9e0b0bff0fff82d9c131a0ccea382c2ffc3ffe0a7f04c685f9a960b6d050fb6857b4fa0a2dc1373c5f4163f6245050b715b4163f6216e33d3c95fe4175a45058bd687eb417c61e3f05869a8143c8a178505db855bc14aa0cd105e68232c19961ed30ae982a2c13a631beb502c753ca40a154505db5481617fe1fff06508db749bc20a8b04c58562c3da61fd3061982ccc189615cb0695826cc15e670913df0823842bea0bf50b2a8290aeff3094504a755fe63f626e792d7c91be4108a09450b2287e3c129e178f066882c3414aa71f9187282cd41516098b0f6987f4c2b6609b32ac882dc2e3f31fb10ad285b4c3ba61ed305e982acc17660b710b2482c443e6146f984a2855141a6d5af985ff9f5e486f20b0d052a8551414ee08450aa285914116e1f37387c8b66c2da61ed30545890a4192a6190b87cc2cd41516168b0ac587b4c2ba60c330ae587cac18560af3145982cdc43820be10fb5876ac11f62b3d1ab650de62a8a15b6bebcc2ffcbcf2173f0422825bcd032092f05f087dac2dd61dab0b35823ec3b0e0d0717288bd9417855e7985869fec2dcf31fff0ef382c34128a0b673fd8921e2f4f30bff0fff9d0642fce16173fdc921e4108a0ce7340c87d9c168668790ed5855ec140e161d05b182f0ad0f315b5283c521e63ffe154504b3541e619761ebb04da9a462ff731fff04a282d9adf730b4127dccf9642d6577b985ff87ffc94d249190bf38585c3bce0ad30af687c34dd7249b913d882d9ceb72763904b35d6e62b4a1fff0f428561419ce08e7045290562937315a50fff876142d0a096706738229491d16eb98fff856d4e6720ae513d885ae43ece65e90ed587c6c3c760cbb0f5d826d4b1717cb9848e85b4c10661ed3061985dcc3f9637953c5ccf7ec133958b98fff904e412ce681906739a3a4141a28290f0657ce61002091d0b698572c63b20c80b39cc325496727b39844887e842f922698a59cc9524823173398fff9a0e412ce453905c487a9494723f22a69cc20045b360c810b4a834d28a7315b514f4876ac3e361e3b065d87aec136a41398f068790c10920a0d0ee885b52ec7315b514f4876ac19761ebb311c826d478d14a398ed585fac2d5a0bb0b11cc30042b6a1e3b065d87aec11f609b50f0688d4468d20a0d0f218a862d0730c010fff856d4cbb20aa50f52822943ece0ce7340c82d9cabb21dab04cd832ec3d7608fb04da8783446a2346905068790c3c0e086b0bcd9f8a4153155d9850394a62cbb30c01068e87b8c3ffe15b52c2c9056416ce0ca123ac876ac3cd61d6b0bed831ec2af60bfb0503830542c3a0a1d041285db412c20b4d0ba693d643c860b430aa187d9c11266ce905c385e1c19ce17ab04358226c3f560afb05ae9a3a4148209a90b6053d661a3a0bc30ee187774fc814759860087ffc2b6a15ab0f8d878ec19761ebb0ec38311c136a69190fb39b3a419ce7919054087b8c11261543288c85b541819515984588823c19e54159bd2c830542fb60c3b0ed5831ac11f61d8704838b062f4b30825362c876ac17f60a07294c8550c17861dc304fe9f902d8b31ee30ada832ec3d761d8704da8f1a4112558598fff97c6416ce7d990ed5823ec3b0e235112b48581c3c0e09070bd5821ac18d609db0bcd830ec15321699060a85894d9126ae0beccc30042b6a1e6b0ecd87b6c2fb60c7b0abd8281c182a161d050e85db42c4a0b4d0ba69a264a532154305e18770cb9322351066c833ec3e3217ab0b10826ec121952998f718224c68d27c99922c85e1ab9330bc30ee187df413fa16d9066c85b043e3229813e705a26616860bc30ee188d442eb20cfb257097902be3315b5065096c643b560c7b0abd82874dc32176cad8cc30041a3a1fff0ada856ac3e361e3b065d87aec136a69190fb39b3a419ce42e93c8cc3004d1d20a40b48cc2d0c3c194919b5b49d9a48431511984b18590ca58141198400824746dd27618b70cc2cb49c334b910b0e5d8664cd237951efd8de828c330c010ada829042b561dab0eb585f6cdbc21560a10cc2ffc14fe173f0446857b490317419868e856d417c232990fb58d2a4ded1681986509b3a2903315b5066995fa417c208eb057585eac18d60a7b0bbd967a2afd30d1d05ff856d415ca27b10f5c82ae4165e48e9053b83284d9d2176f38f4821243fa26f6932f4c56d418f6157b2cf4c5874143a0b2d0bb65c7a618020d1d0ada87c6c11360c9b054d876ac2f56086b0635875ac3ed60abb069d856ec13c209b50ab090ba63c1a0a0d054096da2d9d32cb32674c5dcc19e61ed30fe985b4c2b6609b31bf55a3a63fa20848a474c34742b6a16ad0b0e8e6642af61dd137b4c76ac3c760cbb0f5d826d4141a1e0d2db4c76f42da96b698ad282ffcecd2173f0446857b419a66969057289ec43b0a1685053b85dbc2d5a0bd11ccc5a5a62b4a0bff23348cb0417c21d850f428333c2ede6b491b785d9a615a6098d05dc940428cd30bff0b9f829dc111a2970a534c2ffc3ffe0cf505869802414fe) (ReplayFast.packedGroup 6 0x16d304e98774c2fa61ed30ae982f4c3fa617730af98332c3de61d4b3aba82e34a6ea7bd52efa85edc126e1eb7063b829dc12ce15b734b292e442c3a1e1d04f68a3e2bbeb0c010f7187ffcadea44f50f2b8767c14be59f585af8260413ce154528fad67946c121dab1a6c8586c3b0e080912a08fd42adeb0c010f7187ffc192e0a0f0b8785a3c3d021d670aa2967946c121dab1a6c8586c3b0e080912a090f5289eb0bff0fff99f54e06a64c522ba99dd4142e16170aa292e44be8a75850404827b4c1c9677585ff8f4942dfe30610b0e8787413da3ea0a9bac5ab43ffe17b7055b824dc3d6e625504b35d5d62b1a58353dea925d28aeb0bff0fff8779c7a4a173ea4bac2ffcccea17b7049b87adc18ee0a77058b876dcd2ca64c52232599d618021fff2c3a9e1d43cae0a5f04c08279c2a8a36092cf28554469b21dab05e68586c3eda3f5104045e1d6b76a5c34ac3ac30043ffe0c970b8787a043ace15451b04967942aa234d90ed582f342c361f6d21ea82022b76b0bff0fff99f54e06a64c52eda8779c8f8a173eaedac7b8c3ffe7eb50b0e878743eda09ed0eb682f3410121551058d9ead42cd60a171a1c5fad62af6177b0ed5831ac11f61d8705758241cffa97ab58aa28d822b56b08010fd8824749eaa5435054a8325418ea0a750b3a85754133a61350bb987dcc3da615d30b69878cc2b6616f304a58232c14561f2b0459831cc3be6172b0f55832042b1a1669219a82dc42da208210ac482f32866b15a50b71877143ab2095905e4826642b2216a30f0485d943d261e130fd185e0c15796135840087ec4123a0d191459859a4117a0c812fc88274c2fa615d30fe9832cc19961d4b0ae88563413121dccae1ac2ffc3ffe0be71e9287afaa86b091d069a8dba412aa78b8ac1ac5ab4165a1db6a41acc6942b49703585ff87ffc2cfe3d250ff35ff5617fe1fff05f08285c2c2e57d59728895a2cfab1fff2ab28799af7ab0bff0fff877dc3dde1f1f0b738f494156d43d58fff8759c126e15451fa8537561002091d05458562c3da60c330b698572c15e62d9b26e25475610021fb10ad297254c4aa0ca1216a93d542b960bcb22ca87b4c17a60ab30bb982ecca5ab0d1905e09fd5285ab1fb10b4a87e842f920b190bb987dcc19e61ed30ae987f4c2b66163304d982d041a2240d5a6a282dc2feab0cb12faac2924baa96f558ec88c5929eab08010fd885694daaa1773067987b4c3fa616d30ad9826cc19024d451bb8975562c920b70b6aac20043f6215a5048e8f7ec1a32099d0b3482554117a37950640834d42da61dd3064a829d42cea1ed305e997e442be60bb30f7985d4413320b71292ac771412b16255840082ffc18ee0a77196082cb43b6e0c95133491654df2a0c811b7485b4c3ba61ed305e9857cc3de6696527885be56123a08a10fd085f241a6a0b1904aa85dcc3ee6099d0f698574c2d061d8b0b198212c185615dd0f5a82d042c9a1f74a2cac20042b961fcb0f69830cc2ee6083316cd832042f920b18af4ac20045b360c810aaa82cd2ad2b0801048e832842e6a0b35054a97ce43da61773068c832f43f8245a0ae4ac2474165a6895065085cd4166a0a950aaa825548b416895848e8347417fe0c77053b856dc3b6e32c1064a8b9442c6a173504aa8b66c10660c330fe5826742eba0be105ae85bac3c863780ae8ac2ffc3ffe0b0d3de28328411422d9b0b698274c3ba617d3041987b4c2ba60bd30fe9830cc2ee615f305458332c3de61d4b0fe5990542d5a17b7055b831dc14ee0967058b824dc3d6e6965333285dc496216415860087ffc87ca52e5064b877dc161e170f0f408759c126e15451b04967942aa234d90ed58586c14aa24290404832547ea2158d0fb682f3287cb0c01068e87ffc1a2a1e570f778317c14be09e73f7287adab3cb15b50eb587dac2fd6157b0bf0884242ac17ee5852a890a4192a15450ac68d8242aa234d905e687db469216ae5853f85f9c7a4a0bb6a972c2ffc3ffe7f650f3385b9c3fce0a170b0b921e448520c9525c882f9c3c3a44650eb682a24e50960e59c908994442117f6585ff95594aeca167f1e9285edaaecb0bff2eb287c7c14ee0bff1214832542a8a1ebf13948ff0460c25864aeb2cf494156e0c773cb299992aacb0bff0feb8f494162d7965854485dc4e50969658ad2821142c8a08b70f9b82f243d8a16190bd488764133216830b2c59996d4ca16ad05968d0a43b6d6a65848e8f49448520a95064a826743b6e4465042285914116e1f370534887a288cb4b912fa2961963c3a68658eb68202290cb08010fd885694123a0bff0bff87ffcaa4a62a50ae782ddc138e1fcf0bb3830bc145e0bcf0fa482ee415a60b0d1b6e9e7141516098b0ac587b4c3fa60c330ad9875cc189615cb04d982bcce12252c51bf5979e414920cb10558875441312168906408250412321d69065e94a963e7a17f4b152c569417fe17ff0fff832e4f78a0b2705ab8283c3b3e08bf049f82fbc2a7e0b3f0ef385cfc3e920bb90569978942dca642523e292e44be8a08090444830943c3a15af0596888b42c7e0c953d9c8dba2da4b1fa10be48eb64163155258ad285ffc924a0cb93de2922142a7d492585ff85ffc3ffe1fcf0bb382634185d5e25a7128271cfd894e258ad282ffc2ffe1fff065c9ef14164e0a0f0ecf822fc127e0bef0a9f82cfc3bce173f23e299f14884a096eb212c5dc492314425842292e449f8a0c150f9282294194a092f37e282cb4ce72163eb7e2dc3142c394fc58bed820ecc7220c3ab3e2d33a4516547c5b162856daf78b0801048e82c346dba79c505458562c3da60c330ae582bcc9b8b3dfb068c82c64133a17c911505e716100222e5172c5a7163dc61f25060a8eccc2fb6165319345fb1617fe17ff0fff8573c16ee1fcf0bb3830bc145e0bcf05868db74858a52c5859b98b162d5a3d24a162d79e49bc2098b0fe9826cc9a8974c5946185a0c424564c5854485dc4ed0978c58b248bdc2b18b17db060a5a31649424f58a462c79843bc170c58f7185fb41126))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x861042c82dc4149259bd06588310c2d120b510f4493af2e77b1fb10ad285b8c3d060c590f09966f416e21649055885c44173e16452c96566f63f6215a50b71829242e4a0cb10fb282d442d121d93275ec30e43ad176bd8fd88569412b216650ee2832c42ea20b70a55ec20043f62091d21ae9bcf4199216c90f7b8243c163217730fb9833cc3da615d30fe9856cc3be609b3206a8569410c21dc5052c5bcf63f62091d0b7193374da7a553d0fd085f2416321f730ae9877cc3cb20a590f0182d14fb996d3d8b718584c2f7e7dccaa9ec20043f6216e33c1e82d143c3e0a710f3893754ad2a623d069a82a54192a0a750b3a9ab74805a1ed3068c85b4c2b6615cb0640859a47e81623dae1e834647bf678dcae1ec5dcc3ee61ed30ae997ce43be616831b105e0f61002091d0b719f7342c061e030eeb85c74f7ba78dd068c85dcc3da616d30ad99ae7419017bdd84009ab743da616d30ad983204e3ba09b30fe9833cc13160d191116834d418d217af064a82dbc170a592d0b5f5c77610021fb10ad2920d416e208610ee28592412b20cb10ef982f042ba61f73068c5ab763e660ab30af982a2c166a0d350b3a83254fc3a0958a66ec7ec4123a16e30fa282c0cfb9978dd840087ec42b4a091d0b71832f43f824595064082674668216d30ee98780c16061ed305e982acc2be60bb326a282dc410c25254a1aec20043f62091d0b7185a7410460a230ff18204c146e09ff3ace929743da60ab30bb982a2c1696222d043785914b25a09bf064a879343cda2669352ed351466014a5d840085b4c2b660c8135ce981741a32256d05d4831a42e5e1f6f05a187c941672155b0ed582fec140e4f58b02ec33cc15e61fd30619826cc2b1637eb069a87dbc192a08452dced64b4137d6b9d840087ec42b4a17c10fe08346419e61fd304d9920d4be39759d8b4a85f24f6720b1904df85dcc19e61ed30fe985b4c2b6609b31bf587dbc108a592ca74ec24742dc64f1d054e85a743fc60813041b87cfc161a5c9d1b2c9d3844db20a8aae4ec20043f6215a5052a82cd41516098b0ac587b4c3fa60c330b69856cc13660af3296a83202be3b0b710b24832c29e3b0801048e98db4a43a561d0bb987dcc19e60af30f698574c3fa60c330b69822cc3be609b30ac59d874161a79c50b9a8d964199216c9064a9f8742cb20975052c5f8762b4a16650f6287714d799761d86079c3b2ac3b0801048e834641632222d1efd82b242f9243eca90ec20043f6215a5048e858543c2a0915067787e7c2b3e0d35058682a2c2d16098b0f698574c3fa615b306258212c13665bed05b8821842c921d753df6c582415615bed8fd88569414920cb10b44826242be943ed840085694123a16e3387682c34f78a50e10f018240c1a060b0306098278ce9da1fc1064085b4c3ba61ed305e987ccc156615f3054585b2c17661735064a90bb410c26f551a6050bb62b4a17ff2076825643b8a156cba76c2004166a0a8b0f6985b4c18960c810ae0877d2e1db1def0e9f878fcc54940ed8400824742dc60cbd0fe0832048b2a16d304ce87b4c3c060d030e9f87e2c161a1774b1b6c20043f62091d0f808220410220c1104eb8755c11620b0d0559826cc3da61fd30ae5833cc13160d191efd82cd4197a099cbb36c20043f62091d05ff87ffcfb9a16a10f50826842b421d710b238251c3e8e0bc7061387c9c134e0ba70b00831c4879a0ca125e69a4b4133a15cb0ee587b4c2ba60ab30bb9857cc15161f8b05a582cac2fe60b191116877243b8e16452fa293f14972269ad064a85c9c165a592d3c168349cb35b0a55059a5a6b62b4a15b5069a890a418aa0d272c9685c9cd65a5cad050e829b43eea0c830f4182a8c3c9a15cd065887e94ce5a1dc310548281ab95b15a50af6827b410120c25060a87894b65a672d0ee182f0c19062e510eb18256411f616650ed582ac411b6091104fc59cb617060b43061c8571ab65b2c6305035acb62c3a1e1d0af6827b472420809043582c24184a175b056d8924c182a0cf90b02831e2b25b0b2d29c65a4b612aa4e2d069a8562c18660af311168771cdc5b16452808538b6123a0c950b9382cb4f05a0b3505458562c3da60c3304a58232c15e6158d068c888b4117a1dc70ee6859143eda6e18bc16c2c3414ea0d272016888b43b8e164529c6500b62b4a1f7306798574c3fa608b30ef9826cc12b216650f629af363b220ab0a5e6c5a0c3f923dfb10b487962879b62c50ea35f736ba2a4dd53466919342d2a08a10fd085f241a6a0b190bb987dcc3da615d30ec5858cc10961ecb061582d043f62091d0b7194b343b5a1fad0fba85a0ce59b095504ce54b363d6a1fb1048e85b8c2ffe095537ca826742d0615dd0fba858241526156cb466c20043f6215a50b718572c3b960bcb22ca87b4c2ba60bd3059082acc2ee615f30f3982ecc3de60cab068c895b43f820bc10ae0826641a6a0b35064a829d42cea09590b32876943b8a0bc50658960d49c9a0b710f0982bb43b114e4d85ff87ffc161e0c5f3572519363f6216e305ff87ffcf31a15ad05d685eb419ae0b0f060f8317c3f7e0a7f0bf3878fcc58a0bb706509f634df19484d8abd85dec3b560c6b047d8761c120e57d4b7c6d50d4192a0cbf21c687b4c2ee6222d1459876bc2ade0b8529c6d11942bda6e18a1c6d363410017d8d8596832fc192a5434a6c6c5b4c1196558d86409963611a2155505e65e63618021ee30fff94834ad2a590d16cd85b4c13a61dd30be987b4c2ba60bd30fe987e2c19960b8b0ea587ad4c61a448d064b877dc141e170f0b4787a043ace15450b56947d2891b688d052f85ab4e069688d860087b8c3ffe16ad3dea9bc343cae59f50ecf5bc368aea091d227a82e342b1a7eb50f0e96ed414da1dd504aa8a3942ae9630d85ff87ffc2f6e0ab7049b87adc18ee0a7704b382c5ca3aa6e0cac86c24742e6a0b35054a82674be720cbd0f6985dcc1a316e0db26297a542da61dd30f6982f4c2ee615f30f799a59488ca6894a906c2ffc3ffe5ab506508b66c2faa) (ReplayFast.packedGroup 6 0x1d3d059e820b419da0aed0b8687ad43c260c930aba5cb4e100215a5048e85b8c17fe17ff0fff9c94c196208b126a285d943f4a16650eb294b0c192208910fc6831342b661db305d985ecc3f661ed30ae982f4c3fa60c3304b985dcc3f16164b0f1585aac126617330bf98332c3ba60bcb0bc582aac1902099d0faa874f42a7a173d0416820843afa0a1905949294c3c2608ed0b8687ad415c215750fcc820e294a71e830f495c94e10021fb1048e85b8c156616b30f698574c2da61e330ad98232c2b961f2b0ba582dc4133a1d3d0b9e82cf4105a15890576820843c260c810b3682244132a1d4cadc9c20043f62091d0b7198c4c3a7a5a93055985acc3da615d30b69856cc2ce608cb0ae587cac2e9652c305b88267419ba08dd0f269b30c2cda0c810f0987e4c2f261d890ee082f32b52708010ad2824742dc60bff0658822c43aca52c30448856cc3b660bb30fd987b4c2ba60bd3061985dcc16961e2b06658774c17960aab06408267419ba0add046e879342cda1e130bc982f342afa1fc1050c58c4e100215a5048e82ffcd4260cb1045887594a58608910ad9876cc17661ed30ae982f4c2ee61e2b06658774c17961fcd064082cf43f82099d056e828642af96a138fd8824742dc60ab30b5987b4c2ba615b304658572c3e56174b05b887f342f9a0b3d0576826743c260cdd046e859b43c997fe3848e85b8c17fe17ff0fff85a743f86082306118288c2c461fe3040987e9c18ce0a370ec782a7c15be157f04ff87c74113a1de30aff823fc3c2e0ad30fa482ee4131a4b63061f96d8cf6c642e2a771c20043f6208d10ba882dc42b660bb30f6982f4c15661dd336c158b8e604231c8a171c200417fe0cad2061879f4159e1e2b049587b4c3fa616d30ad9826ccfec64ea33071c5c8412420c80bfb1c7b8c9722161d0f0e93a0c43820bc304a98a3e2f6c775630ad256d8e2cee0aad185252d8edac616770aa298d8e2d5a4b9111928842450896d638ad29958ceac71d85206182b3acac746a30586828d417aa08350f9f9a18c156616b304d987b4c2ba61fd30b69856cc1196174b04959098c17fe16450422825f410de67230fb75098e10021fb12c96826fc8586154d064085c4416e21d510fe65618e2f0e2568b431df68ca0c66cc32dce5418e100217ff35d1876cc176615d305e98332c13961dd30640920d43dda658cb5d1c7ec4a5860ab12c96826fc2e2240d4bed1c200417fe4ea30ad9876cc17661ed30ae982f4c3c56090b0ee9825f4108a16450fb7821bcda467f23064053a8e108a16450fb79a28c10dd46a384009030c159e0ca13a91821142c8a1f6f043799c8cfe4668a30ed982ecc2ba60bd304858774cda460c80b451c7ec4a5860ab1065882c4416a20b70bf91c20a43e22157905588282cae472369296159c8e10020ab30b5987b4c2ba616d30f058582cda460c81041487c442af16d238fa8831a418097523a1619688c3e7e5bc325e1820042b4a7ec30640879546ee216652961856cc3b661ed30ae98282c199609790b1887f32b44708010ad285ffc19ea592d04df83254ff867023052494b0c3b660bb30ae982f4c199609cb0ee987bb4ab197023840087ec4156217113fa15ff0e10020ab304d987b4c3fa616d304c5832042aaa1e34ade1c7cfcfb864bc3855987b4c2da615b3296196d0afb8708010ad29fb0c19021e551bb885924a58615b30f6987ccc15161e35064a8764411a208b0bf61c7ec43ba60bd305d994b0c15624d4505b885c44137e6e190fb6829544b6152c38fd897d542b4942c38b4a9b30c9d0609beb661c22442a9a174b0ae985acc8b061fb10ad2822441562154d05248ca3c169540c384a291842fe873771352e57d0e100216d30ad983204ae871fb1241a82ac416220b70ada1c200419021e551bb882344156636510fe65f50e2ea21f30aea1c2954da870cd105e6833b4e3f155438fb5823ac15d616eb0ed585eac18d6166b0b0d879ec2ff6177b0683820243ada3769050e5590e190216952a215190e140e20890f035690e17fe1fff0f23826342f4d52438600834743d9209c9044c5710e11261ee2b621c56942ab20a650f2c5510e14aa1e34b221c20043f6215a505458262c3da61fd30b69856cc13660c8105b88250462c94f8386889bee48b0557838ad2832e493f947838ec487b4c2ce55b838ad28572c17961ed305e982acc17660ab105248db02db070ab126c1c224419017583868e826f4177a0bc2a2c1de3142b4979838400824742b660bb30f6982f4c2ee61dd305e5834647bf645fca741cf884dc317683840087ec42b4a0bff0bff87ffc19ea77032b0185dcc3ee608f30f698574c17a616d30ad98762c3be6088b04258792c19021eb50b86920d416e208610ee29dff42d061fc90eac5dc0e2b4a0bff0bff87ffc3f4217c9058c85dcc3ee608f30f698574c17a615b30ec58212c3d961e4b0f5a85c34f18a08010fd8856942ffe0b71052482ac42a82089105ba875d43d06156cab01c20043f6215a5048e834647bf674030640859a41782483504ce832c4179616491fb45d00e3f620bff0bff87ffc2da61dd30f6982f4c3e161f8b0b2582ecc1716170d0f5a90354effb1fb10ad2821842c920ab10b0485c443b2a1d74b9fec5914108a08aeb1fec2004123a0ab304d987b4c3fa616d30ae5833cc9b8945fd915082672f3fb1fff0ff38c1847a7d49fd84ea9dbf4d5fa08d706878207c10be087f0abf9f732edfb1d450bcb827dc2dde0d1f054f9f732d5fb08010fd8824749d3a0cf539be87c0411021fe104088304413ae15d7041b822c4156609b30f6987f4c2b960cf304c583464445a3dfb04cb8267414d20cbd0ecb834d4170a0c952c9685d5ae6fb08010fd885694123a4abd0b0a87854122a1e9d0b2b833bc3f3e095f0aaf8237c12020c9d069a82a2c2d161e8b04c58562c3da615d305e987f4c186615b30eb982fcc1a561f2b0ef98212c2e1609b30579834641632222d0b57941f42f321f990fba9351416e216493df6541f63f6215a505ff9cef4ed7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x756b063e925aabbd717710af68f6229bd71ee3065685ff42c3a590b04f69e5aab3d75d6b2fb58202485d60a1d0f8497bac5ca246eaaf75c23ec4ac21dab0aa182fec140e68c4a375d4bacb65a2a953c855abae9d167e0b33455cbaeffe64e8aa975c550c43820bc2a175c7b8c13da49cb20755b3ae100215a5048e83324159216c904bb875dcd8860cb90ef98f6a4143160ebb1fe9da0a81d721c1356582f82bed715ed29b5832b42c39776b8b0d8246c16361dab0435859ac140e0afb042395f52a6d715ed3a0c82f8419ca6010aeb5d35acdad732c11728535ae4382590abab5c7ffcc98a752b2cb58779af2d738c10503565ae909a716b2635525aed4d6590ab8b5c7b8c2b6a7a6b2c858b94419f60afb0bd5821ac137616bb0bc3909aaf4d71ee30ada9a9ae140e1dab065d87aec3b0e426b84da8224c2a8609ed0f06531ae3ffe1767223595e0c16cd446b848e834743dc61fff0ada825143ffa4fc52fa2964b410120be7060483254dd56088906128287411ce09ed06488224cb7061d870ed58766c17f60a07054382f0c2f860b830ec1911142eba0c3d0fb182674113217a304aa82ea4451e0d34b755c56d4182a732b2d969e42c178617c30ed582d0c3c861d9b05fd82a1c888a1f6338e58241415314cab8fd082d04146616330f698574c2b6616b32fc5522ae11a27d732bb992f2ac1571fb10b698774c3da60bd3055982ecc9a8a52c305b882ac419620b1106689cff2e657154304f682f0c140e1dab065d87aec136a1e0cba95d030c9b96094f24329cf2cb3e6712b2fa29c82ae25708010fd885694123a16e30fff85914108a15af04b783344d9d27d732bb99fb2c97960c810f88820a411620ab30b59826cc3da615d30fe982ccc2b6616730f95858cc2c160cf3067094b0c7f860b19111a85e842f4a0a6504ce82dc43b121d79057685c8c3c254bcb8aaa9152ae7972e51047d82bec3b56086b0fb58246ce4154dcba4269672c143a56cb300897d14e59559cb84f688b047e4549cb994f8b942e39709a50ab182f6c10d60c86bf65c5b4ce3f26ecb8f6982acc9a8976cb8ed58281aad970a1d0b0e82d8c17c233a13565c7dac3b56790ab965cb3043bc152cb865c9d9b2c5970bff0bff87ffc3efe0bb9040b5332e17fe1fff0f8f82ee42dcd44cb85ff87ffc131e0bb90eb35232e17fe1fff0f2382ee42f4d40cbabc1820bafe9752c31f9c9092ade9708010ad285f043f820cb10eb294b0c66b20d18b5a5c572c17961fcb0f6982f4c18660ab305d9820cc9a9752c33aa5c2004bf164e84b2a5c75941631454b8fd8824743ffe5d0b21258ddc4156609b33aa287b4c3fa61e3305998232c13160d35054a83254133a158d0b34996341042158905705092e2b4a091d0eb294b0c2b661ed30bb982a2c1a320d350b3489ee2d09716d30ee987b4c17a60ab305d994b0c6ee15f8bb2c587ec2df171fb131c59160c9a8a0b710ad9876cca68a1ed30ae985dcc16e6558ab1c5c2acc136675450f6987f4c3ae60cf32ac5c75a41231658ba2c1903528b170a95064a8e05c87e6158d0f6994dcc15660ccb1bb88574c3b6652c2a745c247414fa167d04ce59a2e100215cb05e587f2c3da60bd3061982acc1766083329619b60ab917161d0fb68d7042fea1dab24055922e14fa167d12cd5e22e2af6208905bd5a22e77de0a8b04c58562c10e20a490f6987f4c186664430ad9875cc189609b30579824646fd60cb13848875a4131216890b2a94a92ba170b0d1b6e82c349bc25e7904c58823c9069790b8ec3895a2b2170d1d0f7185f0c178609830aa18790c553d7e0b8ae582f2c3da60bd3055982ecca5865742a305c2cb42b466e1905719ae44150d720ba46282022a4171d870fc3876ac18d6165b052d8e34298171db305d98574c17a6090b040585ee42ff1680b84528202290170a0720055c02e1a3a1ee33005c5c0cf6c1400b85c182f0affe7091d0b7182a742fc67fe2bbf9c7ec416e241f331f951fce2b4a30e50b699c7e43da60a49055987cc2c7e71e6d0f0450fce123a094b04658572c133a158d29b9557ce10c265f38ad2859242e224ef2acf9c34743dc61f6b0b75876ac2cd67af2a0f9c20043f621fa104308cc029de71e6d0558878242d6615d306395ebce11f61d8706838e16295e752c305585cbce2f921fa1052c58bce3e4a0c14a179c254c7d417cf38648822c47d4a0978a679c34b446f21d6d38798c68289e71dab0435855ec2f0e48f398e085872e1e71ee31830858743bda2820bfb9c26742b961ed30f15879f2eee71f25110255dce12966d730aa551dce1696174b0f698574c2b6616b332b954dce123a1d3d059e87f32fae715cb05e59b5ce3da60bd3055982ecccae752c30658515ce2b4a091d0b7196e4cb7a60b1d066e87d7415ba08dd37d9832c4116217650b3294b0c19221f8d0ad9876cc176617b30fd987b4c2ba60bd30fe9830cc3f16164b05a585aac19961dd30bc582aaca86654b30f498784c11da082d04319cff2df6708010fd8856942dc60ab30b5987acc13661ed30ae982f4c3fa616d30599856cc2ce61d730ff98782c19161d8b06258232c3e5609ab0b19834cc2c160b0b042585d2c3d56170b0f25833cc125652c305b8900ccc26609cd3c598753411220c812a5982d843b121da5043285c94828154b385ff85ffc3ffe5032bc59c20042b4a16e305ff85ffc3ffe166d0fc68784c2e4a1593043182e4c3b12157d0fdc855e4da660a010ae082d841432170d0f5a832e418c20b74b699c20042b4a1fff064082d043f421e75043a87f1413ea1f65045c83382c26708010ad285b8c17fe082d2a19859b43f1a1e130b92876243b8208d50fb087bd418a61e6505b2875e42afa17b9050c820143ad15433840082ffc2ffe1fff0ea68224419020b552819c5c343d6a1574a019c5b8c17fe17ff0fff833b415da170d0f5a8784c2cda1574ade9c7ec4123a16e305ff85ffc3ffe72d30bc682934109a08b1055985acc3d661ed30ae982f4c2b661d8b04658572c3e56084b0f2582dc4133a) (ReplayFast.packedGroup 6 0x5e870b698774cdf761ed305e987f3c2be60bb3065c907cc16e26a470ee29e51ca18e1dab047d8761cef0e0d1d0bff85f0c17860c830eac9d81c980e0baf049e82d742c8a2f90b1e3c30042ffe5e4705ef97a1cdf766a473ca3876ac3b7608fb0ec69cb1c185a162d1aac82afc2e761f3b05ca85eac10d60bbb0bfd833ac3c0e17e10be185d04888a16ccb963c30042b4a17ff2f2382f7cbd0e164137dd87f3c19726a473ca3876aca18e77872463c2f0c17067746a863c30043d0e09870435831ac19d608bb35c35dd1e100215a50bff823ec3b0e2f6506978e6a4108a60ab0b22875bc19020baf0bd4824942ec20bc9050c884c414717947860087dac16766b86a4a3c2004f972798331fe83204a5862770af23c78b4d6964e8b2f3c5d91e2b4a17ff0642876147ff21fb6ad23cfe642b496a47868e82f843ed616eb20ad876ac2cd61e3b068388c62988f0d1d2fc38870417861dbd243d833c4e08e0d2d1ddc5c11e17c21f6b1364876ac101a5fbaafc3c3004e70e17c33bc3c781c1a0e086b0b3587cec2dd66b87865a92e1e118217e0b9c3c30041a3a1ee30ada82f8411d60ceb0bd5821ac3cb617fb0f9d832d41182083d05609fa1c118a0ac520c3c7b643b057e87b7dd9f902bd0f0c010f7185ffcbe0e161f0678827c41a267b612c43834b4eb760a413e438f24415697c87866a82f843ed60aeb0ed5831ac3cf6177b0bf685872b10f21c105e182f843ed67b071364876ac101a2268af83c5ffc9ef60b7f047f87c3c2cbe49070ba75ec1e1a3a15b50475833ac2f56086b0b1d87cec196a083d042a5b41e2b4a0bc90f62875e2aa0f080105059d96c3da609210b909b002920f21c10be182f0c19066f7b237d93eec81d622c12b035d81e73ca15a4ab03c56942ffe0b5b0b6d823ec100e1d8728ed8bd943f9e72e10697832e4880e0be0a603c2004123a1fc90be48de82880f0c01068e87b8c11d60ceb0bd5821ac13d6171b053d85fec3e761e871bb299bec196a1dbd05108588416ba08c30bae8554c4aa215a50bff856d4190a16e50b22821e4175e088505e487b143ade09250f9682db459c217ff0fdb8794419a20c893ded82e84457d66fbb47d834728df70d1d13cc82f8481d61f6b0475833acb3e61dab0bd5821ac3e3608070ec385fec3e762f65247d832d4d1f7083d3f20523ee18020d1d0f71876f4144208c30aa982122def72a81060053dee17c21f6b067585bac3b56086b0b35823ec3e760d070be182f0c195a3764bebdc5ffc2efe6d7b925087d244381757b8bff87ffc1006497b0bbf8285c3e92700aa4bdc5ffc3ffe667b253d8215c3bee161f0b7387d24ecf70be104a28a122ccf717ff0fff82efc3fce1f493cfe529ee2ffe1fff24dd87b5c111e08172061877943c9215493f9d551ee79220cb4b23dc2f0c140e1dab0b0d88c741011487b868e876f417c21f6b20ad876acbf771e3b0f6a5beeeb3e6296ca7ddc56d41012161b048d82c6c3b56086b0b35875ac3ed60a07057d8211c2fc217c305e19476c2ac175bb8ad5829ac3b56166b059d8281c3df657daa4ddc30041a3a1fff3b5d87b2413921d670fa48e204193176bb860087ffce17616810fb885bc43cce1f4920ed82514ba761ee306568338c2c3a16533a5dc7b8ce18a089320ad9c56c3b0e76cb2c85522ee2b1a17ccb85dd6cec12921d490ef29fcee1012161b048d876ac10d61d9b050382becd2757b3b84a29e612b6771ee320ed832b4128a61890b0e974ecfa773fc50671574ee150e1e8704c3876ac10d60c6b047d8781c3f36693bb96d85f0a92770d2d306d878742c3a1dab0eb682cec140e17c305e1890e46eca7c99341d5e8ee10021fb105a587d2c3da60bd30b69856cc14e60c8105b894b0c2f4263f2aa1dc58c43c62171127715e0ee1a5a5865341dc7b8c1a5a48f2b81dc20043f620b110f888cc02ffb71dab043582cec140e0afb2bedc5f0c6eca0bc2a3edc242c14097bdb848e8782c2b96099d06319a76aa7b70bb31db88267287b71e1d217985872bbb71fb12af9822c4c4360b71055994b0c19da1f6123c15a76e12d20a04a4edc324419a21f30a8edc347460b21ee2a0edc55ec16f6177b0ed5821ac18d608fb0bcd82bac120e17c3396d82f84ab0972db868e82a642d327583061e82d72b9b71d9b05fd8281c150e16990be182b8c2e524444ac6dc2ab4464a21091b9c82ec2a1b715ed04045836e1a5a1e1d0b0e875b46b816f5b865897e2ccc21775b84008572c17961fcb3eb987b4c17a60c33046882acc176608332fc583202bab71d5105b85b56e2b561fab0ed5821ac140e5862a2adc55ec2ef61dab06358241cf215715b8f71856d413da459aa0adc7dac2dd61dab0b358341cf215765b85058582c3da615d30ad985acc95e56a5b8600876843bc1725b860087ffc909a776b242d876843c8e1de10fb585bac3b56166b047d8761c1a0e57d4a42dc30043ffe449b0ff08225c3f2e1657066b8775c2d021f710f339b66cdad65b9bacf982f82d737094531cd87b8c4a820a1cb1cdc56d42eda1ee312a09b862db371e97364d93a6c128a60112ccd5166e1126719b0ec35666e2b6a619b3c859c66e3b561d6b1b4e5866e2b6a7e9aa0cdc798c16b97e9b8b0385eac16d6369ca74dc7b8c2b6a16973e4d8555c195a161d04f68224c3b0e1dab314dc75ac3ed6369cbe4ddad2ce5d65782b64dc31f42ffa1ffd0aab95e0c2d2d449b8ad287ffcb3d616670ab382b9c3dce17e7060b8785cd7d617673b0d82d9c19726b1b063e85ff4de7a60eab58dc7ffcc63615e7298ddad2cbc35631b868e87b8c2b6a0cad0b0e827b47242086b044987cec3b0e1dab05fd8281cd18a17c304068760c107a1f34af0dc7ffc2bce72eb3ee65d86e128a1ffd27e2964b4bfd617710af69a06c1439721b8ad287714abe5621b8400856cc17661ed305e982acc3ba608b106488224498161e6906405a06e2b6a45850bb6876ac14f6790b0bd58581abfd71ee304049baac11120a1d04f68224c3b0e1dab2aec5afae3dc61fff0ada937ac2bce))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17351ec7940daee1f775b3a7b829548e1f4e8b059a5ec3e185a0cad05968555c3eae0ca1064a9dd6ce9ee5bd72745890a416ad750fb16282c5aaa1f08f10f789a96c3ed608eb067585bac82b659f30ed585eac10d6166b0f3d8201c3b0e17fb0f438341c2f860bc322228bd94e5c25c0ea907c7b8c4242161ca107c34b46ed226c8ae07c5d8c165a37691b645d03e2b4a4f7b2007830b4901e1d850f169d9da901f500f1e928345aa01f3d2522f393fda801f47f733fb9179cc58a4ff7865b821dc176e6ab6b3fbd8b141a2d47f7840087ec42b4a091d051887614ecee0ca12deb987dc10220c1104eb8755c11620b0d0559826cc3da61fd30ae58262c9d162cdcb0fbc5b8ce1ee0c130509874fc161a30613d7b887049e6e0bc2bd7bc2cb42d7e0a553a7b96adae5ef0a553a7b82cd2c5ef09f50625877843da60ba10fc585dd2e9ef0a8b04c587b4c3fa616d30ad9826cc91ef52c333eb5c3de3f6216e33d3b82d142e8a1f450af1877bc161a5b9b0400856943d9e5783065c93a2c14fa167d0ae587f2c3da60c330af98282c165608333979832043caa259b064a85fbc19460b2d273b832bc2c8a44650bb89182a9cef0bc90f3c5d9de13de09570aef85f7cd56d7a778fd885b8cd56e0bad0bd6859c412e25c77316282edab8ef0a31383b878b42bbe4cf30b16832fa88ef157b0bbd876ac18d609073ab35c1deb7364bb6a83bc2c34a40a4e8b0ae58772c3f961ed30ae9830cc15160ccb041991adab76f15ab3b6599cda976f15a50be7832e49ef615df369e832849d1615cb0ee582f2c3f961ed30ae982f4c18665bd705458332c1766083310a082c348d6d6eb78bbd831ac120e17c3309b82f0a8d6f080132c69590ab56f0c950f1a5aade43824cb6a55bc2eccd02d72b78f16858b413bd62b78bc487e245ffd7cb7a97596cb2b96f1ee3365bc95042c394cb78be182f0c19060b83316285694d7ae40eb0adb96e6c9ef60b37065c9bcdc185a7336b79bd78dc9e6f1ee30b0e8254c504167378fd5829ac10d6166b0bc387becc14d733784db82c34ea6e7dcca19bd0f6c3dc57d37853e859f43faa0c3512cd5d4de14fa167d1e5d960d28a6f15cb05e587b4c17a60ab305d994b0c166161378abd978dc3b567566af1bc55ec3af60b7b0ed585eac10d608070ec385fec3d0e2f6522229cb842ec562378ada878742c3a176d1ae0930de3b560c7aba1bc7ec42da61dd30f6982f4c15660bb329619c0de86620b70a81bc20042b4a0a493beb5ff5e10021fb1296182dc4efaf0ab1241a9360acfaf6f5b040051f5e3d820c80bdebd3b8c19615bd7867a9c96ad7af15a52dcd903ac9ef660570650824842e426de70f6f8773c2da609d30ee985f4c19721ed30ae982f4c3fa60ab30439857cc3e161f8b0bf98332c17661ef306558752ca5864957386b9535c151231a12e6b82cb413bd5cd7b30b859142ea2211f04d75535e3f6215a520f982dc43b8a0b2d32d48277ae1af1fb10ad290d5c151241f305b89695c3b8a1e310b0485c443ab2158d0fe4876543eea08f5057a85bd4179943578fd88c68418124a9705b88277ca02208450b22879bc135e0b51108f5255e2b4a0c2d06989695ca02208450b22879bc135e0bc90f628596413321f612d235695e3f6215a50b71907cc16e21dc504ac875643c1209992603829b412da17d9049e878743c26157b04c9876ac100e08c2b02bd5c5c185a6f970f168773adf2f15a5065c878b4f32e0a890fd885694a02208450b22879bc135e0bc90f629a45ca82e1ed30ad994b0c16e20b11066882cc2f32f15a518d083024a02208450b22879bc135e0bc90f629a45c952e09df06489345c8d2f1fb1296182dc416a20b30a54bd550c3ada17e10f0e829841212157b1b7c876ac3b761d8caa4bc7ec42b4a0bc90f62888b4518617730fb99f2e4a68a1ed30ae982dc42de61df304308aafaae2f6d670ad28773c197250110ad2821142c8a1e6f04d782f243d8a691734519345e2b6617b30f6987f4c2ee615f304f99385ad22f0ab30b59826cc3da615d30fe985bcc3be60cf3270bc5964143217a904cc5985e3dc6601125c885f843e120a1d04a98c0842fda1e7b04bd876ac2f560a87067d89542a82f17730af9828643ab20c6920f95a05e3f62721b2ead99a2aa02f0a8126235805e17fe17ff0fff82dfc2efe1f7f047f82a9c2d4e16d70f6b87c3c143e165f0edf8205c9bce1de50f2485524fe896de7b071820029bcf72a70bb883024f3ce45e7864294042f3cf0c010bff9ad9c3f6e34e90ba796e6c3f9e6ae705ef97c1c15020a6117b685f842dd6166b0683880a2d5cf09d510e085ffc2f8640eb0641854fc161a50e716cd85b4c10661ed3061982a2c3f964e8b1b52830b447e550e7a07382914a02140e78ad285ffc175e0bc90f6299d9c185a36a4b3b3cbdcc9d162d17044a8f042d6cf17ff2a339959c13aa62a72dcd903ac3c5a6d67a4329359eeeb64e8abab3c23ec3b0e60a6b2b3c5ffc17be42a70ba7830042b4a17ff2f8382a042c826fbb0530991ec3f9e17e1065c87dac19d616eb20ad876ac10d6166b0a9f823ec3e761e87068385f0c6eca0c2d24635519e10020c010fd885694123a17ff0ada9aa9c17be42a70ba797c1c1242172105409beec14c20c81323d87f3c2fc209d30ee9820cc17060cb90fb5823ac2dd6415b0ae982f4c18661dab0bd5859ac2a7e17f305d987f2c3b0e17fb068382dc45eca17c3069782c943ec20a390434826742eba1d82b553c5ffc194262a6b953c5ffcb94e62a7a06185d3a854f17ff3abd82f7ab94f0c0105f49949c15024f26aa53c586c12360b1b0ed5821ac2cd60a07057d8211cc14f17c328ed82f0afe4f16450ad182b8ade4f15b5314d53c9e2ffe4fbb0544903ac17c2153f0fb5876ac2c3676473a939749c19425f0705ef5749e2ffe5e47248382f7aea4f17ff16b687edaca4f15a50bff9c49c190a1d85142287edae24f17ff20938fd143f6d41278400830043f6215a50bff8c684151240eb0a9f98f1c194209210b9082f7c1902) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3305998312c13660af32df69077c143208b9047050afe1002091d0fff858543c2a091504138289c18ae1657067787e7c3dce1f4927bd9bcfc3d3d40bf85b8828242c121d74b79fc7ec4a87e693f3c9f85ab4165a16b705cf83284b7ae159f058697d7c1516098b0f6987f4c2b660c4b04d994b0cb7da7036bc9fdf8bcb89e613eb49fc5694190a1d8531b185adac27f1fb1221f828c419425bd70acf82c343c6a0a8b0b458262c3da615d30fe9856cc1896084b04d994b0cb7da1d7505588282416e1543f8616878b4887f3d250b5b5e0fe10021fb10fff9e57c1a020aa10b5087a84134215a10ab88591c128e1ea70fd387d249ef61e27276f9377c3c5a4ddf06509f8bc3c3a161d0fb69d77a9bbf3d250ea35d77efdbe0d2705868295483be0c4b052587b4c2ba60a8b0ee591c3a83bf0b0d17e05fb7e82b6776b29b59cb2a9dbf15a506169557c2d5a1d47065082cb42e4e0c9537af93a2c2b961dcb0f698574c2be60a8b0bf997d7c1a4e5d6b0f63832e4f96e15a50be182f0c1906672d0ed282562bebf0b0d2a215bd7e9abe44772eb58349c161a0a55121482a2c2d161ed30ae98312c109615f53eafc75d43eda0a6d050e5357e2b4a52cb0f635557e2b4a1d850b568751af2bf16e30fff9817c3fc608130633820dc146e1e170fa493dec187e4c5f06169ffccb4be7b63352f5697e94be6a5f8b56859da94bf0a31065096f5c165a1f3f04df83254d8bf74f712145317e2b4a505f05188761419421e2d3ff99a17eb7ae1f3f05869cbdaa0bf3d250b3b5817e2b4a1fff36a78599c3cce0ae70bf38305c3c8e799f064287614130a0967047385d242d5a4fc525c897d14eb0a23250f0e967bc9bde271f04045e67e3ffe5eef0bb39529c88ee7e9f04a48752410117e9fbe4f830b4195a1fff0af382cb417ce0c95354f96a7e2d5a0966b54fc28c41942729fb5a59d3dc9d1624293ab55f27e3ffe23250f0e8587414da1f6d31f78259cc13e489f0f168579a913f1fff0b169707c17cd609fa7f79bfbc2b4a1fff0b22821149bd608e706738779cb83e0be706489541c19a2751f36f385b4ce3f21ed3052482accc15d751fb05591dcc11620ab30f69856cc2ce61f2b29619f87c2ee2696f36475f87e100215a50b7182024181236c138628349413261d890f0982d842b8a1f230640875e43a821d4cae0fc3474bc5e60db3c1d85f0c17861dab0bc38260c16760a87043582bec16ba1dbd0ade8b4cc3e696fef8fff95fba9fdf1fff23f795fbe2bce0ca135f751fbea19e4fc526f5965bad7df1fff0af396f5cf11e1de6b1f7df7bc2a8a59eebef7c55149f8a55ef26f7c57b4b2dd75efb262957be42120808b2f7c7ffc2a8a44ef2cf7c75b488ca35c10bc4876ac3b620a873f77c233415c55eef8ad282e6419725a6f062485994b1de0c2d0fff9f8bc3c3a161d26778259c2c5a0be70f16959bc2bcd4cef8fff855149f8a78ef2277decbc17cd78ef8eb6964bab1df1fff3d3788c94fc5e1e1d0b0e91dbcbc360bcb05e982ecca58609670aa2941ba8edf1fff21978259ca58615b305d987b4c17a60ab30bb98282c3ba66de72deb959bc17ce496f27e2965bec95e528eb4b7dae44140d496f8fff85914108a08e7067382f2419220a190b3c877e41161566f868e87b8c2b6a402ebd37c7ffc84dd5a6f8fff9f4bc17ce746f0616960bc84df16ad06568259c2bce772f298d5d1beb05e232524d79ecbc3ffe5faf04b385514fc5e506f8b0e82ec4421217893fa257ebe1462721b2ed79786c13aa7e2f0f0e85874a75e7bd72771915ccc7f953af8fd89ef5c15661ed33ad7576be17967d7305e992adaeb5f5bd70ad997d149f8a64af05b882a24101149af8ad29ecbcee5e60cf0f0e858749e5e6de7049085b4c3ba61ed305e982acc10e60bb3305797d149f8a631b325782024151241f31b6085c443b8a63f2b257c7b8c2ee2088917109c312d15f15a50f6283244fa8677f2b057c7ffc2c8a084504739276c19cd4f2f8fff98cbaee5f1fff0af39786c77422d9abd97c7ffcfc5e732f05168579ae65f1fff0b1698cbe12ce432f8aa29636afa5f642f0616960bc464a1fff28678579c3c5a5acf04b3564be6b821dab22329182c3db61f890b1283052fc5f455b375b578be140e09070ed5831ac2ef660dab317c20042b960bcb0fe587b4c17a60c330bb9857cc3de60833050c85ea418d20999397983202c85f0b2d29679c0bcb05f1de53417c25243a927f44b817c8c94bb9e50cf2f0d500bec1b61dab05fd8281c150e17c305e1911143b06520f04a985d8c15c6159d05c3821142f5608870ab15773e3f6215a50ae582f2c3da60bd3043982ecc8d9e154525c89b86488ca1e1d054485e2414da0b710ed88771410c209110f0451b3e3ffe775b04b356b3e2a8a6e1905d885e2488c952cf8fff9333c8e9e50cf0af3828d4fa6d4ccf8fff9633c1a5a172d0af38328412cd58cf8fff91d3ca19e766d0af35433e927660cf8abd82dec2ef61dab0435831ac11f61f3b048395f6a8e9f1fff0ba4825243a9209670404832842c36091b3fed8579aba9f0a450bd85b53e180215a50fa49543ce81e1fe10fcb8335c3bae16810fb885bc4ea1e0a310ec29ec3ca09d6e4f8430825b43c11764f8ad2834941009664f8ad2877143c117a4f8bb9833cc3da61fd30b69856cc1366424f855885c44ffad5c4f853687872d89f1773058c5313e1002091d0b698572c8bf9444f8ad2888b417921ec50bb98df543ee5504f8f719a63ceb1e5d8f375b878742c3a1e2d38629da3c2aad478f848e82ffcfee55b8f840087ec42da61e330ad98320416e20b611f745763e8ab6161d04f69d2eaeb1f162d0fab5563e2b4a52c3234b82714c7e5598f841482d02d31f40eb0f7182d5c891e1557375b878742c3a528f3a5d9da3e12a6165305e18781c10d61f3b0f4385d8c3e9a16b4a947c56d4d91e16070bd5829ec2ed96c8f8ada82f0ca41e176d261b8761a891f0ca13c47c2c34ee1d588f864a9fc3c14fa167d27458966c3caa668abf87cdb74ff62) (ReplayFast.packedGroup 6 0x534532b970686123ad6a1063182674185209190bb9833cc3da61fd30ad9826ccd145d6a18ad2baa84156609b30f6987f4c3c160cf3050285e941a31eaa1b7a59a28c3f9a1db30ae98332b65430d1d042282b8c19c61ea37a5070a86123a0d1d05ff831a42cd2176f04ce821142eba0ce37a50c598c3cc6256105ae65286150e1e870ed5821ac16f660dafc50c569417fe7bff12b682cbc1572ef210658822c43aca52c3064883464f3061faf0634830bc2c8a08253bb985dbbde430bff055985acc3da615d30ff98782c11960a2b0f958582d46420c69262785dbc3f723dfb0422830bceee616c5041287ebc19220c290b3c68c862b4a0bff068c82464197217a50532830bd1242176f0fdc82115ca421faf4a90c2094eee5e521848e85b8cf9e60c290f91826743c261f550fd1820b410a60abcc490c24742ff20a050bdc8318c4171e12185ff85ce43d720ab9058c83464185e0b2f04349301b5c430bff04ea83285a4421eb9055c82ee42bfe17d70f4785c7c2ebe0a7f057f830bc165e1e2d26b39d514f9725345247b748861002091d05ffb908419920ac9064787a3c2b1e40ff063e8246415e60c330ac5878b5d3825bd70607790861002091d4bc0a9f042c2a1e15048a8315c19de1f9f0aaf8337c857e0c7d0f16834d41516168b04c587b4c2ba61fd30ad98312c109609b3296182ac5af825bd70acf75f063f620b0d2df6902fb4f8316e345e087f0c3fc60813041b827fc81fe0c7d0f169a17b178316e376e08580c18260a1304eb87bfc81fe0c7d0f169d3ddd3825bd70e9f7b70610021fb154e082044182215d7061b903fc18fa1e2d0458826cc3fa6098b2deb8755dd3830b0d2cd66a7072d820c7d27458572c17961fcb0f6982f4c18660ab305d9820cc3c5a1fb10ad2935156d820a710b3885924ea95b6c19e508e504da9d96c1c5608247c193ec6c1b6b5903fb0d8315a5065c937537583157b0bbd876ac18d6161b05759c82b15831fb10b71bb304175a17ad0fd687efc12fe097105f1878b4a0ee5bd70f1f7b3063dc6dd410616b3d04162608010ad29ad2ce9ee0b2d0adf83254f7fe26695ec0834d448520c55045fbbd04190270910448828a43e5edd01058c82d0c3aca31153deb82e84df71ef418b699bb2ce86dcf41868e87b8cc98acb410b818220c49420a070b03876ac2f56161b0f2d820248196ab4185128cbbb968308010fd885694123a8f813ab5828042d2a0b0d2f3c85cd46dba688aeea0c200534820a010b4a89e25ac829941207f9ca7ce56e2e51047d82bec3b56086b0abd8246cb0c99941868e87b8c3c4609230f169d3dcbebebd810514b740459221f6d6c20821142c8a08ef063783344d032f3010f8887b4cc9fe55feeb20f81058c8208bf0f169b17b8c831ee3207f8b94411f644f3057d669061a3a1ee30f169ad2da8820a5d0b818220c494264c505038581c120e1dab0bd5831ac2c361e5b0bbd820243c3a088919779032ba8830d1d0f71a3e043c4609234c20823bc108ad8419aa88238b30830801066895dcc97960c8105f0982ac19d634130471781062bda2c90d020cb94411f60afb0ed5821ac2af6091b0bc3878747a42161cc7c0dd5ac10020b0d2e858e4cb2f030bff0aff85f5c2e3e175f053f82bfda702da80cdc0c2c346db9eb818b0d82c6c3b56166b0abd8211cd96dd38186169359c9156ee8166c085a541452bd81848e9ad2ce9ee099d04aa834d39b03ee810b4ab74042b4a0bff3a7b890a46cb20d350596825543d7e7bff044882c643aca08b9055893b8c156616b331c591dcc3da615d37980858cc3d9a0b410f3a82533dd03080105ff832042da61dd30f6982f4c15660bb32961832c41562543b059687afbb503d6010f169359c1002ff010bf4b90043da60ab304b982a2c3f1688812b4a82c35d9021fc13fa58ddc3d90308010fd88247419021dd3041982f4c18660bb305c587f2ca5861eb5065882ac42ea2703b27aaa30047e0188818400824742d2a09410514834d415620cbd29ed94b0bfe030801048ea7404140216953a7b890a41a6a0cbd6e80b1c04c7166f8b1e8097e2b8e0315a5066885ea459221f6d798087b4c1566177332a5832c3e6031fb10ad287ffc166615b30b3983384a5860b71069287623ba0317a127c1674061002b50105e087f04fae6577322a56d406100215a5048e832042da609d30ee985f4c3da615d305e987f4c1566177305b98332c17661d4b058c94b0c11720cb1055883344a8761d690ac6822f4197a1dcd0fb68b243ec030829061488763ac036bff0f16b90043da60ab304b985dcc3f164d67040087ec42b4a091d068c832e43aca0ab104a08ddc419021dd305e982ecc17164d452f2382dc4e0761eb54600c582414120b29054a87b743ee9e4018b69856cc129608cb0ae594b0c9d16a0010ac682474e9ee2c910fb699634871a4d3905149cb3340030801048e83254849e09b30fe98262c1a6a155504aa9778419017bff8bb995c8cf49d6bff8f169dd6c9d1609190bb9833cc3da61fd30b69856cc13664d4aaaffc20043f6246ff27458572c17961fcb229b87b4c17a60c330fa882d4414660bb304198320451b20b70a37fc20043f6209190bb9833cc3da61fd30b69856cc136652c3234b82cc410e21f51126c593fe2b4a0ab30bb98282c16321d65053282cc43bf21678a07fc2004123a1fff215f9e0fc19920ac90ba38231c2e2e08970f7b8243c3c0215670fa493dec3fee557f3cbf830b43c5a727eaabfc56943b0a62c50f1b5e5fe3f624a7f0b56878dc19425bd7060782cb42c1e0c952faf82a2c13161ed30fe9856cc136652c326a29c0da94ff527f393fcf4943c6d527f851883284b7ae0c0f05869f8bc3c3a161d053687db43f6215a50fff82954db7e43bf2faf82a2c1316158b0f6987f4c18660b330ad98312c13660af326a28286416e208b9060482384b91543bf8bda87ed4b7366ceab6dfd06fcbebe0c950b07875b46b821dab0fb58281c2f860bc3064182e0cc5ed41bf8ad287ffc1516098b0ac587b4c3fa6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e2d65a085ce42d7209b95be8c7d9c2eced6e124a379f463ffe0d0d05469221569a215e6dde8c5ff53cc1dbd18ad287ffd93a215e70546832b42ffa783f0af285ae413721f670bb39d514445a7cb90bb987dcca68a1ed30ae98782c18e6d9d16ae8c2f9d2942f96106718339c2f4609250bd488bdbb3a30c91222791a5c10c2558ee4e8c275503a2a1d10586ad343a3a31ee30ec3888cc1125a1d1a442878b5968181d18fff85ae413721f670bb39d514445a7cb90bb994d143da652c343689113c3e221e2d2fa161b463c5a6818fd68c2ffd49a20d0d189f91c14910a098d0650857fc2fae1e8f0b8f85d7c15feb4d0e168c59142b4608e2fe68c761c108e1dab0b35855ec16366865060e633463d462a9efa68c24b4b11db4d18f169dc3ba9a3086b0f439fc9bc9a317ab1b6f6934619a60d1d0f7182ffd5c4293517ea8830b59aa20bff5068820fc3fbe8e91395ba81043dc5a0d185ffafd442dfe17fd47486fd4617fea7514748858b43d7ef7510af2933cbeea3e8910b0e9836d30a21dab7c2869d47a6a20bb905ff858b43d7ec991047d82bec3b56086b0abd8246c2f0e783ae9a8ccb059321935185ff8323c3d1e158f674887fdbfaa30d1d0f7182ffded2209214aa8b35463c4609230eff828fc1772dae0caa8c2ffdf2a209570aebb3a442fadf95185ffb46454f22e19105ffb41451d22175f053f820fcdbce16d304e98774c3da615d305e982acc10e61e7305d994b0c17fec2511fe08f3043b561d876328b6945a621c651f448858743c3a5cb745287694617fe1645042287ebc93b6176ec528c7b8cb88616531ae08338cc95e37dd0f43709463f620bff0af287ae41572e891061782cbc2c3a1e1d0fb6829b530a2f8510ed58761cc1b65cb772c87e1461a3a0b3b0543b824330a31ee3047d82bec3b56086b054385e1cfa75d05185ffafe45932232c105dc85d7c14fe9f90dfc8c577c3d3e9f91b6f385b4c13a61dd30f698574c17a608730f3982ecd0f21a79185ff8247d8321879185ff94b0d5722083f0fef82ee4dad5ab918fd882ffd632216ff64c8823ec15f632c10ed5821ac3d720ab90abd8246c2f0e0c2f0597858743c3a5cb73c1d87db414dae5918b9f87afdb3220b717cc8d07cc2e22664eecc8c5694164a17510fb08762393230d1d047e857f416b9b19185dca9b83a3230bff7f48b86462dfe0bb93ebd706462e3ece9104f77fa4617fe0cad041f82ee51d220b63280873a461772aae0c748c2ee5a3c1f69185ffa078418fadf110b9c857943d720ab905dc830bc165e15ff0eff85f5c2e3e175f053f82bfc2dfe083f065682ffdd1221e1d7a4887afd294260db0571876ac3e9a0b3b0b5a7d24610027bff390dbbd0571220c810448826542f924caadc48c247411a21fa97a087a2461a3a157b05bd876ac10d608fb0f9d87a1dc1230ab50b5a82b8c19c60a3d0bde82d73be230bff48f09ffcdd3c21dff0b8f85d7c14fe0aff0b7f820fc195a941105ff9dd6d94223fc11e60876ac10b6155b0f1d8761dc622d3118f5f8c184f075e3118400830041a3a0bff3dffbbd0419021ec10468829048ee691112e5bac4441162dc11064882ea418d21fa9615087ebc2ede0b2f286387c943daa1dbd56708ba3b62230ab31b28a784322230c0105bd85dec10d60c6b0f9d82bac970e16b4cf08c247417fe161d0f0e972dc3eda0a6d0b9f82d54105a0bcd0e9e91e3c3eba0add046e87a54df6617110ea6728462b6a15ab0fd5876ac10d61f6b063d855ec123617870f0e9e0ec7541dc118ad28247411620cb10b8887595e8235b93050c82b74b7a5941184008280417fe30610b0e878743eda0a6d640887afc458260dae408c569417fe0b8d044882655de82e7e10558822c4a06e166506689e8ec2ede1d4d04228348c15c60a871f50876ac13da9de0f3f0c24742dc60ab30b5987b4c2ba615b30465858cc2e96172b29618753411ba478f059e874f4105a4ee30bd0997ccb31e16930551677862b4a0bff0558822c4a06e166506689e8ec2ede1d4d04228348c15c61e8704358d704107664aef4f0c34743dc6d1e10f118248d63c3dae1051f74786faf640fec8f0c2ffc2bae17d7061b903fb03c392e105dcabb842abe0cdf557087a7b5dc3b6e10fe1827fd55c20c3edb70f9b8515c1d6e1baa292d14bf15e6e1e370a9b86faf6aae0e370c34743dc61e230491b6b862ffa0cad1aa885d8b55c340ff6570ccb046c818ae1851f87f7cdad67676e970c5ff481fd92e185ff857fc3bfe17d70b8f85d7c14fe0aff0b7fa3384107dace1841282e14eee58ce1868e82ffc195ac0e1047e857f416ba08fb057d876ac10d6157b048d85e1cf0761ebf19609effc2e720ab97090834643f520b2ee070c20042b4a0bff3badb1685dcc21751066885dbc108af9610f5f9effdde82543b78b09c245c2420c8105978265460c21e1d0536b15843f5ea3610558859943aca6d257a3068d86123a16e3055985acc3da615d30ad9875cc2e96172b1d90875a43a9a17a1058e82a8c2d2665f2e2b0c88d410526f8afcb0c34743dc694a105718338c3d4616630f318aa7be2c308010ad29effdde820d19048c832043aca0a650f20997cc9dc59e61ca509fc9bdcc308010ad282ffcaee6bba1055985acc136675450f698574c3fa60b2f0b69856cc3ae61ff30f058232c3e56160b0615833cc15720c811830858743edab4617ad0a8e841a321faf0bb79cff41972f461ca90830bb68c315a5048ea4184133a1d69051482c6414ca88610f88859e43af20bf90451922eb10c30bff0fd785ee42c8ac060c830c2474117a0cbd0416701863f62091d0b7182ffc14d2099d0aca828a5ba020b713b2785e8c10c60ce30f09a528415061ebf059185773774308010ad2832c411624d450eb285924a5863f010ad9825043da66c4ed1d0c5694156609b30f6987f4c3fe61e0b067985ee41a3217a50bfc7d68610027ecb0640820a43e225159048c7168610020bff050082344aee6f8a10f5f8563529427f270fd7aca858542c1a10bb778686ea8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f450bffb162306930bff0fff87d2412921d490b338799c2ace1d67057385b9c3dce09e70bf387f9c182e0a170b0b8785c122e1647040497d14151a15e70650b9f43629317ff0fff8791c3e9216a6d0a4c300417fe17ff0fffbe924170217810bf887fc43c8e16a70ed385e9c14ce5a4324659a96c15a66b11207f7e92610021fb105ff85ffc3ffef389068082c042e0216a10f50856842ae216470fa382f1c184e1f27055387a9c134e0ba70fd38219c17720ad304c69e0fc18faf8490650aab843c4df849fbc4830b55092cae126af8789b50930cad05b182cb43c4e4b910b93975ac192a0d2774e082c341516168b0f698574c1896084b3eaf9077b1f1315ed05067de262ffa2e510f13823ec15f61e2d0ed5821ac2af617870b0e972dc3eda0d2720ef89085d381f38985ff85ffc3ffede8905bf85dfc3efe08ff067f85b5c3dae1f0f04478287c2c3e165f0f2f876fc177e08173165ba6258b130d0d0f468323417be153f0650ad343d31317ff60c485ffd0312d1890f16b8623a3130c7d04699805bc3132b9b04699b8b383130ca140c4c2f7c11a617fd300b77a2617fe1fff6b44859fc3fce0ad304c682ee4f3f9d68986008347417fe1fff5d84828541a2a0b150b8a8295c3cae0bf7057787bbc18be1d5f05af87d7c15be16df04f382b4c131a0bb96384ad224185a0cad05968267d2912179eda44e42259112099eca44e2dc4f7fe1d9f4c44878bd64626b4b77a09c24331130b43156f88b043d75c8898f16ac8c4e9eee9c17e588767b211317fd7044c7b8c3e6a0b3b0f9d876ac10d6161b0ec382dec3c0e1e1d0b0e9e0ecd91e5cb705e18254d4e131771386271c261942099f06568a34376131ee305ff87ffd6de21d45046283314158a1797042b827dc3bee16ef060f8347c163e1f1f054f85a7c19e216e7266582b4c131ac1090616b142419420cad0af771426195a0b2d0af787fbd64626b4b7af8bbd0516e27bff384882fbc2c5e0b437504b2dc41785c109f104bcdc43fde1dab0aad823ed9de215ef0650824b516e27bff05f7aa824420a1645042282abc14deea090b179abac5965ea0985a1834e3541315b50fed828ec2f56166b053d87ded5ae1e209d5f8a7bc540120c7d0661a3024155e2e510b22823ecf1522104c604c29e42ffa2e510b7e857bc11f61dab0fb585a6c2cb617db10828211414de86d10b1782d0c17de74c504e78276452da15a8d004fffc51de2b2310af77ffc71de215ef0fd8878b4e9eee9c105f782d0c2c5e754525a293514a58667d705b882ac4c1560b11108282abda9a2083ad5f8e7bc5ebe20bc305038241c3b560c6b0aad823ec1876cef11082857bc3c5ab2310422829bcd0320d390b177d7c62b6a0c7d0bfe857bc3c5a74f774e08b94416fa0bef047d833ec15f61dab0bd5821ac2fb61d5b049d826ec2d76210504da82114928a0a6f340c858bb3de30ca10af7abbc62ffa8ef0e778cd9051de30c01280b97a1b6de30c01068e82ffc3ffeecb1046487b24139215c90f8b8325c2bee17f7058782a3c2d1e098f0ec782e3c3d0215810bce831743ace44cb0569826353ee20ca136f38203c13a61dd30ae982f4c2fe61ef30656856d42ffaff714a50978bc178617c305c1b46c4a41e92b10ebd821142f5616f70bfdb35c43b05ff719c4c88704866e0bc2cfb8e95c4185a74f73bad832b4165a080f0f07a2dc564627bff77a08283ce122b6710fbb82d0c1786093965b8cea0c140d8b718586bd343e6e315b5063d855ed5ae193718ada8770c2c0e09070bd5831ac3cb60a7b0bbdaad055ae3176d0f0e735c62b4a1ee305cc87a6411261d435b1887ddb4ae31ee30adaaa5c43c5a162d04078783c2ffaadb0d4b8c56d4e9ee775b41d88783cf7feef415b38a71c43b0e1dab0b2d855ec17f60a070f0e9b23c2f861f0904449061b6ce308010ad2831f42ffa7091040787ddc192ae9c15ec0899a41a6a0a0f0640831541686089105148c4541632dd0105d0875949dc60b4127dc832c338e384710bbd831ac120e0bc353d88203d6462709174e087ddc16860a0ec238c78742c3a1f6d6438876ac140ea871a90782f0b90e31fb10aad972dc141e8a51067285914108a0cf70b7b8324419a208b1055987b4c2b6616732961b9ec416e2d9910b1c87ddbcf630c09311b69ec63dc615b50abd875ec16f6177b0ed585eac10d60c6b0f1d858ec3e760907042a82f0c3e6a29690f6a60ec63dc615b548d8831f49d16080f56d8d78bd294217c305e1b46c4a41e92b10abd875ec19ca08450ed585eac3bd61f1b0bfd820c4b88609530ec1821257581d1b1ef5887b8b23631ee3515885ff4bc5e94a105e1a6ac5bd631d8705c38211c3b5617ab0b35855ec3ab60c07058d878742c3a1d6d04a9820242bda1f8916a466ac63dc692b10422982ac2dee0cd170d08a5443eed92b18f71b8ac657220ce2d158c203dd3820a0f7e58cf3043b561d871830972dbd9630bff0fffb82c43fc208970fcb8595c19ae1dd705eb87f5c146e16370f3382b4c131a0bb9207f85ff42aae0ca10f169123ce4b60b56f058c569417fe1fff7d688599c2ace0ae70f7385f9c182e0a170b0b8785c122e0ad367188328412426de70af385b4c13a61dd30be982a343da615d305e987f4c156608730f398242c17660c0b296185ff4195a783f0af285ae413721f670bb3b57443ffe162d34578239c2f7291311249821ac16f617872e5b878742c3a1de7053687db5b322f9911b60644c63dc61fff0bd1b98c419ce1e630b318a48d3c630d1d0f718268c553dce31ec18831f548628630db18c22e4124a17a9041c798c62b4a09250bd487fe30c631fff73e89e0fc2e7215e50b5c826e43ece17676918ac8c63c5a4d66e918c56943ffe15e7721882f9d77a2f9614a508239c19ce0ce305e4824942f520cd10bd1828644b320a04f218c58b5e921a4318fff830b4eeb64e8b06568579bb0631fff6de88239dcfa2dfd10656ac0c3e0631f2522546c0c63ffe17fd5de89e0fc17ce17390b5c826e42c5ab7d0efe8c7ffc2bce) (ReplayFast.packedGroup 6 0xd699f5c087b8b2d3317eb040d876ac10d61d8705bd972db753316ad0aa28b94497225f453ac2823ec3b5617eb778c74a673932dc98c94cc7c242fc23ea104758550c2f5617fb27ac772662d5aa718ce4cc2ffcea1e1fd6d64cc2ffc3ffe0a770bdb82adc3d6e1e7704b382b4c131ac6c0c24cc32947241f8998fff85d243e920966cc4cc2ffc3ffee099053b879dc136e0967056982a3555c1e09985ff87ffd9e321617048b8579c15a60a8d69707bc6642122f3905d873c6617fe313f638c877fc107e0aad1344a9c662a8a2244e38cc2b4c2d5a15455d8ccc1843c3a36091fe08d364688a0808c58cc2ffc2ffe1fff05bf87dfc11fe0cff055385a9c2dae1ed70f878287c2c3e165f0f2f876fc177e08170fdb82d2411a615a50bffb83241a1a1e8d064682f7c2a7eb9a97ff4831f49d160a7d0ae587f2c2a8a1ed3061982a2c10662d9b5594b3864175e09854d0c73867a03286196034aaba452169819060a8a9ad483220d0c30cc7b8de5d208251c608a82b34331ee34d94b40652432c069111c820249252396ac90ce6065703208e54e0c888e41012d9e96e0cce5c47e459c19d20c820242c361dab0fb585fac3db60a0705438ef8c2c49a419f4f4b67a43b5608fb7cf46e067e5d2aae9060a660662fb6083b0ed5821ac2c36081b6cf482023a0331ee30ad587eac3b56086b0bc3b9ca3ffd3fce90aa287b8d7dd208e571f4820242c36091b058d876ac10d6166b0fb585fac3db60a07054387eac15f608470bd882ec45ca20ae30fbc8224c55c61624f1f4c7b8dabd208930ec385e1c3b56086b0fb585fac3db61fab05d88e58c54161624eaf4f01a5d3d21dab0ad5823edb3d2f9e99b058b94466d5d9e9860085ffc5a25e9e98fb585fac3db617db050382a1c2f620bb11df1877442c4a1ee10428918637dd30d1d0f71bcba555d20c151d9985f6c10760c3b0529876ac10d60c6b047d8e02c3d0e0907172889f8c3fba0ae2d574c7b8c3d4a1e531d197cba63dc638c10f7185fac2fb60bb1060a82e247af9fce98400830042ffe0c2d60348551447e608ad052a82a2c2d16158b055f87b4c2ba60c33064a85b4c2b6616f305f987fcc3c160c4b0ae587cac2c6608b30639877cc2e960c2b05798b66c57360a797e3485ee4e1225525069782095acd2fa6904888214414821ec10640a45a43b56161b0f8d879ec101217ff11f9822b41516168b0ac582fb4157e0a550f698574c18660c950b69856cc2de60bf306258572c3e5608b30639877cc2e960c2b05798b66c57360a797e3495494e1220d2f0552be9a42d620848c8b4c24742ffe1f6b0bed87b84182a0ba10f1287c9416821d6f05148267414d20c630ffc759a62b561fab0ed5821ac2fb6091b127e7e9a63dc6ea69060a85a9446f9ea698bed820ec18761dab0435831ac2b56161b040d82bac1012396304d87f1a6100215a50f7185ffc12ca156505d2831942d0a1d6f4bd482394104a1fcf77d482664e5e60c810f60a01a580d208930ec38211c3b56166b0bf582c6c10120bd104d8701a6132637e6c034c21442d620b79230c883759f51efa9ac22833b5f151cfa98f7185b6c3b0e17056bd4c598c112597a98400830043f62d5a94ed482dc517520911042898fcc148217a123eb62ea747521dab0b0d82024114a0bd1101e68ea62fd617db04d883054171221631ff7676a62ffe0a890676820259952161b7818834bbab5315ab0fd5876ac10d617db048d9a02c1829b9a98400856942ffe0c0965948321412ca156505d283194130a168505d7875bc184ab0a90616822b58c520abf052a88fcc192a0a8b0b458562c3da615d3061985b4c2b6616730b7982fcc189615cb0f95822cc3be6174b061582bcc5b3635010676b12a41902e4a90fe7b32a41a5e1f254b1483053995316e30fb08e0fc2fea259b0421ad8a3c953f8a904cc9cbcb89530b610b6887623f15308010fb08e0fcad22259b2603832042d061fa10eac6c2a64e3e17eb0ff58206c14361dab0bd5821ac2cd608fb040385fec19d6083b0f038561c182a36ef0f92b1ca3ce53089315358feab8e532e51067182b8ce5c244450ae166ca6185ac62917b96aca6185ac628e594ee8a4185ac62941948b66c5ee60a79052283095ba5183298b6987b4c151623f2ee94c5b8c2ffe486517aea6e0414aae9c1054585a2c115a1ed30ae982afc2b661ff30f058232c2b961f2b045985d2c18560c951a8085ee4e1220ced0697a58a4182a1e250f92875bc3da217f90416a418410c6259b5b14c784c2cda2e7acb14c30ec18d60aeb1b77718a62ffe167d053e88eeb74531ee30bffa972418fa4e8b0ae58772c179617cb0fe5855143da615d305e987f4c18660a0b0545824cc17660cab0605820cc6a022d9b7214ae724175de4298bffa3f243f72b829681487f3b705315a50f6282f249cee167906918244415c6b0299d3185ec3a05308010bffad72412221f91055f83255a79215790414832043caa0a2d0f1a63f262ffeabc94be4b1f243f9d97c98ad2832e43d8a662ee3e4c5ffc3cc2b5c9048887e44157ed3c95ee46af26100208297b00832043caa3332e9e4c5b8c1a461f2305718784c150e099316316f7262b4a16e30ebc857143c2609930f708b18c3ed5b5c98bd88206c10d60ceb1b77697262a8a1ee37864b07257393271f061285fac10360a1b0ed5821ac2cd61d87041d8561c182a3e1f0671707262ffe0baf068e87b8c2ffeeac916cd85b4c3da60a8b6d6482afc3f2217b10bf59e1443b56159d0ec3aeb2643260892ed64c3254145a2428f564c20042ffe2f731c6987f3d0d8274c511169f2e4968a17730fb98d4043da615d30fb08312c2c66a4c9055f83254126a1e550640b93263f423e68d264c7e442f620a5506769e144126a15f5049e82ed42f6a1fb51d3c7c32672161dab0fb585fac4fdde0c9b6b59805b419315a505ff85ffc3ffe0a310ec2a8524102a1de50bf2ac52506920b7f0bbf87dfc11fe0cff055385b5c3dae1f0f04478287c2c3e165f0f2f876fc177e08170f24855241012)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e2d757c61fe79df20a070b03876ac2f561d87053d9ae6b97f31ee30bffbd7e4111e09450ffebc3643b36179b0ed5821ac3b0e0b7b0f0382f0d50e20c2d14b4babe3ebf31fb10ad287ffc3c5aeaf9067a825143ffa40c33d9d9805c3c2e592d392d82f9c61ca16d304e98774c2fa61ed30ae982f4c3fa60ab3048582ecc181652c3763cb3be617861543294c7dbe62ffe1fff065382b5c2e1e0a5f05df831fc3afe1fe71e9f82514f115eaf9860087ffd85f20b810bc08791c3b4e0a67717cda96c128a6010e17cc34743dc617ff6f3cbe3e412ba155d0f118248c162616370ece87e7412260cff0adf82514165a87d8fc7cc34743ffef0f90b2e8797551f30bd7050b87ff5b171f0f98ffe8251521f1d0f9abb99162b21f317ff67bc8795c3cbe179f0596a59642c3a1e1d0eb6ba56544b1cf79860087b8c2ffeab790fc087b5c2de21f57370c82cb4e18a09530b2982f0c68322492d5bcc5ffc3ffe9379047f8223c9bce0816c9bcc30041a3ae97905e1b95e4139215c9062e9490c3c1e1d9b0596876adf2b2965968d8a40e43c39e5798fff9030c17ce0b2d223285dc5b6b1d979847d8761c4aa1e9798fff8281c3c0e1dab04358761c2f365243232182f9c165a6e192232877b4b885de798fd8856943ffe0b8d064aa3ee43cce1d6704f38285c3c2e09170ef39ecec128a1ffd27e2ac6e461ca5d3b0b698274c3ba617d30f698574c17a61fd305598242c17660c0b2961aa1e5d8f30a070f03876ac10d608fb0bcd8b3c415320ce705d4833443e620c910b8885ee416e20d250bfc6a1e62f860bc3483c876ac11f61d871cd4641e61a3a1ee30ecd82fec2d3272db061e82bec10d617873f208336462a18fb98600b1ee43f02084105eb858dc128a5010e3dcc34743dc615b504a287ff54772095d0aae8788c12460b130ece87e741226e3b9edec87d8b47731ee30bffb66e4111e168f29218766c1736179b0ed585eac10d61d87053d833ac16f61e0705e18224c12a626a1050e766e61a3ad8b905af82b7c173a1d9f68dcac6e6e9ee5f5ee8dccc3941a4216d304e98774c2fa61ed30ae982f4c3fa60ab30f3982dcc12160bb3060594b0d5972166f05f087dac11d60ceb0b75876ac2f56086b0b358201c2ff617070bcd87a1c1a0e0a990b4c85f0c17860b693f209cb842e520ba30fb16b2e62b4a0cd10f98832442e2217b919109d93c19da0d250631be2e7b32215690bfc762e61a3a1ee330059030b51730bff0fff857fc174e17a70beb87f5c3d1e098f0b8f87c7c2ebe0a7f0b3f82bfc2c2eaf591a74829dd18720c2d04a282ffc165a0cad0f5fa4ce4107dfb398b69856cc2ce60c7304d99c61416e21751067685cc589524d82c99cc30042b4a0d1d05ff856d5f0720be10fb5833ac6de21dab043585dbc2b560cbb0f5d823ec3e0e1d870bcd87a1c3d0a0cd104da85a64153296397f1c85cfd82720a410b5482d74177a087d0606704e61802162105067f8e6180215a505ffb28e479ae0a410554822a42ed21faf7e1c830bb2c730d1d0f7182ffc6a82173f651c8f35c2b3a163d0fb18594c2ac5ca398ad28347417fe1f290b54832a4185e0b5d0fd787da5f8730c910f6282cbc8fe609252eed6b0e615520ca91e6b630e617feb839041f825143c5af83930c48f3043b568838fc1cc31f4e251b83984ea8cb05c0723cc10ed58761d107330610f0e85874b96e903984a2a2943c0730bfd179f680e795c24f7ae01cd162c19018039868e87b8c17fef5d904ae855743c4609230ece87e7412261dff43ecb9f662d9ea7d9d064a5e65593187d98ada87ff411c6dbd9854385a1c3d0e09870ed585eac10d60c6b0ad58576c19761ebb040385fec10761e070fcd826d45011edd98fff82d9d4192f758c6eceb2641a6df5d98600834743ffed759706cb1364162a17150eae826043b020b9d042e8279dfdb21f890bc4a07642c9ea0c90f5bac964ea12157ac0ecc7ff4c5c5fed98f71858742af61d7b05bd85dec3ef61dab0bd5821ac18d6166b04cd8556c3d7608070ec382dac2e0e1e8705758241c14768f89526c8305545b21ffd715882f0b45b3164f506487adc2b6a1de11ccc855842db20bd105ac8209526e215e90b1c82e8ce5c208e2d26ce23643dc5c4d98fffac3642c3a0b7b25c8821ac3ace179b786cb436311b3303304497c3663ffa5242d86cec1646b81d0d98abba83258ab1e0d985ff87ffc131e1f5f0b0b8b2455eb2b059047dadd635eb30bff0667bed65eeb3d599564c6dd670eb25308ebacc2ffc3ffee9596dac9c3cc2c2d87598efe8e6fbf6b30bff50648333bb6b30d1d0f7187ffd6ab21d6725c893f14dc321e1d0ef68d70411261dab0bc38281c10d60afb12498b944f1de0bc30be1856f47691b559c2ac82fa541922dc1370cb1567e4b20936c2accb705f2b3161d370ca59643ffa1576f4acc30041a3a0bff0fff875743ebe098104f3ba9642c9e1ffd4b2c858743f123bd31ae0830543b561f6b05039bc9c3bc216d90be1659662af60b7b0bbd876ac10d60c6b0ec387a1c120e8a58f52cc2fa54192f259564c6296725620bc2f92ccd3646c11b2598b0e8551538b19259864a828b4bebda2598f71820242c361dab38628281c5ef19c59c42cb21641012161b0f0d876ac2f561f6b0bed82fec140e097b0f7185fb46ed2303304a98305547321dc2e42cc5e246c1188598af6b5a641011b0598ed5bcdc3a0b31545482ccfd453f32081b4b4c821ac10760b7b3257878733f3321090bd885dec12120c6b057585f836f333fef060a75e66144a0c14cbccc7b8c17fe1fff6acc85c4c3e260a670b1b877fc122e0ad30b56bf665a7323061169074e6660c2161d0aa2b0e63473316d90ef070e667f822f391b047f6662b6acd991830878742eda2d91053d7366660c21e1d0f84855147089d59985ff87ffde3320aa10bf887fc43c8e08c7051385e9c18ce6a5b05699ac44c0bdf19985ff87ffd8332310105698c0842c2dc1998fff9e7f5dd3216e70aa28b2044209ee9985ff87ffda5321e670b0baea6481fd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b047582bac2dd61dab0bd5831ac2cd61e7b047d8761c2ff6177b068388d4550e260a712b49083dcc8a0926e732c7b8c17fe17ff0fffaf19413aab12505bf87dfc111e161f0f2f82efc102e327f413283434191a153f76d282515674afca50eb79f2a507898265d94282054c02dbc6585ff85ffc3ffec4650fbf8223c3cbe081705efa8e943d1a0be5040a8e12388cb0cd305ff87ffd30ca1f5f4bd2661963ffec0655dd2b1e95a0ca313f05468579ba0cb1fff3abd8203d174a15e6e032c30041a3a1fff068a82c5413ce099f04c687d241006547afbd2c200dc111b7a584048c8cc15f597a58b0b87d24627ea8b8e3d2c7ffc3fcecba50eef6ee9617fe1fff0f8f85b9c2bdecba5989f9d5eb174b1f49189f9030b674b0bff0bff8234c19a61f7ed1d2c2ffc2ffe1fff0fbf8205c17be1e8d21537b6961002091d052a83345d34ab1b935a59d3ddd3820a950b4a83255524a099d06408318cbf21e9a58fd8824742dc630e50f90834842da609d30ee985f4c10661ed30ae982f4c3fa60c330f9982acc15161f8b0f3982dcc12160ccb05d9832ac18161d4b0fe594b0d278a1f312fc88563418c608632ea1826743c261d91054a825b415060a09047a7f2963f62091d0bff875bdb38ac92505c682954f9528b25187287c842da609d30ee985f4c3da615d305e987f4c10e60973050582a2c16560ccb05d98302c3a9652c30fdc85635ae4a0b71739282a544852cb25056e82374175e0b110abc75c9619da175105e679c962b4a17ff659282ebc162209c50b3c825e412526e4f065172c97324a1ee2c592c20043f62091d0f7185ffd63726b4b3a7b82a542d2ae9c104ceaa4943a7a0c810b698774cbf221ed305e985d4415660bb3296182dc415620b1105d7a64962b46d7a90fb16a49611a2d0f8e492c26b42f766389043d6c4963f6215a5048e82ffc3ffe9ec50eff87f5c131e1f1f0faf859fc15fe16177dac87d242b720be9674283434910a09450669be0e57b8a30e50f90834842da609d30ee985f4c3da615d305e987f4c1566087304b98282c15160b4b0595879cc16e6090b066582ecc18161d4b2961b6f14165a1ebf052a83255278a16350bb787ee5770a1faf39548766c2f361dab04358586c107697c505b8830242e221e6d040487534114a08dd05518b55c2f8a6e4f061765f1617fe0a89067682025b3220c25317982cbbb78b618971e282ffc14aa93c50f5f85635a30a6d430fd764f16192a9444f1e2c7b8c17fe176f41e2f6715af520ce2dee2eb71417fe0b2d5e8287afb5b8b0d1d0f7182ffdd38a176f6ce28338c15c61e630b31ac6e4192a8cd10f5f76716150e638904c37a7161002091d052a9d3dc19a2b1b974e095dcc152a1695064a9162c702e0c810e9e97e433d8b1fff0569b99143cce1d670b738279c3fce0c17048ba1b134d8b1fff506482d9b0d8b85450686922143e1ac54505f4956143b721ffd76a2a53158c8a09490ea4820741012161b048d888e43b56086b0ecd8281c150e2a6b057d85a646f5e27e2ca62f631417961fcb05e9830cc17660833247b763172e8a1dd305e982ecca5860ab104889a12c3ffeb1b926a2bbd04112a703b05f38239c165a15a33f9382a1c2d0e1dab0bd5876ec177625a4cba2fed14637e0a8b0f69856cc91edfb4584008247491ee15b30ed982ecc3da615d305e982a2c1996154b4ea2832043caa1e35054a83255c28a099ccea2c5a556371ed458559826cc3da61fd30b698252c119615cb04c58c395b289c545d06493c130a8bce850ef285f94d05dd945840082474161a31bf58dc82a542d2a0c9504ce83205c28b158d046894dcb828b0bff0bff87ffc2dfe177f73228285bdc8b17ff4e426b9162ffe1fff0b0f82efc102e60170646854fbcc8b1f4904c6b3a138c8b1fff187287c841a4216d304e98774c2fa61ed30ae982f4c3fa60ab30439825cc14160a8b0f3982dcc12160ccb05d98302c3a9652c371c283255608a0ce74a22c7ec42b4a091d1214833443e620c910b8885ee416e2764f0676834943a7af8b8d822c7b8c3ffe15f93e5487ee5770a08e739548766c2f361f9b0ed5821ac18d6083b04c3bee1411ca0c2568e88224c134616630fb17ee1709320c14ddc2c7ec42b4a68af064887cc42ea20b711d0482714114609290b3c78e163f621fff05f385634165a618968c28239d630a8985120c9c64410120c090eb682dc4183a1f6d7cc29a7159309f9858f7187ffc11ca0a2504498d63d930bd9910fb3626163ffe5d4306736c6162ee25c30e8c2dfc9c150e09870ed5831ac3f361699561c82a63bd0b17ff0fff82dfc131a0c16e742c2ffc2ffe1fff59428580c2b4e1dd705478347c3abe087f057f87bfc16fe0c1705dc82b4c8186a0c90fa76ca17190a1fe518808761c3b561f6b0bff87ffdd90a0ad312d4672174192174ef642c2ffc3ffe0be10b0b6321617fe17ff0fffb62143bfe1f5f0b7f87dfc2c2efb590adcaa2e3b10b17ff0fffb741541920b4f062785a5c2d8e0b6704678593c4f62174f0b67855dc159e1e2d2808821142c8a1f8f0bc7aac1461ca0cd123f99c7e419220a890aa782cb465822e513f178b4846341ab05840096f5ceff20b0d052a9d3dd63720cd1305582cd42d2a5773601c6f416192ab1b8ee82c2fa43b720d1d0f7187ffdedf285050f118248c122e09450ffe8d5443ec585058fffac4143f8e08570efb87bbc163e16e704a2898644209b105868e87ffd020a165d0f2e8769d51f181058600834743dc617ff0fffa0014162a17150b138795c3cbe0b9d04f3825143ffa1e2d757cac015e40a157b0bbd876ac18d61d8704838e5a3e40b1ee361028281c3b561ebb0ec38b503840b17c305e18550d2809bc058ada820242c361dab0eb587dac3b3617e10b4c82b642ac194058f718e3042b6a1f6b063d82fecbbd61ee31ebe92314fc81a805b11b8787550e21f091f4a6c016165a96596b4c878742c3a1d6d286d6001618021fff77fc82e05c5f21e46f7fcc30042ffecbf90fc087b5c3ee209450ffe92e450ff2) (ReplayFast.packedGroup 6 0xc3b0435831ac3d0e090704498298c769227e2d25ac2ffc2ffe1fff0b7f85dfc131a0a16cc5ac2ffc2ffe1fff485a85bfc2efe0a1705699b5eb216b17ff0fffb4cd4102a1de558a4b1cd419fe1ed704478587c3cbe0bbf040ba44d4c02e31df0f24855256f49c73585ff87ffc3e9209490ea48799c3ace16e704f387f9c2c2e09173fa274cd7dd2aea35489aae8d52c6a8e350569ae4d59a6a1df70f77a9f64189dcd358fffa54d58a6a1e57749a8279b2a6b1fff064bba4d43acdc535d3ecbb7642d2ee934dc9ac5c3c14bea7d905a77a4d7a26ab1350b56b416461a2b258d89ac5ab5b429d135d71ab84d3226bee45731a784d7746a9635471aa376415a6a0c90b27b10555de28634d71ac55dd41920936c71ac30041702178153ec85b1b2c6b0bff631a798d62ffe088f648a718d6131eee14c31ac203d4fb21e4edd1ac347412ba155d73ec7a8d618020d1d05ff85ffc3ffe0be9546a828543aba0c270b138295c3cae0bf7057787bbc18be0a5f0f2f87d7c15be16df04c082e7413ce0ad36c6aa20d43ffa16ad5df2a4165780a08091a9085f0b106b15a50f5bb399412ca156505d2831942b0a1e850f57859bc3ffa3881054c85a6417520b690ee485ca43c5e15cf50ea832b4165a099f0bcf8920418d60d1b061d8261cf6c20c8371ea8581c2f5617fb3f2078f563f620bc3476a82e0c61ca0d21049885b4c13a61dd30f698574c17a608730af9879cc2fe60bb30eac828e4efe60ba10ac482a25b32208090ecf8309525320c1511988241411f21f62d0ead736c3b561d8705f082bac2dd60c6b0b3585dec1a0ea870c76ac5f0c1786d2d55df2bab5410129ad50bcfa13943b3ea8051b4cae35335ab965916907ab562c360b1b0ed5859ac2af60847543874b56165a179f42728767c2a860b435c6a876ac2fb60bfb6a6aa3354104a7e40c66ac7b8c182a08a51ebe753563dc615b506128224c3b0617290f309482b71ab1d8771f276356190a1e4577b287adb51ab0c0105ff85ffc3ffeed5505c082a842fe21ff10f238551c118e17c705138229c2d4e15a70bd38299c11e21ef1352d82b4c3ed608eb057585bac3b5617ab0635859ac3cf608fb0ec385fec2ef60d0711a89e42ceacea87121078249d61ca0c850f22b6214168ded5585ff87ffd432a899556ca8599c3cce15670eb382b9c2dce1ee70bf387f9c182e16170f0b8245c2c8e757b0af3af6550f2af8550ffe83004ba76f255732a8281c3c0e1dab04358206c2f360a990b4c8f35c198216ad0bd8799562f860bc36cbc876ac3ed61d9b0abd9cb6c15f6086b0bc38a9a550e1f255ca2a876ac11f61d871cd4830043c0e0d070435859ac1036179b0b7582a642d3216a905208308454d20bb0ca2ac34743b360a070b4c830f42f85f855868e87b8c2b560bab0fd5829ac3b5617ab0435859ac2fb6157b05fd8281c180e17870f7d88d44dab65bb70be182f0c5eca7e410ace8230c12a61553050e83054111229e8c3cac56943ffe09676732856143d0a1ffd04738339cba7672a93e548766c2f361dab0435823ec3c0e39a8decac7ffc190a1e456c428259b5b2b0d1d0f7182ffd932a155d0f118248c2e261f130b1b876743f3a09130eff856d4128a1ffd71dc726573a2aa8b8c4cac5ffc19fe088f0b0f82efc64fe6016d0cac5ffc3ffe31010ec3876ac3ed60cd312d47ba5618020bff0fff830b5b22aed155d4a83104198e098f05c78759c15a69d14dd4ac2ffd952a1dff0faf8334d5171ca958600834743ffe0ad37a4a83454162a16270f2b87bbc14be16df04f3ab255ef4a099ed64ae32543c5a1eb6c64ac79159829f4958fffb42542fe21ff10f238299cd4b61f6b057585bac3b560c6b0b35823ec3b0e177b068388d4550e1d0958fffb5c543cce16e70ff38245ceaf615e70f168259c3c8a1ffd25c89d614464a65ef0f0e75c561a3a1ee34e8a8788c124617130f898219c186e16370ac78327c19be097f0f7f876743f3a0913418a879ddfa2ab1e0c18ac79157631fd158518b6214190a87d8ce8af10556829ed158bff87ffc19fe16a70f6b8223c2c3e1e5f05df8205c69d21fb759d2878b54749d9158bffb2855122aee45648ae2c642e9d89158fffbb85415a6fe150b138795c3dde0a5f470a8279bfc2b1fff53ec82d9c2d8e9a14f70ac2ffc3bfe1f5f57ac63857342a16df0b27a83243d6ed059592c855ec3b56161b0404b68562a8abbe4cd0ae9f642d9ec415460a7285617fe17ff0fff8331c192e1df70b878223c131e0b8f0eb3855dc15a6a0c9049b85515982bbbe555f2630574fb2a0390f276d056eaf6bba563d28555c101e8ba4e20ae60543f2e15f73b3da9f64109d9815e80a8595c2fee16ef042f9030d4fb20a4ee80aeff943fc21f170bcb8235c8186a7d9054b6ff9618020d1d51f2823243d9209c90fa38325c3bee0b0f0b8782a3d97ca15775064b6f94126dbbe58bb8a00e3b7cb15450b56bc96557cb905918d072f97e7ca1e451c5f7cf96126ed88506428e205e1b1e3e594b487b8b47cb9de504a382f1c3e4e40c353ec82b1b3bcba5e553ec87d3c12ee1d4f05a78313c2d2edc996272a37634bcb0801048e82fa5b5ca0cc9056485b24112e09f706879b904b7361d7705f0856943ed616eb1424876ac2cd60c450bc28761c1a0e08f7057b85f0c17861ec5064182e0c5eca17770f9c824942cb22591041c76b97edf2d2e5042b8307c6a320ab76742832147091d2e5f1728335c8185e2e5a06183004142216110eeba9394162e1e4510e0826c42fd60c1b0ed5831ac11f61f9b11a89a4eb49cb0a316272d179d650984e5840087ec4192a5f5f054585a2c13161ed30ae987f4df671b0e5860082ffc3ffe0b810bf887fc43c8e1da70bd3ac524c0226a5af7b2c347417fe17ff0fffb6d942cba1da70b7f85dfc142e0ad304c69d5ed828a1fdeedb2c300417fe17ff0fffbf5959cca08410f6b87f5c3cce0ad304c69d5ed624a1556feb2c300417fe17ff0fff82e042f021da10bf887fc43c8e16a70bd3823c43de2b1492d2182b4c3bc2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb37088206b9b9b0bb904c6a62d3eb9b48cb2d21a62d3ab9bbc4d5b26ad535f39a48cb2d21ac393f39b1fff5a6682b9417721db953628259c3dc6becd4e66a5b3411261d6d0fc8a13d4183a16534afa6fb363dc615ab0fd5876ac10d60a870bc382b8c11261ea31fd565b363dc69ccd0449beb35159a0808fd66c7b8c2c36091b0ed5821ad059a1653124962b361a3a1ded4166876ac2c36d1d10ace9e145ec9982cd8bf5855ec150ed475060e673363b0e08470ed5859ac2fd60b1b7b266d3362b4a1fff4c5a826348e0a1f0d05468599c2ace0ae70f738785c2c8e15e75da6b9d354a1a8eb55574822943f120ce71f91876ac2af60a87060e9fc9c15c608e7046682a154bea09670f16a7b13ce9bfb4d0fffb8d35a30a08e6fda6f1515f899bb4d8fff85dc43adabd4d76a6a9434184a08e771a6b1515d5ea8dd8f1a6c56943ffe0be946c6b393412cdbd4d8f718224ce18afcd0f6a6c7b8c3ca61d5312498f3841839b54d8bff87ffc11fe0aa70b5385b5c3e1e0a1f0b2f876fc102e62cb300b87a35226ad01905ef82fa5a30a7f5130c482ebc2b4a1ee30bff8224dfd6af64d0fdbb39362b0a8e4d8f16bbd93ec9b358b06006d9363ffa2e510b7e823ec15f61dab0435855ec2f0eea4d3165a44d3d49b1ee37126a42d43c3a0ae52465875b452660892f126f6c358a8a1ec30f86bf1370bea8dd8de26c7ffd1c1a8f0d0518a1635316a0d0d6f42b6c35a09a1ffd0bfea44d49e0a098d244287c35313216670ab382b9c3dce1e170b23abfd417cdd04d8f7185ffc3ffecb8d047f82a9c2dae1f0f050f8597c3b7e0817489aa8e955c8a1e8d05f4986254a1ad0193fa885ec41a12089304c98ba5d24322a2ed5c6c5d043dc1cb8d8fff82634910a0a8d0f868599c2ace0ae70f738785c2c8e0be70af3a9434145a8d8d66ba93c131b1b1ee330c4ac614fea208930bd8bfad41a120808c2c6c7ffc2e7227b1246598b2c177216b904dc8599c2ace0ae70f7385f9c182e1e170b2382f9c3ece17675846b1a343e1a96993f22a92343dc608930ec3876ac2af6210979b871a363ffe1de76a4683434151a15e7064aaaa362b4a0a5505169922c48520a8b0b458562d0d821ed30ae9830cc174a0c650b6985bcc17e615cb0ef982bcc5b36efa8ea46df915491aa709586c692363dc61ded0b298924c19c6086b0ac38246c16f6166b04048286c4211b08d8fff831f43d862e510bfe823ec15f615e70ed5821ac2fd6157b048d828b4ebdd8f0d8fffb9c3417721db953628259bce1b98b56d86bac343ffa913562a2a3763b61b17ff2d2185a9bd61b15a50fffb14348e0a098d054687c342cce1567057387b9c3c2e16470af382f9c12cea6c5049682fa59cca15850473a9434184a5c31735a69437af6a9a74e286c56942ffe08ff055385b5c3e1e0a1f0b2f876fd226aa3a5055f87edc17d2092d6732856143d0a0baf0eb7b671419c60ae30b318798d3c618e0d8ad287b8c2ffe1fff047282b95316ab80d047f82a9c2d4e16d70f878287c2cbe1dbf040ba44d5474a327f055f82fa5a03261893fa8b30343f6e092d673287a146fde1d6ee606c30042f620bb105c4a3ad412120b910520830843dc23abf054c6e0363ffe47052d2182634151a1f0d0b338559c15ce1ee70f0b8591c2bce0be745fabafd53feaaae9797467fd62ee20b0967fa6bfd6145acd74e7fac7b8d2fea1dab0abda6bd4183997f58f71879ec3b0e9bf5060e82dec10d63e1f124966fd640e21ee2f5fac56943dc61fff49fa62fd62b4a1ee30fffbb7d527eb09675362824b417d21ffd673287a1419ce0ca528c47b7d63dc6e5f50f29a23d43b5608fb1728a57d760520ce2f2faf70642f61a5f5f77aaaba4447185f58f71babd575eac1f50fc8aaba47e461dab0abd82a1c183a08cd044982b8ddaea1786e0fafdbd43b56161b777a875b509ea0c1cf77ac202555d20b896e0c876c3edeb1ee30bf5855ec3b620c1d05c4875b5f9a2aae904496ebd63dc61f894d7ac754ce189eaf5ec7a85dc43ada1f91427a83074e18a1ee30b298254c49263b330435828943ff61e07547a876ec11f61d8d17288338c2b861687222285eac17760accc27ac2dec10d6081b0bd8763d7e1eac8f541baaa3d63b5688f4e47adae4511eb17eb0bd87c3d63dc60c5147ba8d7043b560a874fba8b94419c6165323c89c3133eeb0afb12b0821ac3bda38d8c7bae5dd4183a157b0ed5a0dd32eeb0c010466a0dd43b560a8705718b94419f60afb0f7d85eac10d6166b044d8246c2f0e0a6b0404829043ba22ffec1bac586c11f6d1d104048b944c2e1ed75843582bec5ca1cd758b5685515fcea0c7d1728823ec19f60afb0ed585eac10d617eb0bed855ec12f6091b58bab81d4c98a0808d8bac30557032177170bac7b8c2f620b09103883073fcebd019653a888e5b83296750604a76d42b4a1fff04c289c7c11cd9675e33a82023cceb0b5b0b6d996138ceb1ee304498761c3b56479139b8669d63dc60c151c6085f6b94ebfeb50f71a81d5af6a987505318594d78ea0889703a8bbc41839bc758404a51d410d6167b05bd83074654278513e38b51d6fdde17b0ca3ac34742b6a0afb0f4382d7415c61fdd0f51969c330eb0ce305438561c3b56166b050db81d4101235c12a04781d61a1217b0d03ac7b8d55d21d530f298924c19c6086b0ac382dec2cd60c1d050d82c242f61d7b5860a85f6c3fb6083b061d876ac2f56086b0635823ec3b0e17fb0f438241df96a0ae3222289f8b276b15b305d987b4c17a60a8b0ee982f2c9d1679c4cedac30043ffec1b50bd1b70642f620bb10fc882e442aa20be70520832542fa20ce7052ab86d46d8215b305d987b4c17a60a8b0ee98b66cbebde1b58ad2833b45561c1b58f718c98c4925feb5868e8586c12361dab04358a9ac15f636d2c75ac20242c3622390ed5aaba4b189e6b58612820941012161b048d888e43b56086b153582fec140e0a87057d9f9044fc5d2b5852a833b43da2082cd15ac5694117217a9050c7f2d61a3a1ee3060a8eccc1076) (ReplayFast.packedGroup 6 0xd9c505718338c1346419aceaec569417fe0a317616b37342bfe1dff05d385f5c3d1e098f0b8f85d7c3ebe0a7f057fbbe742ee20c09681683434910a168d04468c4fd34bad65d2782af175113a4e8b060c826142b961faf0f69a13b4151692590f5f759762b727f510bd882ec412123f5d0ed5856ac3cf6842ccd2ec31f578ba15b943ac823ec19f61dab0bd585fac2fb6157b04bd85ec5c2ea3d90de2ec7ec42b4a0bff2782a22742d0a09850bb787ebc4e3e0c2542768206c3d7e086b064a820ec14aa0a2d0b1aa4ed41516168b05b887b4c2ba60ced062587cac1166174b0615b32a4165e0ab931797be762b4a0bff45cea42d44f6215b9444e85a14130a176f0fd7a6e7410120bd176e682ec3373b161b5b8e876ad09daf370c5cec2ffc1a1a48850b4682234627e8a9d0ed585fac3b3617b105d8be675193a0809048d821ac3f56e59d13d8bef34199de59d86008569417fe0be970ce7e676180215a505ff831f53d3a0809048d821ac3f560afb43ac93c15c33b871d0b42826142ede1faf0be88214414819e9d86008569417fe0a8905e88774498d2176f051687afc14a20c510fd782904150a0a6b444e859ac199e1efb43ac62a762b4a0bff0b0d823ec10120a89464e831f50eb24c692782a1c74130a1faf4276828b43d7d8c9d8ad282ffc14aae89d05f4a1c74130a1faf427687afc192a0a2d324599313d13b0bff13d89ed44199d889d85ff82fa50e3a083f678c8c4fc3fca15e56816adc751e3a1dab047db2645d12235c10b0e63c762fd6157b58166dc762c36091b0ed5821ac15f6c9917c2861c7617fe09d56ff6831f49d160cd30ae587f2c2a8a1ed3061985dcc14160a8b04198b66d503af91d468e87afd24b248850b9fa5a657f998d1d868e87e442f6217eb3c28876ac2b3a1d8710c99710bf23b1ee305ffae875316a4885492c87afd1c3a08090b0d82c6c3b56166b0bf5855ec150e08470bd88338c15c65c4304668594c18398e1d8f7191e44a8120ae339b887a8c3b56161b0ec3aeb25ec99ba1d85ff82b943d720ab9061782cbde83a1dab0b0d82025d83a92590f5fa13b5d55a1faf05e882f25456a176ef60ec2ffc910a173f0af6923a3e83b0bff0bf582a1c2f620ae304888348cda0e1faf3f9387afde6e2925924426a07617fe15ab0fd5876ac10d6157b0bc3a007524b2becd0f5f6007617fe48852e5b85cfbbfdb0bff77b687ebc148a0cd305ffa13b43d7e0c9504008300417feaeed2ea782ec44e3e0911042885544145a64c504048586c12361dab0435875ac3ed617db0fd5829043d8217d10bb7a07b43d7208254c5a830543dc20d0d24428789417420a55121482a2c2d161ed30ae985b4c3fe61e0b0b198b66c190217b905a08201414520c6312cd607b617fe15b50617855850d82c4ed04f06bbb62fd6081b0ed5821ac2c36083b05ff828b4c98a080906048309599da98b5060a83434910a0a551214a4ed41516168b1d9087b4c2ba60ced062587cac1166174b0615b32a465be0b2ee676c2ffc2e721eb9055c830bc165e86c17e16b13b648524884c276c347414a215a30bd885fac3fd60c1b050d876ac2f560c6b0b35876ec17761dfb0ac39fc9d85a21ebd050182f744b49ef6d853c8334c2a8ae2ad6bd6bcdb43f2217b10bf587fac10361dab0bd5821ac3b76163b05dd833ac3b1a3b2f65567cdb63dc6aa6d4eb682ec42fd61dab0f8d8761cc56e08930f52999233adb15a5068e82ffc2aa20bd10bc4877441712176f28e4876ac3ed617eb0f6d85f6c2af615fb05439cdc43dc217b1060a830747512162505ac82335ec9a08e305d585e8c3d7a17ab05018566c3ab6175d143c858e4165e17a904929ef6c140a1ed3048585dcc2ba62cb304e98b66b54db0c010ad282ffc2b6a08090b0d8786c12360b1b0ed585eac10d6166b0eb587dac2fd617db05438756c3f56084705d885ec42aa209110628829043d8217d1061085dbc3dc20ba10ab09710d9f5a0c1505ac858e4165e08b90bd48249475a62d9b04e988ae42ba60c6323ed73eb63dc61d530f299e02411c5d7ad85ff85ce415ca1ee50f5c82ae4185e0b2f05e4a1b053d5ae3ad04048586c3b5617eb05d8855453b59e3ad8fc8875b42f6284f50f0e87fac2dc2e4d0ced6c30042b4a0bff0ada820242c36091b0ed5821ac3ad61f6b0bf587eac2f620c510520855842fa209e10bb783434910a17a90492829542c3217730f6985b4cf7b62d9b054a824d33d5b15a505ff82a242ee2eaad0aa882f442ede17a90492858642ee61ed30b699ef6c5b3616832a4b7aab6176223590bf572ab62b6a1f910eb682b34199a1ea30fca78ab617fe1ebf064ab24b5316a0d0d2442a3cb42ede0a2d121482a2c2b1686c10f69830cc924a16d30ae582bcc5b367091059787c94180264c56c96bfcb4176217b10be8829042cc20b910404883742c35ff2d8bf58206c3b56086b0b0d820edaf320808c796c57e43f6215a5051682954c98a242949da82a2c2d16158b0f698574c186616d304658582c15e62d9b569683024b71e0b71041487a45a56a0b19048c8299417f21678d696c30041012161b0f0d876ac2f561eeb0bf582fac2f620bb104a882a041861d92d8ad5aaf343b560a252c62724b62b4a0bff0b9c87ae415720c2f059782f243d8a86c1611682005f85ada2d0516a88b44852459537ca832042da617d30bd887b4c3fa6091105058302c67a9da2d840085ea42c3217730fb987b4c2ba616d30b19b93241902a22d8516899a3845b0d0d554692213f85b0bff4b4c85cfc161aaa8cf616c2ffc3ffe1d670b738279c3fce0a170b0b8245c15a615456ae6610b61a12fbcd0bcd87e6c10d60c6b041d82dec1836e175060a6c0b7de32161ce816eff341036086b067582dec3c3a1f0904f06ff362f622109048485dec18d60aeb04f063f363dc608e90bb487b842e121f09060a830743aa609a4fde6c3004153216990610833041481abcd8ad587eac3b56086b0bf5855ec12360bb1040485e248b0a0c1cfee6c2ffc3ffe1fd766e68799bdb9b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc850ef282f95d7ba0c2d7741a0c0d2269ee838bffa440c17d21e455d41823fc154e16d70f878287c2cbe1dbf77b287edb75070bff2382b2a0d9b9aeedd053b72a0e3ffe91030b338559c15ce1ee70f0b8591ddeca0966c141c569417fe17ff0fffba0f52206b1034481bf40c2cce1567057385b9c3dce17e70ff38205c2c2e1e170b23a50f4910ad43d054687fb4185a15e7618182fa42d5a096777b285594174a0c650ac287a143ffa0b2d04738339c17ce84e5187283484126272a9120c85b4c3ba6179b0f6982f4c10d6087305d9820edf70a0c25041282024924a0a893bf970c0f62068303e2a2ab0f3fa07b1034481a340d226a943d66e6bb0f5a8798d0385ff85ffdd07a91035881a240c17d2a103040a87d2416921e490aa4b20f43efe0c2d51fe6240e2ffefdcd0f6b6c40e2ffecc3d04476440e2ffef2dd067f6840f674aebdd06168569417fe17ff741eb23f53ffa09f10af8b900c2bfe0ba70beb87a3c2e3e175f053f82bfc3efe0a77737ebbd94910a313f0596be0e42c920ba50632856143d0a1ebf0fd785dbc3cda171142728229461ca2d570b69924943da6086104399993bc80715a50bffba0f59b9a1e8d047f82a9c2dae1f0f050f8597c3b7e327f0fdbbbd942b0a1e8505d7875bcf952d9c55e1eb2c9413599ffd8ad282ffdd07aebdd0616a17f547fa15ff05d385f5c3d1e171f0f8f85d7c14fe167f057f829dddeca08097c1c856143d0a161b0fd79aaa42edda3fd8ad285ffdd07acdcd047f82a9c2dae1f0f050f8587c2cbe1dbf05df87edddeca08090f42890643add85fd8ad287b8c2ffee83d067882bc41812e6fd66e6823fc154e16d70f878287c2cbe1dbf193f87edddeca15850f4282ebc3ade0c253e549caa42f36086b041d8bfbbcdfb15a505ff85ffdd07a15ff05d385f5c3d1e171f0baf829fc15fe1f7f053bbbd94910a313f0596be0e42aca0ba50632856143d0a1ebf0fd785dbd09ca72a91872834843e421d9b0bcd8274c7e021dab04358574c2c36083b0f39a5f1391fb0bff0bffa43f43efe16ad6a1e643f62ffee83d66e6832342c3e0bbf193face95ab9a08ad7abe856ac17561fab0535876ac2f56086b0b35875ac3ed61eeb0bf58766c2fb60a0705f58776c180e091b0f7d85a641532ae3d41bea12f41011837d8ada85dc51afacd7d04d8825442e52240ae6bec2e244b3d8d7d9e1b83003eafb0c01741ebdaf42ee2a07d0520a11f53cfa1f6b0475833ac15d61dab0bd5821ac18d61d8704ed8206c2f360c3b0b4cb44f4198216a904d882e2544f99e7d8f71ba0f5a8faca7d689e832a44fd21d9b05cd8e58c3b5617ab05ad8761c19b60c790f7c8224c134630d6e53ec300584fa09b1060d831ac3f363c370b4c689f728fa0c14e13ec3005d07a0b891cb187b843e8216991acb82e6c182a17ab04ed85893a8fbab8d0600651f62c4a1ee3741e881dc1125847d8600ba0f4ebc224197d1e82f44114a09b1066085a643b361dab05ad821e59f51a07d8600ba0f415021dd14bde826c5377a24197d1e8229411d20951733a876ac3dd597bdf41e87fac10367ee10bd5821ac16d60ceb1ecb66ef7277a08eb067585eac10d609eb0bcdb44f412a193bd8f7187b856b7a0a990ecd82e6c3b5617ab0ec382dac13d63d9704a888d245aadb5bdf41eb46f42d321d9b05cd876ac2f560b5b1e6b82dac13d60cdb063c8f65c12a2082504d182be3a37b15b5741eabaf43b563cd70554822a412a215610af5821ac2ed5aebd8eb587bac733e0950fb5ec3005d07a82bd04048586c3c3624190ed585eac3dd617eb0ecd82fac2d320a99689ea4af415020c21127464af61802e83d0520830c5627982bdf41ea4cf5917a17eb040d8306cebc21dab0435831ac3bd615db0675820ec3f360a99425ef62f4186233710f70762f62ed21ee10b84ae4f41829c8bd8600ba0f50e7a1f6b067582bac6de21dab0435831ac3bd615db0bcd830ec1532973d061085da413620d095c9e88e432e7b0c01741e82904186233a8c39eeccf5927a0a990ecd85e6c3b56086b0aed8761c1076d53cd99ec3005d07a2eeec99ec3005d07a16991acb8766c2f361f9b0ed5821ac18d615db0ec3833ac18365c016a9ec7b8c655e17d10f7085c24182a3e035c9ec7b8dd07a09a50f298554c45ddc93d860088abc184209b0d89ec33041361d13d8adaba0f42d320a99055485ca419523cd70ed5875ac3ed6240ad71ec3475d07a72a9067482da416ba0c3d04548570c11860ca51f877e8f7d07a7ca91b789caa462020b9b0bcd85eac10d60b6b041db2b75d07a080904528f93c5aae3d96de1efa0f42f7665e1043d7b0f7f6b2ac3d8b56a3763987b0bff0fff8263d9b9a1d66ea1ec334dd7b9943d8fffba0f4102a1de50bf287d25316a0a17040eb20f3d07b17ff576e8797b907b0bff0fffabf75e5ba1f497c4c825243a921d670b7387f9c2c2ec545040487ff537b9afdd85ff85ffc3ffe1f7f067f8223c2c3e0bbf040ba44d43c92154904048c9fd37bbfeb5111c7af7617fe17ff6eee85dfc3efe0cff0f6b8223c2c3e1e5f05df98b2d226a09456ae67777617fef5cd7ee6bcb755dbab6dd064285795316aa4b52382be7759b9a167f74ee7e7763ffeec2d04b3956158a89e9dd85ffb3734627e15ff05d385f5c3d1e098f0b8f87c7c2ebe0aff776e829dc3c8a871d06677bb76128afb58d76ec2ffc3ffe1f5f66e68279b6dbb0bff0fffbeb743ace16e70ff38285d05b9fadd85ffb3734131e1f1f0b3f85bfd15b9cadd8612ade6315bb9d5d716e7cb7617fe1fff0effb3734122de2dd85ff87ffdf9ba82ddeae68585bf9bb0bff66e6857fc174e17d70f4785c7c2ebe0a7f057f829ddf6b20be90adca62d4627ed0dd706e9862511ba08090b0d9fa24123588dd8f7194c2446924688e86ec5dc541bae0dd8f16be0e341bb0c010ad282ffd96ba1dab0fb58766c2fb6157b054382a642d320ae306719434419f61efb0bd5859ac3bb60a6b47e6829041952ce4d0fd772d7611f68e4d0ad28347417fe15850f4287ebc2ede) (ReplayFast.packedGroup 1 0xfffbc60c2fca1fe513d898b2dd7ba0be9506496a7c17fef1830bf287f944f6262cb75ee82fa54192cdcd20547c60f620698b5525ab6c350506))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 4] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.upC 18 1 [22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 29, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), ⟨(m.upC 35 0 [34, 39, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 35] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 52] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 42 0 4 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 50 0 1 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 5 1 2 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 9 1 2 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 2 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 25 1 2 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩, ⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 3 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 38 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 45 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 3 (by decide))⟩⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b68 : f 68 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 136, 142, 155, 193, 214, 249, 252] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 136 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 249 ||| 2 ^ 252).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h252 : (2 ^ 252 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h87, h120, h136, h142, h155, h193, h214, h249, h252]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : assign p 126 = false := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b43 b60 b68 b71 b77 b96 b107 b124 b126
