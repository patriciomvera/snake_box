import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))))) (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 79724190736521)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 97316510998665))) (.fork (leaf 114910844559497) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109330011296305306026116))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 18143619768341) (.fork (leaf 48929945346057) (leaf 48930482233353)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680279)) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127007486189767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127007083520135)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 48933703852103) (.fork (leaf 44535120453641) (leaf 44535120437257))) (.fork (leaf 48933703852041) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131406606508239)))) (.fork (.fork (leaf 122609573945487) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085573325) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 141302345490649) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 62129454243881))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))))) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 17114816731))) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4260199) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4456929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1138723) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 136353133035596))) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))) (.fork (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe593644b5838e80e940ef303c321e201e2d63a6123e8fff2c9621188092c071a03a481d710ebc0761b1d30f7b2c7aa16881e0c0e5607ff964611c660754075d23af80ec4591a456382d4c0ec88cb604ef577783ab217c2ba043ffcb1fe59134613163a43fd43ffc1fb6d8ea2c83964350fdd63a213bc58cd47dfa3b9916a658a71ffd0b5602d5164041f760fbf08d756eea90083ffac74c3ffc0be807d403fe03fcd13bc58ab6c7401f7916a743b61fbc0f062c7821d500ec5639e1ffe58ec03fd01f4ac73c39580fe163a60fac09deb19b09deb17909de078303ac81fbc58d303f701005b156d8db42088399c0be1633a1ffe58d707fb03e9ac6b41fc2c66c17c01ffe55ed1f750fff072d03adc1fcc8feeb19b55ed1c9f58c2439601d680f080f9f03e881fd00fec58ab42f8162a43ee41e081fbe072a03f7162ed1f3605f0b157075803e7162b11f6c8f9b2a2935a880b440b4f02d5162bc17be3b9eb15a576e0fe30cb6aeb30f9b072b162983a055c99196d610e196d5dba0802849047ff81fb0b08e8cb2065b014e03fe086b646b7a32fc198c0cf30348834fc0cc40d4a2c35a209808c40936071981d281d748ebf076301d9112d4588542d102d4c8d815c76b0ec07566a8ea10c0930a47b5102382699134e8e9b592283a790e98d38102785604908b8811ca6e289a644d3a1d31162e0b1b29c0813c08af03abab0c28782236021688511487f1439501d600f7c0fdaa7450fff2c2a83fcc1fec0e5b03ae01e181f4c0fe607dd357b50b455ca26a7e072a02e136135174c075e03ef357dc7fdc1d60b092d71d45a987f1aaf8a3ebeb8f41d601d640fde07ed584083ee35dc1aedd5c9ab01a57cc450b01e085114896a039516040ae3ad2012b9fa16880f9c07be03f8a19780fe05303450f8143014f40a7f0278013c4b03a88bb2c0f31af922ca113208b1035f80e1c536da4eb34dbb03758182c0c95fad16361db29afd5ea28d7c91650899035f80e1c536d293ab1af43d942b1c0a200a1faea30b17039515f49142c07821445225a8165405942beb34804ae7e85a203e715ff11f1c57a71eef07f1432f0170918ecd7ed422f14c55185c0b9b02e814c3d0d780a1f06bb8ca4477355fa4143e0ee62bd3876c83f12170918ec87ec19c915731ad868a7a0278030b80c300b9b02e814c3d0a1806bc03db21b681b9745420fd80fb369000ce4ab5a43ffcaf76d2012bbca1e1916543beeaf940782af7d040047ff820381c8c0e4b072da3978af6ed2012bb714921aeec38da0eb0577907ef15de80eb00f0603df0a22912d407ce03f801ca81f36578003c115bb9adbc577d43f8a1978af3457a503f121fb067255dee8d7c913208b28bf041afc06fc2bce95e426adc1fb00902329199b95222458d81f898d7c913208b28bf041afc3291037e0170522600dfe46ffa1af01af6071006d5037ac1c1e578342a094a1693ad4c4114f40a7fa6330ac72bbeb5d5478d55c790b455d16a4015b6a0b24a22a1f3652010759577482d5021daa8f4a2291fbc576e27c8575a87f715d603ee43ffc0a225761439601e100fa20fe643fa03fb80fb8d45345a7951447e7c1fb80f04288a45ef81ca8ae2c85a203f8571ea9f10fd7839601d681efd5d52158f5a9a1ffe0eb72b390fe682e121fc50cbc0b532ba32175086f68ee66a8f238692068bf260f9d5a8a1ffe573d456395cfd1d74c66c0e6d288a66e556ee839501d601e0c571d475901f381fbc07f1463b23ffcae50864607fb2197816a6551e6b8b03b9914562fc96991437bab9315c5ab91c3ffc1fccd6a20ff107f147ff957b5abde0b531dbf07cea8a70fff07dd21f280fbc07dc03ab03efeb7341fb0795a570b144521fc0addc8ac72b8635bbc0f9d514a0f915bfa1ffe0c662b80a3dcc0f828f8e039e35bb98d800b53ab570fff2b7ea3fd9adf55bceadf656f15115288a44b501cd81d160746473d95bb9158f5a8a0fe287f0246822d4eb7755145192d5b940fbc0f7603ee039380e7c896a2b6f48d0ab6f5452a336139ac0e304e6d03a115b78a2df23420b440fb668c7b1b00743c1ef80fd807f169ee01978670651762b63a120423d0516f2b6614c49143f4c72142c0a2703f613c48a3081ecaa34a56c307ff933b293ac28acad7a0740508b94ac498554e360a18050e2b5cad36c3a041d010f64b1a146bf040b87a9c1f380eb007ec2b1c8dd001d645680432f03f780920d6a5449b8399c1c9e8b53abdb56a147f701f7116a7514e0b848c7643f615a04ab5654206ad7a1858185c0c2f07dfa10c0acc492290745ad5d91aee8a1f035e037d81c34254b46372289c1454056a03db21eb9a8208468023602cfc7eb4168aaf6559e01c9e07de07df81f700fc0d4536af2d1a783f8b5958acbc567047f503fb81dbc85aaa8a7566e42d155e482e1356acacc48b9a05cf81dc50968566302c8156c1aa75569e10ec1d12a840d51e4773221d8745c1241126e07300733838dd0b54551d443b0e328288957941cac05c2463b356ac0fe0545345f7817e017e60c8e03a2225a8165456412a9d1573909e00f4657bbd2b182180d5d90d7c8d7e2958930a81e8ca09467d307ec0659032d80a6c0538029d07fc10d6c8d6f435c232fc198c06640679833f81a5c0d5706a5019f80d2c561d03b2039a80fc0d5f142d10d761a7c48cbe092087ec2b01224d81d7e0ec603ab22d4caa3c8430039b225a810ec0e8f6a3714ac48f6a09a744d3326140e988e9e69c08d5a41d36852c24c58e9683f6157dc1c9e55f142d102d583ff885a828b9a25a80b24fa0a09208b532af8a24dc0e600e67abdb55ab2ad6d3ea856382d5ca643547aabc8d5d96360157940fe28b53050fbcdd8288d5d183f61576cabbcd20126b721441b1943b9d6bb085aaa7bd07ec1a6b1ffc83f61574d169e0b53073fb573c3a341fb069ac1cfa0fd84d8c465705119b19288a47ef0124118ecd5b642d803fb8a8a6d20103fc21d090cbc0b7e4380235f8422e55bc2958b3f9850f814380a180ede47ab240b87b3d56bda40207be03f8a1fc00cbd4c5e0e8854536a8f0fbf87f503fbaa29c3ffc0f8287c407c7546983b8b43b00fd853452aa9a151009e004f121bd03d191e5e85fe2aaa83fedab108bda02f7080f118e68d474619032fc1aae0d73030826235147e0c9b42d9017056ae03f4e0fd8497b24b7a80c49db60d57435623569197e06610663033e80d020d2a035b033fc1a5e06ba067b155c50a1c050c2ab40f5a83f614ac5a868555a2a2c83d69aace856e6649118a47b5c10010c7487ec02bb22bb9082c081742630211c09a2b54e51462192a4bd4100114cc0a6b04dda267e3bbc31984f3b552e6aa08c6605ef81440aa968d7e2aa29550c7a3418300d9c06f1038302479aa76123a1b1e06d242ed46516a27945a91afc0f6b436321b382086d6d217cd3b52142c0541029e154b80ee28a2b051301fc51ed6d34505ef9513e9f441fb0a68a2f772a9083fed144e0a2a07b5a3d69a684122929a0080f2a8fc1fb017be4d2fa7d107f007ff95188aa20851603910391c0ea20ef307b781f01aa225214931d096a1cef0fdf07ff953fd0b9205ca03970397c1d7c0f8707f935409196c4ef744b50e8787fd21978a28f26321ffe07ec2a39a32c81966065a065b0299c0a6c05380539814e83fe086b646b7235bd197e066106630336c19e60cfe0685034fc1abc0d0e033103528a9bc8e46039201d48a8d21f065114d4982a5981e08a97254bb101e01ca80fe28400448fb5309118c08c7023201c68a62eb5e70513828a81d1c874e474d2b7fd09088a0757f50beec61f410050920d3a142208d560a8b004611c65072624c607d882a1025a80e8cb5d646bf038ca9f4c11881c66074a03aa01d91a958896a0e6d203c2a532289c14540a2b24c40e8faa33283108e542f77189b81d31134e89a664c283a79a7020e9b42960860074b42a1c0a8254762a46211881c6607542a33280f08e54074c42780736aa44a1c9893061f62080284906a40a110408840e6a6a2c022f87195480ca8c284f12a3e01d62a2941001123e843e043f81ca1420c38ee1c74074a24c18f1a84ef039580e54288a4759546ca9a28bdde9a9551a40f040f9ba83b075003bd03dcaa29c3ffc1d74cf115083876482c8545b8737839e80e300e6b074503a1ea29c3ffc0b223a1a0a1d253a0d8c8d8f435e035f80e214c6a1fb407bea84107ec05efd078820021fb09a5ec96f44c58293c1aae86ac46ad232fc0cc20cc6067d01a041a540d47035b01a381a5e0cf62391950dd09a2882a8eed07ec057d015baa14c1001123e87ec04150222c102e893256a90109014a6354e09a3040043f6015d9082c081766b6810900aa88bb309a353ea2a0ea1641645d50111f6c8a1f2a0894fe11514054204b514fa51afc35d617b7516da8b5d40582002247d0fd8525223b52df740cf48cf74330819901a1744625f5e1d02a34a53fb07db34ffd6b383b6e9dee513903f8b3bd03b642b7ca7ead3f7277bc98d9ace11cd473743b5d0e7cd3ec03f021978145653134278844c69b1c319817bf469e196d4f721514dd2e0b848c7642fc02fcc1e8cb7430e8907ec0ff834c15a2b635be0e8c85f08d3f07ec0659014e03fe086b646b7a32fc198c0cf30348834fc0cc40d4a29d103fec1ffc0fb229dd01d1912d4203c29e294dc43f042ca8a77a524d57ff210c010ec0ee7589bc98982a094ea508614e8e162e060e29db225a83a3523410e8cd3a729d48bff98e6a07e0458d83f2d8b0247540773b1ca83d2413c0408e1e920860056603f0323645eef1c961fbc07f0101e14e01a7162f7723950c4dc930a09a744d32c908a702538d104a01cf91cf60e76439d34c8d4316d80a12d42091a62b11e816fb8c4d8134e89a663950c908a702209428b5d315a7798400820034dd1a34a211716fb8c4d8134e89a650238c908a62acef341290fff28d282d3a46841fb0422e09a6589b52e682e0a37f91bfe86bc06bd81b401bdc070806d50383e16dc10050d7c06ce194882479091cd35708b2822f910b4082748984d7b8200a9414083c4d7763ea845183f60289c14540e9e474db4d004078498863da833d93fe00cc606ad530a83f603329406ace4a19ccb17e629f0d474352235291a968cbf03308331819960cdb033a033cc1a7e0d0e0673033280800891f47ff81fb06bc2d1590242211e811ec0932440ba2d2d16cc0a3b8ecd105fa62b2ff11aef0e56144521ef80e808b2aa07952b1261520949ae2b5d68278013c62cbd49351fbe078207cd827781ef607ce0783530c83060382c1c34a66aa606473b0e8107ec0308a184917ee0bfa63e107ec029c3888856394a10a5f4072a297da1d010be005928d275275a4f35253297281fb80e540edb443581d600be007ec03a02287ca404c9d20ff821ad98f6a0cbf067981a44134cd2a9134f043003a021ca80b24103c46bf01af81be606fc038201c38a4f287ec03f714aa01d1c05f002cb08cdc0b828dfe46ffa1c050e0486bc06bd81b000d8406d006f3037b81b540deb070781b201bb4528503b622b7867244666076734ac50a1c050c0767a1da1189446a80875a2a2d3f7939d20fd84d2f4ff821ad91ade8cbf0663033ce6c7d289678fc1fb0466e05c168fda37f91bfe870145ed01af01af606c00368037981bdc0daa06f58383c0d905285056f119980fc4b39203f601d601e7c8a1f2697a7fc10d6c8d6f465f8331819e60d4a8e55412383d10b17058d840f11afc06be0362037cc0df807042935949e00be12342a4ecceae5e995274102f0edba93881d0175281f8a6b36840142cb01f8976b4841c4a99072e039421c610be02ffe57fe817058b02466c63aa037f91bfe8701471b22d1c0d780d7b03600394d0e200daa06f58383c0d9107a2090347f21a2c868c465f83318197d1db6a4808f0603f8b49101f3749160800840829008e4ea9008fb6856394905630140168ea61d021e0c0782290f14884a4548f6f07d383eac1cf487d843e4a32d817bc09de29180bd303b542d280fd8518568c322c6c8d423e5a99688cb62900839380e7c89de0288046ba901535b2468415180f94d2011f650ac7290894828a4265216690a238d95e561c621dceaf2b0e8d0cb69def0e7a5795876a824081fc5196c072a2905148155ffc39ea080285c242a502a5863007f664af80bdf9deb0adfa2994d6c8ef30ac7a3f50ce764bda332c1ae47fc216a53b420b453b9e18cc0cb605ef01e080fd80fdf03f7012411ffe51a828d5946b8a362d1ea449b1469c75d4124118ec8fff28d9216c00b62072c072d03c2c0fa20fe647f503228191604b403a131b010b440b4628e0147081f8ed1cf44ed0151009e251951e5709de19c9147200b244d7342df2b26d948c2858144c051407b3a3d599a3136660b2851bc0b7d0b17058d816f91f8e8dfe46ffa1af01af60d7706f701c201bd60e0f1948d0e5a8d3a88a87ff83b7d1dbd469e1ffe0f7e28d387c087ff81d68a34e1d729ddc1d021f6cd1a344b5012d073741ef813bc5197071b03b981c6e07710747946610b44466c1cdd234b91a10e560759519482884d9883f801ca80f9c518e42d1119b03a043c181fbc48d043a0336892022cd3f59b18712a7c7079185a5357ba786b45f462e6a0ff42a702a789ad7265e62d806124308a2fdc178c109364cba065831d234fd6e7a1a820e7c8e7f473722d1de6943ffca2d63f6e5114ceef44b507408200a118108c2d161422c01b41104e86bc020f382a8200a124108c08461445981160fd3c33180cc4bdde0800891f446b0234c102e893244c78840513dc1342080285094284210b826754504a28c5144432f143f50a853bc61c8c0f72a27350fe03ec01cd289cc1de80f08513d287f0f1a832f143f59dc8854292fd511a03df144c1142c051028992197a88ec95f10968d916a1ea512842a081508a1fa50fe03fc141343a354474a1fc07f80773b3b9109684de106bf01b280d9c50e30e8d35fb1aeb235fa7724287c0f7d443a19be0484447b011e8102e8932425f028ec14ec850113e750f52880215086e968d7e035f01bc40e08070e17c10d69117b407f1465b50e6a87e81fc5196d43ba0b828dfe438021af01afc0d77070301bc5e4fc32c81514065e287701fe06ba28bda9ddf0bdfa1cd0bdf1ff70d7753c901239123ca13042a24d8787ed50e4a2b4451987cdd0e29c11d04d83c10247d0c7487ec286021458145c0a2f039103a7c0ea20ef603dc1434da07839dea1a00ed2425a4ef6828893bd509600a8a1ba5a35f813bc06be0378837cc0df80704053b2db056b5c05a40f79040142e13427d0a940a96072583aa81ee6081b040f817380ba250af2771b1df915141fd76e9750a42854a2a2812d4374b677408778306040f19caa8d7e03830be68240812d010ec09de028850088288141f50e62076003b103c5c0f8c2d3a46b3235a91ad68cbf03320332c197c0671067b819c0a0fc4ef54545012d06e96877246bf027780d7c06f106f981bf00e0836711ad707eaa81e0e8a83df027781e0c504b0759507082d211e507d3a040057bb91d6c7904503b102f072a277aa12c015140a7b02a1025a80968374b46bf01af81b9c06f106f981bf00e0835ae282ca3aec3e90877047e92169234c439ac1cdc8e7f66c5816901ce6c7941f4e8d5695eee468424298e76a2a584045d4a410c0a08e8e33281e0718a82223af8a0783a1e1d64503c0735940cda07a8a8a025a501e97fad00e84b52fafa3c6212c8096212295c84819c528cc0cbf238904006812212c012d404b4073fa39b90b483c8223ca0fa74121c890f440ba11a9c84d234122644fc81abb039b90b4839fe12ce105f5ba5a1b411b4e8d7e035e01b080d7c06ca0378837cc0df8070406ff0389e805440f16fa848d048994fc08200b3e7c63b523419f8ed001481e235f80de207068f7b4ffe077f8d67277ac1005092085c2463b244c820788d7e0378837cc0df80706038513f2112e404ba040d02e780ba437d427e793f2515564fd042cb0721516768472023a0313909388cbb064f0193816ec05c15ae1237fd1af60d8b036f037ac113ea2f644df22c2c14f53e5a0c18f23e9f94848827e4a183015573622390a38220f032fc99deb0ed6076581db19deab7d40899040f11afc06f106f981bf00e08070a27d021005092085c2463b21070104e856002150bdc5155635b342cb0d719176e0baa45e713e8916ec049c44a3023ac6b84864e189d10b11b028b168e42af7185558d6b916f685ba0e42a65d5191e841c031308ee824822df91bfc86bc0368036ba3d2c3ed90b543b6e158e4f5e43c1010011ffe4f2442a302a38151e0e4a075303be81f3e07d243ea010051cf4ce6c458b82c6c1f2ccf3d03b5214449e50843002b42f4d41a4e9f80079ba19908ea88d6a029f02a182022bcb3463521c49089808960314831581afc0f5f435f11678413c3ffc9eb2878803ea139b47f9c10010c748fff2792a1518151c0a8f05cb039281d4c0efa07cf81f49171e4f3a458b839e916360f96679e81da99e6c8511279422fec08600c87500a0568a79cb1605707aca469e453c8e16360f9662bf458183b5214446af68b17058d82c681f2ccf284218015a13e643d350348ad6b460f505a491b63e040b8307822360074091a40400831d21a453f6a349a0d6c8d6e46b7a32fc0cc20cc60679833c81a9409a744d3281189dda265e992933f208028490446582478747c1001134e89a6589a0c4d9944a098f18208351d0d488817465f8198408340691068f82b3d157cbca403b622d1c245329ae17be051024bec8d0832f35e784bd825e97c24d7591afcdd2e9321234217bd363a08008429026482b3d17662e5e1afc1b1218e48c7358cba05e9ba5903c8200a17090a940a9603e883ea81f2ec7d60f950d16468d232fc0cc80d47035b0356db03c100515b4856c4210a794839501ef81fbc4eb8246c01e089d688a2b273713b0d0d9c8d7e275e215982472247908e408e726bba1af0533e8b7602dd13a809d56247a0f044eb34543028ac0be137229d5a90114389235f80d7c32910e814e6e27450740863b236691b3686bc06bd837c80e200df702cb0323d0c442cfa092085c242390239c08e8049c436821b491b4e86bc06bf01b080d920ddb06fb038681be60e271ae5a1658629085dc0ab532914439035dd0d7c8d7f435e035f80d800d9a06ed837d81bfc0e1a036901be80b2c4e7802f84da2a738a12209ce8055a0b3d05c246238b66459fc12418aec84726a810adf9cd5466c0e8905105e83466c0e794e4445ed139990be1389208028490673021104110e05f09c834e5e42f84de08200a17099ca6854a054b03dcc0fa24e5502f807ca85930801856b417c09c904e4d43ee2d7ec17be1fe29c7a0f762724a28ac8d74c6e48d741df98f5435d5443b0738839503f681cad38fa1c9e8aab059310ff83df4e2f8593017051bfc8dff438021af01af60d7e06bb837c81c0c0df703788bf25ad7410050b84cdda26f0138909c3a854a054b01f298fac88761cf705c2463b21858185e0fbf5ae322c9a6c4d386912d64df01df7049042e1218309be68b9e02e901df98f540aab0e42a17052078847206ff237fd1afc06bc06bd837cc0df807060368037ac1c1e0596059da12710e70887623b92d75517cc8b760515818d80c44215e110aa2c2a272537509bd687c945930d6542078913206bf3c6da46821cf9164c1c855af38d65408e80746509f032da4b9c2c9a37c4170918ec8bef05f901f79164cf27a0b848ac726eb22e9e6d4c1e081f3737360b2846be66d5035f8752886ce02a0afd583f801f381e0d37268cd83a2e9b8e4da20e810401458f0d814466e2130081e2bf041afc06ce06f981bf00b2c4dab0413a10050b848c7645158c6819b58afd545db818880854042c05d5242ac647cd71c875c239d2a6416523114170918ec8ba605f782fc80e88859481f946c066cd23f789b380f1b1a6d8ee787830d36d1a5c3c1a6cbc845e69751f366c6d36481fbc4d6c465b13478773c14404af88ffb9a3d0d4a408f0b4a8d3f211799c105a48f2d0cb602d246eb9e418df785f30ada8248235dd0d7c86bc06bf01b180da40460644c84619af383ed9163734020802849042380107889f4100509208d7703682fd99a6e21d09168c05921a0c0fcf8fbb232d859737d083ac4d5b85e382f18134c8acf4679a19e919ec8a9b065f81984198c0d47035b01a381ab433750c254c8e07bd83f7c0c748fb6669aa2fa80bec0bee05c3817183e90877064cb8355d0d588d5a465f81984198c0cbe067f834bc422e469e04d3b34e89a7a865e246c2d86a69d881a57a6529dc743c2c5c16360e8747e53236e34941fb099644d07463303b6d9a3c1d028e8325be8f6a37dd18c8818490c22b33d2616a33cd19eec997465f819901a8e06aa06b5042519b7cbff90a82059218d0a35f86022b61a709c33aa23d40845c99284cad03d42c6448f48cceb0308a32fc159e8c0a067982ae8590e269e99b88b17058d933f914fe0541076da1f8986f21d021db6ccb55e993ca446aba3569197e0cc6033c0351c19ec313604d32269d944a099745cba2ae80a9c2b3e165c169a080086124308b1e91175c0c0a065f9265c1a3609a7420d0aaa831d31ce8636a332f66554cb3453f8150499a6208f485088425422e473a99934cc848508845c8e82496f266481d0109e2059221bc8f269018b1b3a6600845c997e84f01048a164886f24c2a1e7747cd41292117104a330a8636a0e7e59ad82c78651c09a7425e47c385158bff83a34bff83a0415102022865e03f8a2d1a649c18e97948b58226150355d0d588d5a58c8832fc0cc20cc6033c0351c0d6006b606778357c19ec313604d32269d944a4969463b818b97f851d0494bcc0ce4b5c303c0c228d5764a98d5a82e123f7c9870af774483821ac197c866043312331d1994873e47db83eec0f740cbf0330833180cc80ccb033a033cc1a140d16034d01a841aae0d5e06b301a0819cc0cfb06b781a101a964c4b03f0219789890a03b458b931610b180c0f07d9a30795f82103c659e035f8172e8df3037e017865d9418e918ec8fff02c731c8c183c8c0e0643b1d3c0c900792427888cdd9b44169091b64c4725878f3a87ff880ed162e4c4102c73242249241630181e0fb3460f32cf075288b97661b013c43c9530c098623eda0c748bfb0643a18a84625258216941fc618cc065e07bdcc2884d3a2699131eb21e0bfc473a0c254b0e458b81fb897848b47058d81590981007e2660e215044d981d022264103c46bf01c380e80a6cc61c6817055ffa3605053d029fc09e2079e46ff237fd0e0286bc06bd81b0260351cc40fd9300a0e100daa070781b22160ce69497b48bab18dba331819f6068c06b792fa0134c8cf3465f92c700f6485c245138bf04408205c257e0840f197cc8baa46bf02f480e1c31ca1314098b02e12bf0420788baa46bf01c380f648a270318043ad40bcc6a864494bd6634501d014226bffa134c8cf3467b3265d197e0cc60605833e80d020d4f035801ad80d180c1e42f332c7018b6852a10b4a48fc53b417091f6e4bad42f082e189622898e04d3325101f66afc1081e22ea91afc0df3037e4bb185d52d6f00b2c07da4623b5c7a5b99265c172e89a744d32351d0d488d4a465f81984198c0cdb068b034b80d340d57033501a0819cc0cfb0695848a496228400602ea422c1316468a0417820c8097c041a192281e4909a8048447a7a148896f88c1a048fa1cf909e2112a235082a2d1f668a4e02c63896831d23ffc3b868c1e4607827280adc0a766492858e85d592da4134e897e07a7a28a820788d7e0875a312a562410010c748fff0679a19e919ec8cf7465f81984198c0664065f0334c0ce20cfa03408351c0d6c0cff06a701ae80d180d3606ad0337c24524b11439f32c700f608a27259ba1318102e897f259e03079181c0c0f04e50321d0b1c8a764553032582ed42fdc0bf80fb343c9213c6350d2cd117ec05fc4575063a47ff83079180e0c0e06078321d0b1c86481ab9280381afc10eb4619125e88dd40792426a0842d09e2211e0455a8cdc12948a020c74898b0527829d996260c8750eaa3038247e307a20600a3f41eb0f3a439f213c17ff52a6c1f6e0fbb25618db5095b6b1b503c932bed19e68cf6465f833181a8e06b606ad042500c24cac90e7d040044d3a269962681f4204bb82ebc12fc07b0440ba1849648a0f4f42630213c1aae8d5a429103ce9197e0cc604ef814b00ce20cde0e3782a2d245204844234014011894bdd20c74c99705cba26991a8e8d4a465f833181a2c0d570673018490c229229039f32b25311a89ca8eff0f3a63a9213c00bfc341a0f2535bc0fb50b862555018454cc20d5746ad31cc48e740cbf066303ce90f248d47067b0277c134e89a6589b925500f60873e592283d3d0a58052268190bc706058269919e68cf6465f833180ce20d4706ad048a463e0861245fd11d4839f42d1c94f0afb62549a1fb02452b16f64e78671848fa18e96da84a810914a2d6c0b5c0b5f063d031f80e82c7a058da83ca909e246a107e32153a3d1c19c519cca0fe465f8331819e60d4a04d3328dc5cbc1fba537c10018d22117f479721068105e04f12350a6e1a50e8269d134c87ec0200218e9944a36d42519328dc172e8d47435223529197e066106630336c19dc0d16068d81a441aae0cf2068f835581ade0612652402b3d08524a3b440ba2af91064060602422321d0a051dfe0800863a420d0205d1554c05d04278f2900bfc06084242226190ca8d67608008429055f2303c4cbc1001175e0bb304bf8817dabcc100162e6061152fd8355d8e620cbf033c0351c132e8b97421482ecc567c1001178e0bcb0264899844bf60acf420d08178679a19e919ec8cf7433e232fc0cc20cc603320332c0ce20ceb068381a281a3c0d47035501ad819d4068e03460356819be06940309218450fd847a4084a127f993c727be0800891f431d3265d0c108bae032a0329c159e8a76455f221380850048444ab15878200218e9170c0bc603020c7c166ea8acf4326020cc14ec90c514af0400431d32735934a89ea05c301320178c04f218f82cdd543f48acf43260325c1066041809450cbe5330a8371197e0bc7303b0400448fa18e9629e47b518b9b267119e6867a467b233dd0cf88cbf0330833180cc80ccb068f0351c0d540cea034701a301ab40cdf034a095502128061264d2a2e18178c31f059baa2b3d0c980c97041981060218a7eda0c74c997430422eb80ca8065218af22b3d11ec2afa134e89a642640263c590e3d4e19e68cf6465f833181a8e0d5a0fa40b978563925f64c6d26307c7c1fc50b21260e0a4411186c054985648b313717bb83d29134ec954134d103c57fa035f80de207048ecb0d7e6bad0c6604ef4973a3ea063a848fa18e90a620a530295024c96ae6321e0fdc0fdf03ac0c0de4ab4184920960bf705fd2d4f873fb2360737410010c74a9af0643b257c102e899744bf818a80c4018d20800863a4201010980852098642c122ec8194c18d20b20494a0e812f8608010cbf066301a041a8e0cf691b904bc051d013456bc487329274c8dd5e3901fb00fc48f7b92730cf3467b232fc198c0cfa03408351c0d6c0d5a2391a118a46d0edb97ff213c042268f3e42ff11ccc8e624908060f32464181c491b63a7832fc5eee472a467f0269980ba89c78d1d0c9a15df472a4330219890cc20cc6034101ac419f60d6f921f0cbe06a3c72a8679a33dd197e0664067d01a041a8e06b0035b035a88e460c1e483ea3038181612b503170634831d2262c149e314f0914923b519e6867a467b232fc0cc20cc6065f033e80d020d47035b01ae80d182f772391829d9183c8c0e0643ae0a40a408306443a89a657bba2418197c86604663a32fc0cc20664068b034380d080a7657bca27ac279412057b8cdbf589b415119b251c250a82bffa150c1011438821c491c4e86bc06bf01b09a6c51f5d1964053e02a002a180a881011432f01c410e2287124713a1af01af60d7e036101b181b3406d403780382c1b5e06e6035f01c101b4e4845458b922c51cf6c6c08f7b48ad43a4839ad9054c0ce13bc0490644c23bd81e140789078b81ce11e36c6c003bf2f2300eecc80a0230a11810a2048084fd7a1239128c9102606a84302445122349122074643a0c87aa3600d5d80fc08fb7910f0e8a63600d5d87df43a1d8d8035761f77487a63600d5d8652207ba076ba1440791cbe9d23ca11d6c8ed6485b0f610401473b9218c1cdcafc9039f22c6c0a203e9d234281ce990d00827441d020dc11cc101042521f748200a12410854085623d7891b82888f4d47d3a47940739b1d6c8ed60e766429a48a50ce2a0fe465f833cc1acc47c1134d05c263cf824396ab48c6a4635a23c819e68629065f814290d6c04cc17964675831d320ad184e06140320019040ec00f1707d701ff918ce8d66465f819c41d14c6c0235c83ef96aec47ec059508c900ee48f4749148276e3cfc1d62413c39ad8d8035761d5707ec03f7027788fcc481f473db1b0063011ef6900e8738478db1b000efc8b2a1e4601dd92142109e10aa920280a2034dd23ca0de586c64383c0765a1e0546943bbe10ec051023758ecba3fba10c09000b57617e481d198fce39ba8ff8c69f03a3214419e841f810e7cb291076ba95f23d751fad090235ab1a0511fc18d8047ec8fc30746439d239fd143cdf421654dfd68fd230331cdd47e7181987468288c7ae877b01ee01ceec6c01e4687ba83bf03b5d0fc0a8cd1ad58d0280f608f4f43ed2285dbe851de43a042c98fecc1af06c5419c519ceb131065f8332c1aae0d724a0d0cbe4331233294cd68cbf06630332c1aae0d6f06a5b606873b2c09439d431ad18d48bb205e50b978200a17090c18054a054b017380ba23c8f0f9506b646b7a32fc198c0cf30331479782389f9e9f4e8869c8f2835986f2d077e45930eff866529985675b109212be12726c38184617ee103e558d861298eb8b9786b3235a91ad68cbf03320332c197c0cf76c6f0d4a626d0cb61ba03632866da19c144b20cbf0665835ac18d6a2524475091f4487a243908d408f30499219c5197e0d660c55031a9172e85e2244d064c14ed040142e121528152c0ad70f9546c00783477584bd097d1aa741d601fbe07ce8ee308763fb3475e42a083ed98e6abffa1a8e0cf6626d4684626f09a644d3a263c0990b21e1114128a080285c25e502bde8157e056017e78adaa369827788e771ce61a8e8d4a465f8331819b60cf306733796a091c56a85952faf879d23ecd09e11a8e197c86624665281d1197e0cc60665814c414a604e4067f033981ade0d4b41770d5746ad232fc198c0d47067b20479aa48fb698dab28287db22ca80fd847345a6d357687bdc729834d31cbc69b4355d1ab48cbf0663032f81a8e0cf617bba047a392232d81ff43cad23848ee7a38d87f1831d217f817f40bf7026a0321d172e898e42d347174fa431a608e121dc27d3a46f0057d0c68578d80d7e036501b388e0e470903b62f2745ffc8a7f6ca93365637ac6e087ff91a605eee09a744d331bf80b1c061245d7b361834d234d9197e0cc6033883379bcb440f11afc06be5fe53c9d081e235f80d9406ce6fc90adf2376880957ff51b801db6a11f7a6b063a42ff03079181c107d4643abf0112f60a3f02b909bb8200ad3686342b05406bf01b381bbc06f10247224795fac2efb420f3593850f814400a18050e236483b9d0fc08f5e47b7221da35d416488d8aafaf1a6d8ed7a360ad5c40f60c6ba1e9f35831daf0ac707efc69f82ca103c88b1240f1112cb44e69b240ba2022865e038821c491c4e87fe435e035f80d840511050f036680d7c0da703b923d6d8c0cd6ae14b40a5b02482170562d444760b281132448f0594044d229b83f7468b820021450144c07ac47b5319d84d3c355d1ab48cbf0663032f9e584d36e32e517262c0d1a3822fe853240cf097a1c4ca14d04d3d19b144542638098c0b975f43064dc6a3c845e33dc33cd19ee8cbf0332035a818d68c6a462b8315911d515e919eea2314332030d909a4d5284d3418e919e68cf6465f833181a8e0d5a110c88a685cbc25a80b24464b232701ca879a41f8a08028490422d08b90117eb16a041b81271104e842c838b049045ab0bb944b649faf481e2bdb51afc04ac035f0bef824e412411b1e06d244c30e5707e322c6da6e4100509208adf22bfa28588c7288cb023301268126c0ebf076301440143e07644747a2d583f5c246e0f7c05c26310a2e98174e073023141189d0cbc050e050f814301eb4877147b5a2d584f3a40ba8c4c05101ff7065e23118287c3b8c2d584260ca468c32c61a432f11870143e3b9a16ac437a4a9705101ffd4603432f019701976461342880fb28200a124118ecc6040647a1c491afc06be2304211040884f2ce8afca57c5948a144078dc14403fc4124118ecc5f042d8039681e1607d105bfa37f90d780d7722fb0287c76f4ca440a1c0510028601fe116ac7dfe8b3e850e0288014300802849062e8a10400822044102210221c0e428720473522d588ae68c76427881488117e86c646c721b210d780d7b036001c401bd606ec22b61f87a2d0917208b968eef478da7f2877948fec5e5c8a7f86f3086e04390170918ec860c22d922e780ba40eef478da3bc916ac103c46bf01c180e1c0be70639a31c9188c0c5f119b8c8f8200a209d1aee86be489921af01afc048a048b81b501bfc07122022229e8117408bb0fc29fa187d922d5a2c2c287c76dc100510ac459a59749fa18200a215810ae142a207891321bea0d8140b828d7e06ff237fd0e028dde038701af01af606c00384036a81c1e06c88ab5040142e122a58152f072a813a11328183072a8af90544227c1011872b03aca2b5c8af47f1312aa1d2c889a8aeb0a2b1237045a08b288bf881e235f80e1c3c8306f58383c85682bde0c042bde13bd15a67d0017061fb5156e0b84860c0278013c48ac0057a457ba1778603410050c180896022e0f00c413c3dee2ac50b6c85690b8688c68cb2029f01500150c0544032f019701976453b42181150d0ea0fbee092087104713a7ca50d7806c203630369dd45d13e089e41015229e8fa701ff6e6b20ebc076120230c766247114710e920750075381d780ec20ec74647a1c410e248e27435e035f80d8406c6036a01af81b4e3891594883a3930883cec074ba3abd08b43cb362638e94a26d513c889c207be8a270dfe4380a1af00d800d770364449283f80170918ecc4f80808a2e9c17de05f805f902fcc17340ffb6248ae2450d8c8d8e46c7a1af01af60d7e036801bb81bd606ce1a0502bcd42a02ada0e208e27435e01b080d8c0da781ab040142e1231d90a940a9707b983ea81f5e05ce0647a1c410d780dea0707018300af4bb2315e707be2256912bc89828b7a03f803f7808028490463b2323d0e2087114713a1af01af606c2036a036bc1b4e44c71e5f2116010ac3cb344af929f8200a1241112c041c1e59a129080cc1fc01fbc04014248231d96fa80c8f4858a1c4116ec06bc024e21b5008983cb34252211600838f2fa0802881a77270872225483c19948d0458635c170918ec8d77435f21af01afc0ddb06f5037f80da4071203f80323d17de0bf205cd02bcd892c8b52156d049042df22bdd16ec4a7e7d3410060ee2bd351ba18f46875983c281efe07d007f383fac202a8fef438821c450e248e27435e035ec1afc06c20363036bc0d7c0da702482c0cd88e0b29105bb01db90938bdcf422601169e59c10050920b033594881db97b9e845a045fa225808980827424e221584afc1fb08722843021c9110c90ea00ef707b981f101f1c4434043582198422e8ed3465f219810cc48cca465f81984198c0ccb067981a981aae066a0341035bc1a961ff01f4e81f21145641054278013c41e6c87904850a2b2c7da88bab17e02fb38186410e41ef50b1a19d5442f8200a1709870f10b6422eb3cd884d05c2463b31019174e0bef05f901d7a211433294cc28ccb06052032843582198422e8771465f219810cc48cca607e032fc0cc20cc6066583f4d19e606a606ab819a80d040d6f06a587fc079a02ffe4278013c41e8cbed71e5f040142e1218300eb043ce44b9812e80f180b9e02e9040f16bd60d7e038301c3810d6211745f383b2d197c8660433123329197e066106630332c0d4c06a806b78352c3fe03e9d078da17056fa80a2b0380a31cd18e486c00619018a40d9040d561c1013c40eec8eea4850a2b2815962fc005cba41f4131c179a878eaffe42a08845d86f4437b465b3e9d8899040f11afc070e057d017056fa8360517ff237f91bfe8701453d029fc0a8204f0027881af01af606c021bc81c201b540e0f0364021ac10d40866108bb0cb142128cbe43302198919949a20465f81984198c0ccb0565833cc0d4c0d57033501a081ade0d4b0ff80fa741dcec2c11f6a8eda9f443f62a0e181d6086e487be871904f04d9923fb0200a170942604383454b02a5c1f540faf83950f06870304f0763140c1453f8150486f4437b07ef437992a58ffe93ce870e8248244c86fa8116259488113060a812720f7c41d220d890c5d0a741ff0435b235bd1ae48cbf06630332c19b60cf303310339c86c0b55a0ee3432921ae30d2c6ab43b9e86b28ee65c440fd68899017051bfc8dff435e035ec1b6e06de1aad10cb109c404d6212327fb9084c411d1bfc8dff438021c050d780d7b06bf01b001aee06d006f7038180e10071006d5037ac1bee0e0f038701b206ab40ee6219621388865a8a7a053f8150409e30b6e83d0bffa1d9ca08f2091a2478200a170912e4097603c603b2d1e36903c5c4402439121eb3de06bf01e0508d00eef46e5028a9dadd0a0d14f40a7f02a0813c009e20f060200a124185b0077107730823d1dce9132081e2df500b82b60506bf037f91bfe870146ef01c380d780d7b036001c201b540e0f036410ad085b642e1215ea22580898045c0413a12712aa4bbd3047f02dd811e40b1643b42ef3813160a4f0639282340c52282e117635be4200a170910762d9a156d3bde6160a225a145cf5681fbc42a91e662411d1bfc8dff438021c050d780d7b06bf01b001aee06d006f701c201b540e0f038701b20858242b20f49254b215a0ef79112c04014248222f911660458024e2209d094884216b85109808b610eb90321017478fea0530234048a4121c88f20a881552845d8f331208e8dfe46ffa1c010e0286bc06bd835f80d800d770368037b80e100daa070781c380d90428b03d22819080ba3c7f5029811a0245204a40487223c8aa9410054a963bde441d810706b7c995a484c116c87ef0100584e8878c040d020782078b7d402e0a35f80e0286c4036001b20087903560b848c7657ff309a10c2c0c2e05cd817401dcc8ffe5d890e5ec7eb444c82078afc11bea017056c0a0d7e06ff237fd0e02c123037e01af01af606c006db81c200e200daa036f037ac1c1e06c8026b108441dce8ece60f403b69847a42464679a32fc197d08c2134c89a748458263812ee2c871f4303b3d71261d9a0802841402a80209d08b008bf603822268636e8766466307fb81ab500020800840142482183022fec05d040ba3318108c108b426303568104e8cf3444b020ec08380cbf1adf222fd0bf404520459830794518849c483ea192009488bab02920c069ead0ec0908008b2e20f401e9140c8117f602e8331878feb9a5067d834180d180d6f0487223c883f008175c84a212c12743cd745271552848fa32f90cc08cbf03308335819e60cda04d32269d2116098b04c7011f1590e049111bf04014248217090c183ab2444b02ac8083835be445fa15e932b4b3da05dd822cc161c0b0f18cb88855180c849c453baae88200a1709152c0a9707d503ebc1dacbe881e48012416fa83605024e222cc16ec1622080285c24633032d87d3a410703df106c483608a96054b83a9c1f540faf040f83b593fa484f078c93e881db70f0620b5229e809e004f103ac102f5165c05c146ff237fd0e0286bc06bd81b001aee0dee0388037ac1bee0e0f036410464831084004200a17097ab43d351e8da205d1e8c046804230209d112c0ab20cad215f1177645b208008401431d21dc41d9ca1095fcc07fb865043f890635b045818640ecf60b60209d108c0458040baef4c12f410a904d3a30790cf4864903308357c310411d81564168682c8bffa1bfc8701435e01b000d90f7f682ba0758076daf4d470f2079e609185c182e0a37f91bfe8701435e035ec0d800d770368037b80e100daa06fb81c240d900758208c904bd8246414743b8af4d47a341005827a0ece5fcc101c17f123aba4635a10701076656e0802849042e12f33d108c08274f9c90431112c08bf5adf222cc17762559093904014248304880ee2412307672fe6080e0baba4459822dc0838562e08b4f906080284905e67af46d108c04680413a2258094843821dcca56742343d1b98c881870186c22cc1157a88c4183c8cbf04d3a35491824f33d7a368846023407ce4cad412040f7d03f667d0c1014375240d1948ccfa10dd48dd75a0986ec87ef40e682e0a37f91bfe87004380a1af01af60d7e0360035dc0da00deb036701b2065220af3457bad0291564044c02a08f7e42305031d16a405c146ff237fd0e0086bc06bd835f81aee06d006f5837dc1c1e06ce206883c1a06a460182484ca44681485414551040142e121528152e054c02e702bcd0af48b3b444d116ca060102840f9c07f0089903c186522bffa09e004f103ac0ce61163440b85fde8fe603cf4fe2418d48c6b43f3210010c74861a079f21e5145981fee0643a18a80a540ca605cbaac6980ba8cbf0201015400d2210930ad1409f03953b27856f83c1a03ac1005092085c2463b301107122a2a8181981b191b1c86c8435e035ec0d800d7706c301b400dd00e0606d5037ac1c5406ec05bfafa9c0b740b7605d52323d09388a4b022607e150912048c023808a641516882750c305309ff10ff90803c401f202b0edb8200a12410c1808bf444b01130797c849c442b010b016ec1552458b2296814be0c1743b42178413167cf608008d4746a5a32fc19960cf30665117c85ab03ec81ffc40441c48a8aa0606640340363236390f4886bc06bd8fff10da00daa06f5838a9f53c12416522891706bba1af90d780d7e036301b501bfc06d20389100d5116608b74bc13afa092104005c48a8aa0606625004363236390d780d7b0368038181b540deb07150faad1a8e8d4b465f8332c19e60cca40510bab80390e3645ab0734876da2d5816a40fd747d903ff8153e3ffc03d22c6dd198c0d5a06b7900004a00911a1948a21c81aee86be435e035f80d8c0ddb06f5037f821c68ab672ff097b1f672269d42f8353a080285c2422d0ff347122a2d4528021b191afc09ae035e01af80e080db706df82ea91356060a02752dd0d13340a770297084b8413c3b1d16ac3a3a0800891f46330fa740e543f8d45d58fe9116a43fd44463023281d5e8a9f5f8d3f981fde83e681fac079e422d0ff2d65228872796b05c25c48a8aa0606622d44363236391afc06bc06bd81c100da00daa1fd78baa820022a7c186e0c6b46b3235a9197e066406a3833dc1a4e3b5504d32817c2b44124116fe8b76024e211303f0a8471114c83d490f62a226457b0ed6077303a387f300ece422d0fa007c043891516a235f80d7cfa2a636e8cc606ad035bc256a0c6b46b3235a9197e066406a3a04883ac03b6d0f9c07f07f05040046b3235a97ed20cbf03320ede440bcfde165228d77435f21af01afc0dfe038a01b480e24fdbe7122a2a8181981b191b1c86bc06bd81b401c540b7f4248231d90b740b761e518c8f86b3235a9197e066406a3833dc79682e5e0860072a1f87a319816ac05a8122da1dc41dac0ee6076f03b2c1d1c0e8f076981db81da43e895f850fce1411ea109508ba2198197c866043312332921428cbf03308331819960b1a0565833cc0d4c0d57033501a081ade0d4b7dab2500457d08aa0606638914363236391b1e86bc06bd835f8422e886a043301b401b6e0dbf0703036a80ddc0deb071501c38197c86604331233297c440cbf03308331819960ece467981a981aae066a0341035bc1a963ed634410f7b1f84a32d81d8e0fef136d9ff083ac0fc151fce3e9c1ff73f0247850fa7078dcfbfd1fd63e9c1ffd3efc43e80fa707d94fbe51efe3e9c0f913ef6475b0fa703b24fa781fde07f80773a2d481faebeee1e690fcb908ba2198197c8660433123329197e066106630332c19e606a606ab819a80d040d6f06a58f3407d9284f0027881e910f30907b45658fb38172e907d04c70307929cc84d8443b063a42fe0bf01183c8c3b23ab063a528028aa06066389144d701b191b1c86bc06bd835dc0da00e0606d5037ac1c543e2d1f55a17f0153e097b060f2176909a28c07061d82628190ebcc4060707a482e122e5d0bc20baa4248231d916fe85ba05bb0323d0938844c1e5bbcc283f63e9c9f4abe979f4c2fa5508bc118143881186422e8cca4a41a033865f23329197e0ccb06ab835981a960c6a4635a88640bac4d6e7b9016b279a41db209020f7b7d07040044bd025ec82141e080fdc072a7c0b0490422d0f9047ce886bc06bb81b407b9c0b7f5f2302dd8253ee286080284904363037a80e2808bf444b0113011343cbe442b8f97d0e228e264713a35ec0d8006c20370036e81b4ee9ca092085c2463b22dfd0b740b760647a12710da286d246d3235ec1afc06c0037001c101b7409ab02752274d0b0c060a053b82ea92360e7de0da00db706df838180e20f8f20e02ba514360022580d9022fe09208b7f45bb01271089808bf46c72363d1af60d7e06d501bb81bd60e2a03873e218200a1241116604581c4781271104ebcb7025221084254c2dfe08b4040142482170918ec8b7f42dd02dd8191e849c4525811300948bcc205d5218287c1e057c42108ab682e1231d90c9c060204d58f31113ac8bd205eb814f0637c3f7c79ba3df71f6d0dfa46fda1af01afc0d8f023021185112c044c0200a8d342484f60516b40eb3075b03c281efe07d007f383fac1fde8cb604358f3b41f8cbdcf42780f74408b438a1444b01130113405ac4200a12411bf48dfb435e035f81aee06d006db836fc45a88827424e226ac10aee9c276ca3dce7b4f1f401e7f045a1ee4022fd112c3a521d288b7f8200a12410b848c764363236390d9086bc06bd81b000da00e060388036a81bd60e2a038082dfd16ec05ba024e2323d1496044c0fc2af30811d40b3a05d52209d22d4060a04cd3cc48200a12410b848c765c48a8aa0606606c646c722dfd0d780d7b05bb016e80da00db706df838181b540deb07150323d09388a4b022607e154be4bcc20475016700c040baa4413a60911356060a022c0266827543f787af2bd7b1ebba3be81ee4f59e0e9207507acf0f1b03e43d67865b0f5c123d0a1330a418f5311636833a79da07e25c3c83f681d6407f003e703c180f7cf55e10d63ced03f121d601f363d5b03f8ae1e41fb40eb203f801f39eabc32d83f8c10010804041478d30cb61e9a8f530404a04015c2e0f518799e879e442307c85c50c32f929060cbf096e235987a2631ae7a24bd1b42340f4a57a263d340635a81fc1acc8d6a46b5a32fc0cc80ccb0338833dc0ce0de5a09c47c7611e404821c26878201e7cbd13022d031ad74488d6a44c517f68200a4b71290614665e67a60ec108c39094635a209d12740c32044b020eca7ccf1e031043c7f0635231ad7a260b9742f1183785c313728200a12410b848c7651540c0cc71228b7f43632363916ec05ba035e035ec191e8d860368038181b540deb0715019200938893a05258113045da84a45e6102e1808d008ea05d527f45104e94e244792186856fbb2682002247d081408c6046383b1d5fca2fe4466da19c144b20cbf06658351c1ad646aa18cc05a803ac01fb01f363cd17981063a453b228f80a4004d442650b1b69ad086b1f6d0b1a6c070400440ba1051dbd413c009e207e65c4403cf90f28917f5181b92286db836fd6a5446c017fe15f279763cbd1f6d1f370803388e1d9307e1856f83ed90fccb88872f7049044a39f859d28bb01826489a682a204045681222fe0ce20cde067b3796829d07fc10d6c8d6f465f8331819b60cf30331355a82c6318383240127112748bb616a6bef25ef4d69279088bda0b828dfe46ffa1c010d780d7b06bf035dc1be40e0606fb81bc46aecd6ba0898441217cc2b5a3e3a3cea6aecc0ce080285c24388acd511af60973025d01b81998437ad2114170611ae18821e3c3c7d90320814cc1ac31ad186e061a05cba8b30c1bc351d1a948cbf06630336c19cc60d6169e103c4899035f86aec06f16d990fff067b27ced0d3c2b1c78c69ff0435b2eda86b7c1169d9141001123e863a5dd32151014f40a7f02a0813c009e23c541d9303c991e76bb7577870490463b22b7c76ea3bc946330efc477ec85a802e0a37f91bfe87004380a1af01af60d7e0360035dc1bdc07080372037dc0d88070e03640952c78423c2a1e0da28d81e6c87905032025e841fc12290487a11a011ac07a6462509fe8200a17090a940a9702a603ea80b9c0b3b43111fdd8200a1241088204420207010f045f410050b848c765e07a2e9c0bf00bf2064703afc104e84581de985898200a124118ec860c1e00216c00b620eb707858322c104e845802c5216210ac4305e080284905df721048119608cf074b2ed3512f420fe24530400448fa18e91e4ebbc30f3d39a11cc40e255048c16a0208e8dfe438021c050d780d7e0360035dc0da00dee038401c380d90254b0783010050920b1b94413a1160779c3bd3058b22dd80b74316a09390401442f010b02aa4844c117d05c2463b21830179c3b194f393ba702002247d0c74879843d2225e840c81fee04d3a83f819e6867a433e248a4197e06610665871e5121c8681068f033fc0d2808d20417020cc203a056844992321d157c894f04c7101f8f8e8f3e9dbd214f80cbc065c065d8ec9d0f7c04014248231d90f9c3b93422081108126e07300733822fd6812323e1fbc0fda075903c180fe004014248231d9191eb85c038821c451c4eb0334413a1af01af606c2022c021580d8c0daf06d3822fd08987e7a1fbcedda1a8e0cf70693bb55872b3b6e858d0e9bd62deb3aa056922bec0afccf2e769c92294338a3399197e0cc6067981a441a94ed561aee86be435e035f80d8c06d406f5037f80da4071270770c4a13ff05a817ff2411d7564baba74a304004fa10269d134c8b97420d02f2c2b443ac9d9ec17090b50103c46bf01bf00e080b3e46250311c1d368baa5af0823580bc20b9742611c798200a124118ecbb2942d8016c41e1607d105bfa37f90e0286bc0360035dc1bdc06c80413a116008c0842c0b1107be1d9281f891636d4fa15be07ce7635089a180d05c1481e2d81473ec8d7e02c421b3016ec23fe1e0cec4e1956305e08b409d3445fa29dc089887720fe0ec2a0c1805a802e0a1c011afc0706038702f9c6374eb3909c4045a1d7c2ea1c760639af74d50c661cbd87e68248235dd0d7c86bc06bf01b180da408bf422623a78200ae24545503033116a21b191b1c85c146bf01af01af606be0365037781bf607040368036dc1b540e2a0413aeb3c0b58849042e1231d916fe8b7602dd01271191e844c0fc2a292c11de8c460fd1845a817548ab604d5b9b085973a889d6088aa00b82bac74597016a07576e9aa757ebac31cd7878f47ebc319873421f9a75783abe1cd7879e85970eac9d354eae43c7a1fc6756c100618cc39a11d5907e6822c022cc104e9f39732504014248217090c1805a808990bf040b8291301b028209d1bfc8701422c02158085806bc036001c200d9008bf4226012712aa48b76029e0297c162cb1a045e70c1782482170530348dfe4380a1af00d8006d003640118108c288ae253f05a874d50401424822cb874d485a808990d7ac0b82882746ff21c0510ae042a035e01b000da00db70364022fd1134044c04d5812710a5c274e08008b1a17f10cea8441e2b4e0920b9e85d2283f5d0f48845a1d2882dfd16ec3a52045fa1b191b1c86bc06bd81b400e200daa024e27e1508d008eb0e3ca12f87af41131d26410051bfcb9f6435e021588444100509208b7602dd0e84d093888572aab04015c268e170104e8857042b010a8744a079e5c50a1110113439eb0793a31ad18d4897a0819233cd0cf48cf6465f81984198c0cfa06a3833fc1abe0d5a04d508864448418821e7c84905cfb02dfd16ec05ba1d09822fd0d8c8d8e435e035ec0da0071006d5012713f0a88eb1ea7049042e1231d91134044c024e21b410da286d246d32369d0d780d7b06bf01b000d840dea037001c101b740e2704d58323d09d48586030502ea90ab00bff15e7049046ff21c050d7806c0036801b20117e844c024e214b8aa94100131048832448330330200a8aa0712285c14363236391b1e86bc06bd835f81aee06d006db838181b540e2a06fd8209d08b039c242d62124118ec8b7f45bb016e809388c8f449d011300c9025f25176a17e8170c137202a8996f82482170918ec8fd743d222dfd16ec05ba024e2323d08981f8552f9216700c040bff04d582ea91334e68240488b1b1c3cb97b863b219780cb80cbb078d83ff844d6323e14d604b20914ac62d029ce621c7b41130117e86c646c721b210d780d7b0360036fc1bd60701027527f690b0c2dfe09208d77435f21af01afc06c606f5037f80da4397f093904b20914a19c519cc8cbf066301a780d420d3a72cd044c0fed222fd161c2dfe0800b9614259048a50ce28ce6465f8331819e60691034f01a840cc40d3a06a50e598102e89a64264810a472802e5e0c748fff046b81540165681020800b95442010235c121e8cdb466fa32fc0cc80cbe06a38beb119eec4de0800b9221c9fa336d0cdc8cdf465f819840cc80cbe06a3833bc19ee0d27040ba269d134cadf7021482619153e15a20800891f4487a243908d8046a10430e4245f5888174848232fc198e84a8066b033b819e60688068b01a780cc80a7644d3a34ec0a4289864595830ec153e6a5a0800891f5c810243d121c846a10430e4245f5888174848232fc199484a80679834581aae0ccb053b2269d1a9609b3051f825ec63e0307a0800891f4427823cc134c893250098cf382002336d19be8cbf0332032f81a8e0cf7040ba269d134c897b5f070400448fa18e9080408d702a808091121e98f5066da19b919bc8cdf465f81984198c06640669819c419f40681068f01a701a8e06b606670334819fe0689069f01a881abe068c06ad0349c0ad0b8bd026a0e2f8172eb8c404992112014a60836453b22ec809840521464d0b37848fa1244115622b845b3830ec59bc2f18f95c247d0c748fff055f22cac71608bc6059b22ccd11568c1e4324812445b74247d0c748abe459582e18178c0bcb059b22ccd183c8649112a230fd094004c0204d045a045fa363d0d908d7e0360037ec0e025822080089ba441789b78a7e09cf846b825e8e3cc22680a44137a08c28460422c229083f122c6c67e4b4d6429d029c97db41001123e853a0ff821ad91ade8d72465f8331819960cdb03310339c121eb85e121d0400448fae1a018d68d6646b5a6209197e0ccb046b811a8197c067103380205d1264922940070400448fa1868186e22cc096e2520c306e92260a332235c08d44f621aee86be489921af01afc06c6036a037a81bf40dfe036901c482022383b0b590b1a4aed063a5c190d78418d6a20d061b0321d455e8d6f46b9232fc198c0ccb066d8198819cecf82683e1afa55e831ae16fe849045bb01271089808bf4fc2a2c380b387f6a1acc8d6b50e5232fc199604b1065f019c1180c366848f4247d186c051e05fd0326d0b68a23e0a82df921ffe2d8657b823c180f9c0eb2072b03f6d1fbc0fda03f801ef809682ff417e481d016fbc37f407a9a30e80802b80203d922898123c848e5bfaa11f80a880a7f0413a10788b14dffd0a820a865ffd091e42340dfd509e02113479f228e80978098b10bf84fc9baf2f2b828a02479091c88e602388bbc50d7806c603648376c0de037e246bf01af842e0aefb42a2029fdb25c1b480e2435ab4808a1309a6c86ce865f23329197e0ccb06798352c134e89a644bf254f86d3a44c10d840e2720230fff03950df096f94ad8642c80fdb9b192dd006f8a8590058f373787ff81f91163e3a1a1ffe0fdb5bbd210c06f0207581bc20d8c9434e359806b321ad11ad48d6b50aa8dd00197e0cc603320332c197c0d4706ad0349c0ce006114309295e86f1eb79a443b01d581c9e07ca03bf03dd80fb807de07df844c9948c3ed96f2c0e370747b7958914b55a876b03b2c1da60771077303b797d7c39580e6c0e8b073d81ce00e78074203a201cf922642fc96e8b2d8657b8221d83a0412c012d404b417b88d8c91ad6a1556e9f0e5607590dd6542aa10a11b198d8c90eb02d8657b823c180f9c0fde07ed01fc00f7c04b403a02dd910a88371a1b6b07e293fe235f80d7c06ce1baf0dbe1b9642a1820229faf424728ec038841f381e0c30261ba2212c012d404b417b88d8c91ad6b7400665819c0464cdd1609208c76436901c0020be85b016f736431cdd07be6e85045a42a707f01b988740831d235990d688cbf06630351c0d6c0d5a19bd061196c30d8c90d688cc606ad0dcb430943f681fbc30330808a6cc9a0587e290aa842840fc487581b8d0bd31144c051403d923d4d5fe68c5711770bbd10b640bfa028f0bd283094844d0bfc20311b1b218491aae86ac46ad232fc0cc20cc606a701ae8199e0cf61b820134512f60b97580521868147e8ae6080084c604c70205d172e8416061bafc082002262c09a2a7f8441590449b7523f686d882f2b4513014501ea68c3a03d92262c0f2884bc1b0aa447d10ecdba1448e1e826d882f2b451301450448e0f33479921e39187404bc1b0aa28e81aae86ac5adda32fc0cc20bfb60870a7f02a0b6ba865f23329197e0ccb06798355c1a9620d0134f05c146ff237fd0d780d7b06f9038181beed6ba113404f108b2ad9e868b21a31197e0cc6065f0337819ecd56a1f36063a47ef0da4d184e0614039881d800fec1132081e2d7455f820d7e17bd01b280d9c06f106f981bf00ffcb5ae065b014400c6887ea46b3235a91ad68cbf03320332c197c0671067b819c06ce207725b258e8a839501d600c74b66f45f502fac0fe80c1f4899040f16ba2afc106aba35691afc2f7a065f833180d9406ce0378837cc0df80ffa465f019c419bc0cf61ad7014401fa4b67103b82d92c743c48a40b48d56a1fb41132081e2d7455f820d7e17bd01b280d9c06f106f981bf06b5c30264850885546ca68cb602880d9556c662f77073fa13c41e4ea0316c6d07405b258edb9b2281d1909e2079850188d8d940760ee7448f2458908980896023c244bd778c287c6c183b9e0a22362f0914839fd6c6685a406b3235ad69ba0cbf0665832f80ce0d56a3fdc1ff018dab1a582d2031ad0c340c375341063a4338a19c919cc8ce7465f81984198c0ccb06a90355c1acc0d5606a5035c80c2286125b0309551b0d4351c0d6c955266de0bfe45cba19240bc418d20c748611430922fec0bf82d49569e819502798bfce0a2007f808988285850f4bbd60c24b6040c75112f1bdd35ea3bd725544cc305c2438201c384ff6af7a031808168639c124118ec85b0072d03adc1e1607d107f503fb81f8e8ede4593028ac16f68dfe5af3070088978dbf8308a18490c0880f61456d5c60d780d7e06bb8bf25aeb4271853b4351d1a948d4b465f8331819960cdb0673033299f043b9d0b541f820de2bf0e155605c1456d27f5c38042c985f82103c4899035f80de2d69218ec8c73463921888fdbc156059dc2aac59dc31d919740cb7191f057c5adf237a93c9040460b8290bb0af90b471f6d063a46aba3569197e0cc6035b01ad177bc2899466c100515560ad642b0043f0e42cd6a9ad2432fc0d5418220a28c47e0b848aab109b82ea90b2c0bb71677040142e122b690ad8855605570bf5c5d5427bc53b444c97e4c100510f6840c10f5067150f6232fd0f1cbf25164c44ca0b2405c1481e237f90e028d7e035e01b000d9806ce036801b20091ca8cd045f2116024048411ab5418e91a648d33465f819841aae0d6e6aeb051105ef2f418435817c0321283fe5f5a10060c22a7930c2505b419371ffa18ed11325fa70dfe438021af01afc06d00367340a9a6cafc382002d574134e8424040ba10581054355f44c70d54da0e426a8136c8252133e35431023209497bb8d5504d34289c14560721589b8e379aa409a784c70303c207a2e5e0e888b2a497f04e844e5a41f512f61352097cbede1654cd7a0800890e4487a213c1064205e0bfc097b10828c1f92b4049c9806040087cd810011ffe34dc44b5812d812dc096f025c038e80e90074a077981de80ef80f0703c201e190f100f1605c58d48113b43524429c086e98144134919ec8cc60fe1a1158737a25a86a1a8a161a8b83c69196c09de1a6e84d28515828a8144e0eca477721de113bc04d24679a882433d4d42914e610ba3fe1063a44ef0134919e6867a467b219f1197e066106630332c0d6c0d0b06af835680d2806124308a2b4d0bfc0bfa054d81dd160020c8743c023bad0ca8317d02c90d3741e348c3e032f016a05ffcb41e08950ca4415168eca428e01488143e04fa1ddd0510434f07ec69ad3291435f235f98d0c36681b4ed02a13bc07581a68a3dec6724845e0800863a5a310d08c684434a419c90ce0c15a68ad2454d82a7869108817465f82aec0850084e066b019d01aae0b974309218450d488d4a45fd015d015ce066106630d1710cec0ce60653819506736891f4537814d012ac093242512287c0a1c237a0800891f431d228bc14640926063d831fc690a0ad3456922a7869108cbf06ab818490c22a57a45e301a911a968661066581a081aac0cca030425c4c40bc1001197c0d4767a5040047ff81a450d248d26434a232fc0cc20cc60665834a80d380d470677834bc1a7c06a206af835680cf8056e05cba18490c2285fe05e38269909a485100287030fc130c8a9e04190d0958de432cc0cb40538029d0d1401ef60400431d2321d672406b646b7a32fc198c069106a502b4d67a62b4a0800891f47ff82e1817ee054e0569a1a450d248d27434a232fc0cc206640665832f80cf0069c06a381ad819a40cd70697834f80d440cdf033e07fc1124c2df704d32c4d0134e9f4210230265d12f60bb2042781118121c0578446d82cac166c16da0a9c64d2672e8691519b0d269001101182c901169a04415b866e02e5e0b24116544230b5202df237f90e008701435e035f80d800d77036701b204922247a0b248d0217eebcb616a4cd9a3c901b1a09208d7746bd21af90d780d7b06bf01b181bde06d2037a022fd15bc0897117231398248231d90b6007a045bf2164808b4961215360ad34348a349d197e0664065f019c419becf6667c83cbe09208c76451981468545c36f8627e8524044b84e084872243d0800891f4469823589ec418882d0c24390800891f4487a11a840484f62153c0b97455d8817865b0cd38668c9e7a675a21176745091f431d2ceb8673c8cbf066d834581a360d570309218451814060605cba35291a968cc60665833981ade0cca09148321d23d0090f44872193044b6123e126533ab560722fd9335c47a19d141a451a4ca5fb465f833181a8e06b606ad2554820022b4d15a485513fc30d3206a38cda85cbcce21422e054e6721334e672104004569a2b490a9c0a9e66ef266b45fd338e99a30c6c05cbc18e90cc4a0ce5330a33180c089b8e15a68ace508ba8339178c99860c7486914693297ed197e0cc606a381ad81ab4061245fb82fe92bc42ae80ab8410a0c748b9745e30181039b02b3e17ee15da0c748b8602eb018210ca418d21814055c0b010c8f42dd26639819091e9772af299819901186bf01af9948c9e79178e0bca43bf2faf10820bf1081ac33cd19ec8cbf06630351c1ab43240172f0401438928c911afc0873043797f799a48184932148d5a45d9997c85d702ebc2a8c2b4e66868bc605e391098308a97ec1ab48ad2466302f2c8b3418e9178e060402f10269919e68cf7465f819900d6c0d6a0643a192431a411684e9c18490c22b24005fd8329d0abc1fb0664233244723039780e64cbee0f7c07f007ef32fa82002124118ec8fff02d8016c40e58075a07bf03f990fec3282030921845648005fa05fd817f8311a0b97506e03f1d1a8e86a4465f8198419e60691067902699651c0997421482b3d163c0a9a05bda42ec579c1ca81ffe32c203ac0cbd40ff4cbc665e28e66078b83eb994a4ca080c24861142fd02fec0bfc0c071974288a86bf0dce8200210050920b2c4422081108110c08870723839496480188d106e02e5d1c7c8d474352232fc0cc20cf30348833c8134cb28e04c501c85132e852c0214813b1159e8b1e06dfa2a680d780dea15ed07ce078332948200a12410c748462046581198119c075103b10ca080c248611592002fec311a20dc05cba1d311a8e8d4a465f8331819e60d160673035bc134c89a759470321d131404bc04d983a790ca80e9b4289014b014ec8a0f4258048a41b968e8f435e0366848dcc8e80eb00fdf651504014437021c8413c1001134c89a744c7a0269941018490c22b28018d802e5d4af48bc722110d5758f091778309218450bf40bfb02ff0c9e51ef6c9020800863a45cba351d0d488d4a46a5a32fc0cc20cc60665833cc1a3606910699835581a560cca04d32269d15b604bc04bd0205d413e08460213010a463808acf457f831fc0ca20a9a055522d18168e324503a0216481db6840159258209d10e4302f62430490435f266751afc0b760fae114a992103db90a243d7a144e0a2a1e95063a43092184517f60bc70302201282002247d096004b404b50c895118c08c703b003a3909088cdb466f2337d197e0cc603320351c1ab40cf717e90b9799113223862521f2857d321382002100812f409a7473b83a2819e68cf6568da32fc198c0bfb06a38356863e01846641a8d5758f0832fc1a8e0e8a172f0400431d218490c228bfb07ef8c7c11a8e86a446a52352d197e066106630332c19e60d160699835581a560cca04d32269d0adc081745e3826cc6380865414ed091f431d22e5d0c080bc704d3233cd19ec8cbf066301ad80d180c874517028bc53b410011aae8d5a465f83318197c0cf604d32269d0992809a08008d4743522352d197e06610665833cc1a5c0d5206ab834cc1aac0cca04d32269d0c24861145e38c700102e897a18de0bfe820021098085204c644530400420d020bc575c2c785f82c68219ec1f4222ff05fc04bd91218309218450bf841f608008d4746a5a32fc19960cf3034883328134c8ad2541fa05f883e82e5d0c22898e5e97059220791047481e237f91afc06bc038701c4018e48c7342e1231d9188e062205d523178647c355d1ab48cbf06630351c19ecb7de123e8d4746a5232fc198c0d160673048a4d8d418490c228bfa535f0e7b459507ca88dd203c98bc027780ef0b12b02960eeb8200212d812dc04b804ef312d84ef021ac0c22a66162d90a720914a803c308c356962a0c10618ec85c146ff237fd0d780d7b0388038a8191e8a4b03110b34c875c33cd19ec8cf7465f833180cc80d07034301a3019be2ff6453b2121109ec13ca3e82c4d20ce28ce6465f8331819e6066206a531378248231d90938847846d3a1b081c4e0c8f43110b3b824821b480dc2049c4297022c84eb487d90a5c12725eee09a652a7a1001134c9f425f6f067157fe232fc17ee86a20a183129443b104b4c41b001831d233cd19ec8cbf066301a181ab421d60a09311e428607b2981a091e87cd81001123e872a181b81d605e988a7f182d224e861aa904b4607014a8213c0d5743562356d12648cbf03308199019f40d0706a38335c1a160d1a187382e5d61dc0a7642530c0b5451884d444d7017f06152098b112f83d2945142fea427d218783baa882e08dd30df58750135013168756135c0a3a18548f53848fac36814ecb0df4316013285a9684aa45190e76427883c7961520a3a1e95091f44a70129851c48bca4519091f583e08251126489ae052b0c25c604630a9183f228e844b60a7644a7012f0608a84005856232fc19e60cfe06a90355c134ea21d4308a1849084804c802ff02e5d0d488d4a46a5a1984198c0ccb06ab033ec199425f34b150d4705cba18b16934100508e2091e46cd2366d0d780d7b03710362c1b5406e4027a013f93f5e84a442c902c78107c11420bf8061246aba1ab1197e0661067d033fc13542fe9183f211c4123c8d9a46cda1af01af606e206d501b9009e804fe44bb81291088813720e7484f01e65067157fe232fc17560d570309231d90bf405fc05fb8c165163c250502e0a40f13f5e8dfe46ffa35f808e40470023881af01af60dde038501c401bd60e2a0647a15f10ca08ab657e88c4f982b874087932277c79dc12410b24113a45bb022cc3ea4905a047d024790802859202e0266740e0288274360010780d9022fa1cec84f01e670cfa067fa34586aba3569197e0cc6065f0351c19ec211705cba13204d3415102022b0330e8128aa0921059244d70490529f811c824e43b6d0e54c0ae209698834571301d18130c0343a0439bd09e03bae40c43cfa3eca84713f5f0d16468d232fc0cc80d4706ada5568825a30381aae8d5a5330832fc198c0d4718008333c19ec0f9b602106ce5fab0b9743a02c0280b2489ca096c096e09a304005089a2638443a89a65146225e8422e0847086d040044b7025bd0eac164936642c78898419c519cc8cbf06630355c1a94955a14a4282a5f92859022650c3a0c6906ce5fad06bc1c350d5746ad232fc198c223a035a063497f309f382fe0130414748732176427da0a70bf3612148a6f090d0cdb466f2337d197e0cc603320351c1ab40d275677049c447d082782b0882797e48247908e4953a5f92bf4641ba269a420811315f870baa45578827829d07fc10d6c97df464d0401421c010e8413c30dc5f7a31ae1afc070403872f828898870484bd817f02ed48ec0368445bcfa1cbde82b641320133e0b97430f04fc84c78817831d21908190c072e075d87d21401e48a6080291320437af958200232f80cf006b6040ba7fc011ae090f4e3ca19b919bc8cdf503201984198c0664069f0354c1abe0d5a067b8269911aebe5210e6209e08008402025f07d080834097a04cba2f1c183c86115363830fc17fc8ae6166f04be04bf0205d09922e5e0b84af7a13fda31cd0ad88ada45eb02efc5d5481702e14293c13169e460800843104338817902f01d015ede3eda0fcc85a41db70b2a22550bdf0e8d049052a4840f11afc06be036501b380e18091e4247295385e9c84014248231d95228a90750b1023ec12b4047842e0210781bfe8d7b06e78bd3d0c880c9e164e0632929705268545a852d0f6c977c3a04459c6ad418e91aae86ac465f819840d6c06ba0643a2fe96a6410010c748a8e054783dbc1f3c0fa703e4a2b394bf6869146932349d197e0cc6033201ad81ab40d6a4339059448310bfa53410bab17550b2a120ba7fc82c8040f11afc06be0367037780de20704038602479091ca54e178a0bbed11cc0490578a8bbc112b426630e811130514f04014248244c00938a8cd04ad012b011f4214b42e02209d1bfc8dff420f0108422d206bc06bd884f015ae863106f582bd922f60b0a442b040142e12209d10bcb5aa190e8c560c69050c1edd063a4643a95b83f14a364248410050920849c436821b450d780d7b03648365c08f0840c090104904499824e85b568cb3032d032d80a6c053805398b7c05114aec9076383e3c0ffc0ffa078d01cd00fb00fef176581f815aa8091e42c829b685638b64d3704b7e10b202e2a164e8bad45d822c8b4d062e94820021024081407600828a3a690d6c8d6f465f833181a140d4a5d5b0471048f236690d9caea0435e035f80e20b9be092085c2511aa8ab118640bb205cba17841754aea0048f211c0128eb1be1b348d9b43672367d0d780d7b06bf01b080e200e2a03800387d735cb988123c8d9a46cda1b391b3e86bc06bd835f80d840710071501c001c3e2e6b46190b9bc1fbe07ec173b03d4d5cfa0f7b3fe106b646b7a32fc198c0cf3033103529715c10010c7484b6025c03bcc1ddcae0009f50c764523031185940323e0b848c76564e018e11754adfb084c0b4b045c4323e092085c24234011c008e20947163782ea90bc207ec07bd810050c748c7647ef8321d0d6c8d6e46b7a32fc0cc20cc60679834281aae0d560331035281ea6ae2e4619043ad59388d7e070d2374c1bae0e2b1422a1af0151686440328235dc5a3e85fa0413a2be8183e847e0304213882984100109f884b607cdadf78200a124118ec8e064703a1c111c1486bc06bd835f80d840d9a06d9036ec0dd40dfe070d01b801ba40e17036e01b04123c848e4238011c4128e09460413ab1bc16fca8454545a11f810b40caf12a321938160e293944d5a1310270c8734643c3aec1d34a2ac50e69051863b2292c3f6e2dfa5212b43e0800a2bd108b82e5d134c89a74264a2bb863b23ffc162e2daf07fbab6fc1f74add3423882918123c8d9a46cda1b391b3ea81a435e035ec1afc06c2037101c400dc80dd7070f82a2d195c2b7946230c8f96e6024791b3486ce435e035f81b1eb54e09208fff02380251c128c2dc502308e86836321b210d7806c0070301bb16d8412415b3686c646c7a1b210d780d7e0360038180d9c06ec048f211c008e2094715fb0a8b94848b43c3f5c29b6123d0490463b2b65d128e0a4b048f236690d9c86bc06bf01c400e002d9d191f0b2708c30fff16cc0fdb858baae785df81770639c16e85bf4b4495a5a288a56c18b61908e4091e4fd7a36691b3686bc06bd837c81b5406ee06fb81c252b1c1fc51f6c8b460fcd059008950170515168dfe435e01c400802ad54048f2123908e0047102390b5585914885e042d017095ace0590081e235f81bbc06f102b622b5d0bb82ade164c103c42e0a35f81bfc8dff46ef01bc40e08070a035e035ec1b6e0dbf0374037b81c54a6fe20748d7e503705903f5d0b1755db091f4d1022298499418e9190e988d439f0c36193729b20c7509ab09d5063a569e818d11acc86b4465f833180d6c2d3746ad0321d194e18460c748c5614060c87831d2309c0c2818d20c748d47035b035d8172e8c874302032a9563427fd1edd2d2751150c7643672a0c91afc0cae222f29a15a1f063a434301ad81aec0a0b4643a2f1c65541709091cac8213cb0d9a8200218494cd60d5a508b8205d198c097a32f70d7e20752b77544522779686cb0f108e07ebe0802ac9e4206011c0123c8d9a46cda1b391b3e86bc06bd835f80d8406da06db836fc0dd00e060388036a80dc80e2a06eb81c001c3e0a8b4fd722c5c59582ca0025221110089c089b167483f7d671c247d0c748b5b05af83f1956cc3caa0b848c764647a192016fc84a44222011383f56089b04d58b34c17548e8707cd81ca9668c1884213019420bc22c9c4311031181cee0758165d018e950360584058381e491ea68fb35658a17f809780a3a12b7014b03baa8c8746070f3a873b83d4d0b080b0702870b2c50c60299e44bf2c9a82e1214c109d48bd7119d0c7282002100518ec84b604b78b280191e84a450cb820f81ddc8c460a010c764322284594d0ac3c82c90e87887385c288568d77873fa2c781cfc8a9b1648232fc197c0d47108b864d05cbc33cc1aae09a743092b21108bc164839f41005104e980a0901040044bf012f882142fdc4066332a0802848e46cd21b390d780d7e06bb836180dd00dd703800209d15168b7e42b10161010be9fa504cd053082e12173058822bfe43108b1201516ac55031c2a0c84f388e1a4247235f80d7806d2036e01b841ba60700071582df945c48b070300026ad49acb02421300650438a238a91c5686bc06bd835f80da00e1606cd8a334319437591bae8d7b06bf038a80e1c109845c50c7643220a3b1195c065651e9040142e1231d94a0a112a109802a2d104e9fae048f2123908e20472042d011f8207885c146bf037f91bfe8db3038201c280e1806bc06bd836dc1b7e06e8036f0b0690b98279c4657063282e1231d9175490eb4262085310c9c04e10322026ac52728bd3525f063a433129985198c06064dc70401470d2387d0d7806c206bb838581b3e08274247211f8319431d9191e87114389235ec1afc0e17081d2ba082e1231d91ffe0b1715e40afa01f74aae755dba363d195c0d7e1483217313ce4170918ecabdf42f88af49195c0bd60647a80142b64170918ec8baa42f90af49195c0c8f4388a1c491af60d7e070b840e83194100550340c725402812391c3c8827442f01b000de415b2080285c2463b23ffc0c882bb707dd2ae7d0e288e2a435e035ec1aee0e1b0413aadec571a2eaa08028fff1573a3a190d8c8d8f435e035f81aee06e806f701bf81c2c06ce081d0209d091c8530422c021780b780b164305018c93ce410050b84ab9305d5217c4571a082746bbaa0150d780bd60378056c82f90aded23600e1e456d21b00379410050b84856102f8815b10de086f2435e01b001bdc06fe06cf03878091c8c72442d02f4c0b782c5a0c4205f218e709fe4ff284f49571824791b348d9b436721af01af60d7e0388036a81c540dd70545a293856c68510078d2b2a82ff0184956362bba0f040fff15952acf01fe407fa03ae01f000fa407f204ef0abbc18ecab1515a28323d0c9029a045c3060b04dc88fff02522880d08880cbf06950ace80fc8844c1d0d0fff03288296c14bc26e443da21e8518ae04ca422329a13f5d201a0c250400448fa3ffc17ee0612558ea1ab10880056e4330895d81a5e06a20635a15e1186e16da1ffe0ec707c781ff81fee87d80fd722c5c5640059050fd04ee03cc2ac283a3418490aec98f60d59063a46a381ad81aec1428172f0fff07f901fe80eb807c003e901fc8561284ee03cb23a19112e12921ffe2af246b321ad1197e0cc606a3835680c248611557d22fdc0bf807e455740796863b23ffc5340907d0324044143d0c30d80c38a68218d68c6a430e28d6858b87eb944543ffc1d0c8461423021160fd5c227825243ffc163607e451690e86848fa12411ffe04680238011c408e40946150e83fc80ff40e5b03ae01e180f8007d203f903fdd1eae87e8450f030e818d68d6646b3a1ad1197e06610663032f80ce20cfa068381a181a540d32034e0351c0d6c0d760669033fc1a16068e069f01a881aa6068c069b035681264aa36458b8a988172e85e104ef0aa405544851e051d04f4944a80bfe42b88b37848fa18e91ffe09f6512d827990a500c57053b2282d094c094e05e582f1c3e8a0c1e465509b942c741001080285c247ff82c6c1d0c84614363236391b1e86c8435e035ec1afc06c006bb836dc1bcc0dee070301c400dbc0deb071501b38207406ec0413a2ea9091c87b44545a211808b008f2042f014a018ae08174505aa7280994079644d5028e809808b46175605c2431d231d91ffe2a3707dd2a9090a3c0a3a0643a1e590ca20e864230a1b191b1c8d8f435e035ec1afc0e06038801bb80e120e2a037882ea9191e8c4f109ba45a855bc100108028fff027e213080982081743cb22118104ea1281d0d0a9f53ad0fff1517a27780c24982c082682fdd00dc3ffc172eaa2707dd227780c248611536ba6a7820022b1c13bc29a043092878844b88bfa1363a1068553c10015368a9f614fc2287853aa2a0f14f922a380a9207cc461d031ad22de2cda0c748fff0613830a81856063c03f5231ad1ace86b44330833181a160d3e03510356813ec8b3642cd229a816dc85700573861287ad83d394f941001096c04b810c5078094e60a6cc535c8b1e02c80a79514dc0a1e07a583a680f540f4f471fa6e294ea81ce91cfe8e6b039f239f918740a9b0635a35991ace8cbf033081a701a7c0b2b166d091f431d22d6c16bc0fce43d5230e818d6916f0b350b17120f074082e1242d518ec84d644e9029780b128c8f456f246c00c0015f20b848c76456ba15b1535085dc055ba26ad536a135a483c1d1a14bc99960e8c8592483d06115471066146abc960c31d440f11afc06be036703c18473e1d020b848ad742b621770175490ab05e7293982c9074092eda79e86ff0b7e8248224cc533285920e710be718e505c254bfa36691b3ea832435e01b080bc20dbf03880387c172e8c7246a3a2f48179c0cbf06ab8184542b68c7642dd01610191e84ea0324293a824822479091c847004a30251c08e204720200a170918ec8b1e02c90a54d1afc06be038501c384f388827431c2a3c118e485e105e902f3810b4064e032402e5d1a8e8cbf06ab818490c22988d079f213a91b7e86bc06dd813801ce485fe1cfd0401463b21b480dc20dd306eb81c00508a8a8b45bf219100c90058405838a4e4104ea8395415a14b00bc20b9746a3a32fc1aae06114c468f3e8200a11f8085c04ea0a61040146bb83658104e847e147505308200a170918ec891e4247211c008e204720413a17052078847e06ff235f80d7806cc038501c384f3886d006df81ba018e4a8f045e70a3a80c8814c20802a909081e235f80d9406ce1480a247951be040c12a7047882482251cfd7c44e824841b380e14070e048f2a34831c410050b848c76435f01b380e14070e13ce2209d123c863842e60327941dc2a2d1bb486c203810b7e82e12a3b10c7085cc0c51279c46bf28458200a2479091ca83954720216827541005085c12020c228caa4ff38d5782482247913f60638470d21af01aee06d010b1049c831489fb050180fde51a304720c51289a429f01fc00fd8a32e123ca8a7091d282407ed010050b848fff145d225cc12ec0f0e432f040451e368711543c835ec1de486e60a1128a51445219782022871043892389d0d780d7e0361036681b4e091e42472a29c51501fc642c40471093928790f650490540e103a87ff8a288217e3f6e4e1485e202f2097ec511485aa07db21ca932fc1fc051228fda03f603ffc1fb685aa05ab0a1507db43f681e0ca2361264852820610fff14298a2247edc3ffc7edc18e950f00b9746a3a1a91197e066106ab81ac40c22865250f90fef142a07e083172a1e53fb440b909f4286d3f74a1d918ae1fc60fd8285403f8a18e90c540c87432403ed950b0a86943a029ff11654a13618ec848e46cd21b390d780d7e03710372c0e200dd713fe0323d1cec8a5b0284a2a2d13f4279e123c86ce46bf09ff03a042b1d3c743198504007ec141201ca850923eda483c111506bf01af90b849fd90bc405e412fda65f863b2375c0e0007120545a43ec5bf4100110d40ad3420d09a7847382398314410050920849c4240211c01b2ea338104f05c246cd2367d0d7806c207030387d3ccc17091aee86c1435e01b081c340e0a4f330cca5330a332c0bc480ca1ffe27fb46bf0a06c7edc23ed3fbc164081e4367d502a86c202f88387c639417091b348d9f435e01b081c0c0e1f05d5217c863941ad91ade8cbf06630355c1a9421580c2305c246bba1b050d7806c2070d0382840b831ca0c589fda165440f20e1c279c42f88c72852784e88238049c831d22e5d4fe28d47432921ce85cba316932ec1a9218ae07ec4f3d0400448fa18e9142c0a2b0513014504f5a0b9746a3a1a911a968cbf03308332c0cd00cf3068d834b81aa40d5706b3019a81a3e0d3306ab01ac4199406124308a194818b4a79e4635a878c16b605ae05af8395c124e092b03d523d99187427b64201012f809a2903244c58845c1154060842af0aff82002205d131e04d144d3212f0422e0bfe4223222882f1018451aae8d5a465f833180d6c06b403f8a18e918ae062a0635a3d982c903d2a4f2018ea1afc40d60b848704038702ea918e48bb70c710baa435e0e06842f0827830326e5835e0d9a850d0a079372231dd2eac124118eca763451981468146e0e4607c381f2115168cb606eb235ec0dbc051013bea2e193ba418e94dc88c7712eaa9ddc4bbc9bb20bf40bf702fe276e82880976d4ed485fa05fd02fec1eee879042702226839e418491ab48cc6035a031a90bc825de3e7f0400448fa9b89087c087e02200392c0e5c0e5e03990201810140734465b09cb1170c2740030921ab11ab48661066301a381a5e0d26035a014400c74a5db4635231ad0c9405e4030d02bb8a94418e90e30851012eda31dc0c900bfa03248878d0e508c6b465f816500d688d47035b033181ab41087118d871e938b818491aae8d5a465f833181a3c0d3206a3834980d680b974288018e9305826e4463522b390ca40ca602c08abe82fd01c614e148bf702fe01ca11c768594044d011850d8c86bc0388270485cba351d197e0d570308a1441376c100518ec8bab05fb817f00e508e3b444d011851b1c8d7b036f01bb81bd60510137221944191e8a4a12f9015f109c28422156d21e3459906124c852355d197e0d4705cba2a7d32d42fe8643c96e92e1c35bc643c1fb9370415d87e541fc5196c267b535e29b611ade8cc603312117936b26d0850f25de831d29b3d0bc406040643a192536049b384cc2845e0c74a6c44d9722a80b830b9746a3a32fc1acc99fa0c748649064b8b3785fb01758190e86520633a3599197e0cbe422f2613134e89a584d5e0b9746a3a32fc1aae0d5e06b3018454c16851043c7063a5353897ec0c228ad24356235690bc898060c748bc602f10181015a48c874693a19240cc80d6a18cf06b646b7a32fc198c069106ab8352900d418e94d160ad24348a349d4bf68cbf03320351c1ad4266f172f0400534222aec178c25fb133088054569c2e5d1a8e8cbf06ab835980c22a67c5307063a828822cc9335818491aae8d5a465f833181a8e0d26108b82b4d4cb4a65e22e1060402f10321d0c34319e197c8662465f833181aae20de0c250c8f4627916a82c908aa02e0432f94c0a198a422e2b4a08009f3f4c8522aed00ac1001123e863a47ff832d80c249f3f4c852355d0d588d5a465f81984198c0cbe0669819b00ce20ceb067d01a041a8c0d4703580335c19d40cff03510357c0d68262305cba2ecc0bb0054e02a8860b118ce88174537814c80a680511050f0286c085004290427023784afe062e45b508a30194c09aa4b030400455d81790102e8c6a5146810601066041a0537814c80a680511050d826ec09a896c217ec0bae02eb02b4d4b2897ee18ee21e3450da5a1831d2321d45988652050f01880633c32fc198c0d5706b7a5f58330833181abe06b40633a8a352c2c1a451a4c8cbf066301ad81ab41ff00c230847102f082a102f04904230a1b191b1c86c8435e035ec0d8006d00388036a81bd6070102be22dfd0b828b7602ce07e1424e4164920c432d84bb49483422f13c9468d063a52dd0970d18ee25d205cba8b30439c351e0800982c12e22175818d68d6646b5295d8197e0664068f0349c159c884a157d135b422f063a4643a878d197e0d47111d02e5d18d69174209b06b646b7a32fc198c0d5706b3035282550184a206a9133091d091f431d23ffc170c055c02f205b5011ee0c67422b018810c940c770251016e12c0418e94b2e0b974352235290cc20cc60358835bc0c5c962e17ec05d60cbd0c67831d21a451a4e8cbf033201ad81ad40c8743290c67890d0c67831d226a80c1089b6063b8bfe832486208fef04608605018192bec53cc12ac24ca0c748c770c5d256e190f0a1f02880ee78569a805c56942e5d0c08321e1acc86b4465f833181a8e06b606ad09550308c1ad91ade8cbf06630355c1a94448e16ec2dfa0b848c76430b030bc59f41658080285c2459f21679177e25590252220fc15e4156a18ec8c9e05230c4e85cba1810308c18e90c0c0c0a0643a41345cbc13205cbc12414a7e44ea1564167a0b84a53918ed0490470d294dc88e4170918ec8c73431c22f3c185c06560c650401435f01b38091c891e447d1048830b030b831c412410e1c8e1f46bf01b080e000d9f02e02256824741005092085c2463b240f11afc06ca0367036d80e14070e10a681239123c88fa04ad023ec12ae047842e0210801bfc8dff435e035ec1b6e0dbf038801b78191e89bf426b294280c708c7245db8628863b231781956099e13af23a0190f049044a3024790b8290f90d9d24cc4543014f014fc24d3078d83b9d0f308fb2028a0936049d488970230a36390d908d7b0360036a80e0205c1424604a49272a24583eb023be4b1c15528248240d51afc06be036501b3849a404014230284bc104e8478042d091a85a9040d51afc06be08b2a3be85158edb836321b210d7806c0036801c050eec170918eca4bf125421858185c0ee647ff2197816ac1035431c235f8387412410b848ba605d383fed0ee2865e05ab040d51afc06be036701239123ca170520f01b190d9086bc036001b400e02213809390490521f8913c493e8ed647d923e690cbc245b48932490432f040451dce8fd7438821c4916a406bc06bf07ebd0d8c0d9a035f085c0247492301dce8fd745a92418922d840f11afc06be0367037181b9c248311cf87668200a917914ee0a4a02920148822ca239f02f808e0413ce232a0230284bc1d940ed203b803a381c6c076e03b501dc81d9c84520413a276c2142085a042d8283c0ed08a4f02860262c422e09a64bfa210b922ca225c483c59320b500b561db50490522803b690b5011650895011811516895b22750b5647750490478da1e051d96865e05a9040f13f5e8d7e023901b3822ca113002472118112ae127208028b2e11d2890b51034081e078da3b2d0cbc0b56081e27ebd1afc241e0365011e142961fca41590edb4248290711f64865e05ab040f122541faf46bf02a2d0d9c048e4256044e9092089464537241303cc2197816ac103c4fd7a35f80d7c06ce473d04014248290092022871043892389d0d780d7e036101b180d7c0da7023021185425e0897203123fa444b811850d9086c003808170516ac1fc608028490463b28ee916ac23d311ee81181425e23e60647a8fb01516a34e0dd50490463b2256c195e049c514906d0824821c411c4e86bc036101ba81b4e0a8b44ad849c8248231d90d8c86c8435e01b000da007100376087bc24e412410b848c7643060191047761f5811df21b190d7806d006f3037b80e10049c456f086fc16ec08b302c5287142c44100508c0a12f2ff10adf475d0490481e27ebd42960d7e024e284a00d9c06d0424721af00d8c85c20920911a0230a43e80d8c86bc03680127116ec2dfe0a80239c078d81e611f648e0a17f4184a3f5e848e48b2a1708200a1241470a8b56081e244a8466e1faf46bf0251c0d9406cc036701c38091c916502302118512ae085a020f012013f8211e20ecc8ed60765829291a8c1005092085c2463b22c6c0ed8889a113587d602ac090e34230a323d1afc06c646c721b210b740ddf038201c380d780d7b036001b401b6e0dbf06f7038b80dbc0deb071501bb0093888b308dc846a0175484d608c081804104e89bf442f02ee80bc00b1646558c6f863b289ac45508bc20d780d770368101885a50edb823a02d48fd7c2a38151e2b3a459818460800891f44dda26dd087c26aa437e0a8b501121bb1115e06c0454905c245e9099e86bd8d7a88978710865f833181a8e0d5a03092184517ee83da169e0b531faf0ed745a78eda91928fb6881e235f80d7c22fc0b8322461d1d0b4f0fcd071043892389d0d780d7e036101b180d7c0da742ed045a023021b190d9086bc036001c400e02101145e3091f47ff828e814ec8a52117aa295813cc0c3a049922da811a604a2426d09f3825e0bfe866303398914c10013104890e50e522358ff3437f90e0286bc036001b400d9085da15562bce123e8531052902959159431d9191e85ba16ff0c560f6522cc1170a32fc1aae0d66060f231ad0bf40c3245c505ba060b058a85258650848fa18e90ce20d47035b035d812648b974643a29580c540caa45b78b7f86c78860d08981186123e89b6427e223681276223a0c74a2c20643a1ad91ade8cbf0663035981a94215818d5063a430201948172ea28b18d5211704bf09a7825f0817826a21d582d90c9b831d21a040d6c0c874607014a84e7c2798126488d313ed063a46a381ad9113c1001123e88c6023209f68380a8a8d0d8004580364046086ff21c050d7806c003640118108c288b33f57116508c3062a190f04614fcea1b1908fc0458035e03618fd2c1af01bfc2dfe0802889602261fac850f0c6a8ffb863a88b70d478200232f819f4068106a382e5d098404c1040ba1350fa8c124118ec8c8f452d816e80cb0a2154717a1af01af606c606bd01b4442d0127208029faf481e235f82074840c020f1f9d824821c410e248e27435e035f80d8406c6035f0369c08c0a1682033091f431d214604f3430d827e4247d12964fae0ce092334665817881ad631aa1ffe0ae616dd063a466da33790ce08cbf06630332c1a8e0d5a06b588870635445950ebc1001123e88c60463890b82fe04dc8200235991ad48cbf0332032f819ee88de0c748d47035b220e840ba219c81941001123e88c6023209f3831d233cd19ee8cbf03320351c0d6c0d6a444f0aff0c11055415d7220d190f063a4679a33dd197e0664035b035a818d6a21218d509de09a30652031504a9c60f418e90c920c3310ac0c1e863b21c401c5c86ee186c8662206a955343870833121f11c5172f0c6b4635218700c542e5e197e066110fd2342c147608d313e7063a46ab8359818d68c6a4619019480ca085fa183d091f433881a18420224ca18ec8dd70389086b4545c37181b9c09e70a110c8f452f8a8b888e06ea831d219c519ce8cbf06658355c1acc0d7209a9061190d6063a831d21930192c60aa18d491740c2310600b8104904898012710a5c112d428921d2080306520c23063a434081ad90b54118108c288af3e4306b64c41861190b586b683092774c4dbc247d1acc9882465f8234d050417a860bc1160f90c100508c0a12f045788278297022c81516a14008c10658191f063a508aa134519e6867a465f819840d0206b6067f885a4190e8a3f41ef0a4a191f0d5706b3018490c9231ae1aae184a0c748cf3467b233dd197e0cc6033201ad81ab40d6a0308a184918d68c6a4329121a862b0c878238012910888044e044d83bf90ee88a3a080b217f819fe90460c250d7e0da50468023883bb9143c85ee0ac4099a045b085f82482363c0da47f820a442a2e1a168661033d04d18330867a861d031ad13ee8d6743308d0b8200a124108c084614457822c8fd3c100508c08461442d01078413c32fc6854321d181c42560802859202302118508b00449104f040142472247911f440a2092084ac024721b391afc070016fd05e2172f0c8748598b9786b3246d835a4118113ac90e50d8d0896057ba5798230c42600c5043ae0920903c46bf01b38091c895a0256017011516870243610dda837621b00364414400a1c3d7a0b848ada509b82ed85d5425682e04170915ae85e815b50d6a18d7148323cb0c87460709cf88978d7782250461824821b403f56049c4230a11c0b25c12411aee86be435e035f80d8c06d20230a225c24e47f582004247d13968a764f90022982b0e121220fa307a0800886a415b0e6f4278877483ca213c43a0431a91acc8cbf068381a1809e4141219f40681332f076642788e6e908186ce82ff09ba85e38b978378a35f80e00817608f40528140f05f0159f06714673232fc198c0cf306a5080f04d3c2fec4dbc30285cbc823441d08cbf0679826991836203c4352235290cc20cc60341033ec822c33e80d020d0703580135009e404e642822302c181c316a1ade7fc2178e1846197c86624665232fc198c0ccb06798355c1ade0d4b04d3a7fc0172e8baf0c250cbe433123329197e0cc606658355c1ade0d4b0ff8112386ed21b080e048176123e89a6503ca33cd08f40cbf4141091f431d23ffc190e893245fd826dd0c248c1e44dd225ec11160b974605058e84330817824823b2d16ac2001024e21b410da286bc06bd836681b2e0480091d06711265040044c781320102e8cbe4665232fc19960cf306a5880f1033482441ce489df1ce704f00278878e8737213c076741a191a1c8cbf0330833cc0d48203c134d0400447b011e8102e9090465f212c9030c32f90cc48cbf06630336c19cc516e134c97f4068381a1809e4281e0c748cbe4331232fc198c0d1606ab833981ade12290ff820598743a13c03d148154200481584d3c263c4d34336d22ec813609e01d02197e046a3e7d0429102f0b470fcd0b530b8305f102f90baa83120baa853b23079147e475612f62e5e197c1f50102f06714673232fc198c0cf303312047866da337d197e0664065f033dc134c840044c70422c172e9f42102f063017550b33459b219285b7417f05cbc2f6d0024100108620867040ba688119948bdb02f70332c1a962e5e0c748d4746a5232fc198c0d5706b78412c3bd642fa211609a744bd081782780f3e846b81540ff1c2a2d0dd486ec435e01b003f5606c808c30b6e166f0ad3456921845175c0bc6172f0550102f13ca0d230cbf0ce309a64643a4f28679c620c338c170918ec8c5f03180323d1754871246bf07048feb903c8f2406f082f70b978479890e86bf07128765a11c4123c9ff448448d9b85ab02d4c76bc1c48191e87003cdf0681035b0407c643c10050b84897204bb04fe831d232cc83f41ad91ade8cbf0663033cc22fe897a134f0cbf1aed08f3102f0638428309fe8569a46b0487c2ae840bc1271116411823e661b220c180deb07079fad8226057a881e22b5d1afc1bc610ce04310dc0a520c40bc7c743ce46208090c8c6b466da4864197e137222f3049045ab044c03f5c091e4247211c4fc0c17f81ab4184a3f780a8b4f2c22838188c18e218ec8a4704fd8323d18be18e20cac323e094424ca197e0cc6035b03568190e8bfb0c25091e4899903c86030af38fac08278200a12411aee06d00413a112424e4266c0ac4217e18960bff0ca10490436901b6022481272080284904230a1b191b1c86c8435e035ec0d800d770368036b80e200daa03808209d20221f88024e2296811f6544a08e07e1615168a5b191f0c76425222dfd1496446e11f6127208b43cde09208c7642d801f441ece8f5642df2289821f240ba0b540b520fb50401424821c410e248e27435e035f80d840d9a035f0369c104e849c4473023ec48dc1241205c8d7e036901c000e24049c480882dd82e043d4d0fc48a46023896078248235dd0d7c86bc06bf01b1880dc416824747d24200410010c74868106a382e5d20fa0bee0b8289cf831d22fa817d6307a160c858c15b70c37166d097f134f0cc619ed07ec3e3b11270c250cdb121f0b974c428d4782c72331869b410051076082746bba1af01b0e10f20d801c061ffe0d5a43572331819960d26069b9f2a85e594e682b4058e8200a1c410e2486bc06bf01b180d7c0461444b082782002213c1096409e0800891f431d278f509600a660535812c809621e460f6021020087c087e043f811000e5c08060405048e03dfc9f0445c30175817ec661e0c749889465f8359818d68649311f129e0f7806225197e0cee0679833f81aae0d6604dd0307918d6988d461b1b53831d22e1825628c0f0f67232fc0cd80681035b0272d190e92a50635a72f91ace86b443308331819ae06a2035d034d81ab406124f6b2262c23e412193da485700597989387ff86541329819c00b1d0fff069701a680d420d5706b30184918d68c33061b817600b6c0aef0ca6058e8914a19c50ce48ce64673a32fc0cc20cc60665819a019ac0cdb0679833f80d220d2e034d0355c1acc066a0341035281ae40c6a4635a18a418641ea345c392b5831d27a7117d406490643a18a81f362e5e0800863a47ff85a20183c861245f58301c181e107d458b8321d0a8c0a8e0547815200e4c0754077d03dc81f3e07d243ea01f5808080406073d219200c34064a061b015a0115607cc446f840250b1c87c945a78121915be0aef4479011192ff279ba0b741702080289cb44dba2628140c097707afa14483ca084760475879600a1486e646e7235ec1afc0d7a06f38209d15bc0560327d0490463b2296814b6049c4647a369d0d84389e18ec9e470285229dc14b605004647a371d0d781c422262373a0800896e04b781c701016150f4914a303c216e19ca08009e3744038202c171605c83a43063a4f07078643c481e0845f582fb8170e05c6060f276011aae8d5a465f8331819bc090e4487a2348eaa41001123e887e043f81cb8100c080a0d05874851816117529a70400448fa18e917d41e08443f021fc100c080a0d0585364e90c1001151c0404020302e28171e6f2e0800923804872243d3bce88d20d058760118161483040ba213c0850084b0c10a18a83bd49df3465f81a043bde273a0c748d660635a1924d1ec18e919f406b6026a22fec643c30791ab48cc622ff0400431d276793b7e1dd20deb85a20190e9d4d461986f41105c08320eac833e81a8e04d4483e826ed183c904619ff0400448fa59502b0c13d209ad859f8126499a0026a211e8102e89af041986610311a0b97460f2620c6a3c18e932721db34326026c8247e8cfa465f81a201acc052144f90c6b848fa18e937ae1d97465f819c419f4068106a3835d8126484d445cba41f414a6094f04a902fec09d08c8745e50caa8ebb2764437ae1d97465f8755117ec75fe0c748d1606b3029d918d6852a24350400431d219303afe8cbf06af0359818d689f202eb01881311a08d70ec02520c29a6884b102f1d423703091f431d219c40d6c1d5444992321d170c094f256f0400448fa75812b0c093244798253c08f4129e0eb3232fc197c1d54440ba2e181066665a0c748d6609eb031a918d68c9632f5063a4deb85a20190e9d4d461987551197e0d1609eb029d914a664da123e867103408351c1264907d052993a38635a35991ace86b4465f81984198c0671035d01a3029d629da0800863a4405810183a608bea05f5818f8183c8d5746ad232fc198c06b0066f01ad0121c97e518d5040045cba48e01a8e86a44487232fc0cc2084f047b0212c1acc068203588407caa1c10011ffe1cac454702a683a1c1b8144b7025bc1c74074a03bd01e100f0c8f0f03c403c58386c9c3d39f10400448fa18e9101e087e043f81cb809240b97491c04adc1a8e8d4a4487a32fc198c0cd606b3035bc18d68c8742cc1bb382002247d0c748fff0dc0a12d812dc096f03a501e100f0c8f0f078b070d909221c4242950735939c20c6b43248321d279468f60c748d6646b3a6209197e0661023501ad80d1c0c8745fd0aaa8890a18e9162e1cc50c410243d18d68cdb4337232fc0cc206b603470321d0c34064a0e3c0554848fa11a008d4093e03c0272f9186472d60c748c6b46b32359d197e0661035b01ae81936321e39600efe458d8155130101a3a15be195a45a78621877dc1001123e8fff0de5a205812d604b604b7025bc0e380e3a03a501de80ef8078403c323c3c0f100f160e1b2124412741c3d0e21229380a540a4f03bc264dc0c74866c069501ad8190e9c830635a35ad199606702fbd0b4f05559968831d230c80c92061a0325030d80f008eee4289071dc301a243e163653ce123e8468049d865f4183c9c700c06890e84791c6786e3a1b910d780d7b036801c401bac105f2a8f0c0f02b707168343a0612477da1ab1169e059003308689c1a5e0aef1dfd0401458b865ed198c0680034c026dc15de0e6f43ba23bf912d404f1029105581113415524c790437d0d78083a03630209d08b022fe14ec8d16465f8334c0d026352123e863a4298812780a40090f4e078cdb848fa70a018d68d6646b5a32fc199606710340819c01264890e45298253c4e5c247d0c748c320e0b8243d19b68cde465f833180ce20681035b01a3012648a530273255f053b418e908d01bd00defa14700a6209f20e05a32fc0d0206b608ea84e6848fa18e919b6068806ab824390a429bfa0643a35b91ae48661066581a0819ce09cb44a78932848fa124118ec865106070307909cc85fa02ff01a091dfc86610b01019c820be093244a5012711cde844c025221b510dac86bc036101c400e2c57ee0c749bd70643a14a8181c0a76427324a6468b4247d0d6c8d72465f8332c1a2c0ce73635063a430d03258186c1b2111bf0400448fa18e9344c1bb24204021f810fe072e024902e5d247012b706a3a3529121e8cbf0663033581acc0d6f0635a321d0c340c3611bf0400448fa18e937028a8f0dbc215a10d22869246932349d0d288cbf0330833180cc80ccb033881ac00d120d5f03460356819be0d6a033e02439121e8c6a4635a6e2412648a53023d029d90c5c8c9604f9030380a429ae1183d091f431d211a811a6049e0310229d90c9255460800863a440ba32f923ca8cbf05f502fac1aae307a0800891f431d23ffc0a900549039301d501ee40f9f03e923e9c0fa807d603e4a6a3d356c8c320d9826d30347a8cbf035b0321d0a541b52053b2127814760a3e0487a19b919be86610332033bc19ee0986134f0d17434621984198c0d5f066f1a3b831d219240a40061a032501f31169e1b39448fa11a012761a2707cb22bbd1a5e8661033d0345c0d586cc6121e8cde466fa33180cc8068c06ad033dc2a9229da123e863a4d8c21868192c0c360d908237c121e8cdb466f232fc198c067103461b1a848fa335919ae8cbf0330819c41a2e093245298a76848fa18e936160c87435b235c9197e0ccb066d8359819ce090e4d358c6a848fa3ffc0a540c0e0d758243d19b6866e466f2337d197e06610663019900ce20cfa034081a240d180d3606ad033dc12648a76460f248fc139e845402c72269d0bfc04f80a431ae0465f833cc0d100d1606ab829d9183c89f20290a26cc4d3c247d0ce20cfa0340824c935a01688460f24d391ab4894f06630273d19ec04d444d789a7848fa6b1814ec868c46630337819ec090e44a7842344e7c247d1ffe09f2091f8273d129e04540487219b919bc8661066301a241a6c052142ff058e848fa18e918d68d6646b3a1ad11ad69882465f81984198c0ccb0336019c419f40681035b0335c1a7c068c06ad019c0121c9a9204992294c129e0a764d4b0321d181c1240183d063a464d014781664237e123e8491024f1969831d269f018d68d66435a235a9197e0cc6033201ad80d180d5a067b818490c22904b0643a19302a9029da123e863a4619068e0349a1a69465f8336c1aae0d6604872412c18d48c8746b92332c19ce0932423d197a848fa18e90ce20681035b024c9190e8a5306070412d0d588d5a46ada1984198c066403448337819ec0d1a04872243d14ec894f04f90273d134e89af0a43091f431d268f5197e06b60643a14a820968d5a46ada33180cc80cde068d0243d093c29da19b60d5e0487a11a811a618820c74861a0325019240f98861245a781ab11ab486610663034bc19bc0aea0487a3e5908d00aab32b50fff058b86838343a1a204d0f07d282002428440bc16403e4c18e915a6990a4348a34991a4e8bea065f833180cc806b606ad035a82096121a18d70fff072da164838c42e18170e05c405c502e2c308807ec090c84794121c890f4cdf067a10800891f4405023d83340849e0cf6831ad1acc8d67435a232fc0cc20cc6035b01ae80d18484a186605d60cab05a2032f431aa0800891f440ba6530087c087e043f81100092412b70ceba1870186e12a5446fa1ad9197e335a0c748fff0635a35991ace86b4465f81984198c0d47035b0335c1a5e0d3606ad0421d190e8bf60ca823079181e058e4577a16c812fc237e0c748fff02ec02eb830588c6b46b32359d0d688cbf0330833180d6c0cd7035101ae80d180d3606ad04848183c8c0f06070321d3346058e454f989382a9015c03120237e0800880a0479993686bba1af90d780d7e06ff01c4882a41350813c1001123e863a490c82439121e88d20419064d9129e047a0cc22175817ec19390635a4adc9e644f28643c65bd186619560635265e9181c0c1e46ad2331819ec269e0c748c874317235b90cc21ac60da086d2435e035f81bec0df322f104004635a65411ad68832066598f78a7d0a768cb10417c20788d7e06f981bf0cae41b410da486bc06bf037d81be605960b3d0c3202d0a5ff11bec904320bf0d66435a232fc198c06b606ad12b58635a17691ace86611a9d091f4c7a864d0328c892f024c18cc8c9926508080098f9102f04004419064dc1a3c600e092086d2037c01271116616260bac05fc2ca30cbf2eff091f49298932858d82fdcc8541001123e98f9040ba64a51254092b025884864487c5ea80c748c6b4619817581764190a458d8644119b68cde465f833180d6c0d5a060f23038322c07ec190f091f431d228b8145e0a32049318ea8487a121914cc0a6b025901fb0c8442b4d224c184a123e863a4c81a28c824a64a560c7498fe465f84c9518fe63aa0ccc0668067f020d92fc81122197c98b00cc10670121f06611a5f0b1a094ba4498569c35dd0d7c86bc06bf01b5021c688eb052304a48200232f819a60681068f01ac0102e98d00635231ad0bac0bb20c6a26344090c866e43308333819a40cff041b226dc2244272d09cc8c0f11570a060c5d06b446b5233180cc85e8e0800891f48f28494c24321295443f021fc100c080a024904adc3158090f453304ac5181e18b20952831ad1acc8d6a465f819901a3c0d27257106b646b7232fc0cc20691068f92b88c53a32fc19ac0d6609598c6b831d234780d6c12a50643a31ad17ec0d67435a235a90cc20cc603320335c0d4406ba06ad0349c252e12b907ff8237d16d6051e1937188d0a6992b1831d2303820fa90b3190f068106a3841f44e7c1fb0c42432fcc0ec1e08c3e432fc6abc35991ad68cbf0665819c40ce060d60c749879464313c082002617d10661828465f832f80d020d47040ba41f4172e89960c3185175307614430635a30790b3006ac4555219843474247d0c748a2f051904e6848fa18e9308c8a2e051781460146409260495031ec18fe17034bb1232fc19e6069106ab83598252e0c6a4b882302c1834181c08498ad2896e2302cc1bc1001123e840904630231c092c092e075d81d80a33c359930688cbf033892298913048cc2452243e1acc86b4465f833180ce2144306ad04fa860f41760175c0c6b48ba0612868d835981554859818d707404bee81fb0b58c31a90bcc8d66465f8d4f867989a6820021008bf9c100520788d7e035f0209d112c0461436321b210d7806c0038801c048764337d0cc80cf7134f0d7a46bd8d978330819e84d3c118108c288b3253f09a7467b219f1198c0ccb06ad01a50bc9440f10b428d7e0df909c7134d0458104f06be104f0664067b89a6865f8cf385cba351d0d488cbf03308336c1a360d66035882aa918d48c6b42cc0121911ec18ba080084dc44dba20b814d6243e197e336e08f8243a123e863a47ff81458145c0a2f028c028c80e440e47074f81d441de60ef607b781ee01efc07c043e103e181f140f8b0493024a818f60c7f03cd225a82e5817620bd705c0d197e069106ab84f58252e0b9743522352d0cc20ccb03410347c199411e80b8a056885c305df810d617a146b321ad11ad48cbf0663019901a3c0d5a069397928200231ad18640c3705d901ef12efe8cbf065f03478102e9790433081a480d580568494b8abe86670334819fe09b7078fa112009e2089a041b2118508d006c646c721af01af60df206fb94f5867989a78200210080864176f4340a3419197e0cc60348835981a1e06b202b4231a9218418ba0800971302b421a491a4e866103320335c19be0d6a0635a1870186e5d360800974c42ec02a7c176605510635a35991ace8d6b465f8198419960cbe03408335c1a16067008f40205d09f408df2e6904004b81a32fc19b60d0a068d8355c1abc0d6609eb0184918d68b97456581a911a968661066581a0819941731040ba2aa90b30048644258213c4e5c10011066041a02a8027cc310417e82dd016f74b81a32fc19e6069106ab83598252e0c6a4b882302c20fa8c1a03522352d0cc20ccb03410347c199411e8056922af90800884e021489cb8200218451596170405cba4ac50d488661033501a081156842609cd0bca134d0cd303408351c172e907d04e7a1399132c0bca0455a31a922e84a5e2da28cbf065f01a041a8e11e80b6a02e5d20fa056842732349d1794066406b50c6a82eb017f0175e0c6b478fa359d09e2089a0330811851a1606c646c7213e80d780d7b07a5a36dc0dbc052220c30b97483e82f2c273410010d220d5706b304a5c18d48c6b42eb05aed0bc80b9743522352d0cc20ccb03350332823d00ad3460d04ac5109c22ae0ad08ace4219047a1183406604330819a80d0408ab139f040047ff85509151c0a8f02a482e581c940726075301d501ee40f9f03e923e9c0fa80fab03eb01010080c0b8a05c783cdd12d416474b2f859dc2d1885fa0af6057580c748671035b048a4190e852a2acb15d5465f819c42452559a0a540c0e060f2355d1ab68cbf0332019c41a34122914ed063a467d219f9197e066406ab81ae08eb4247d2ca816640ac3024c9147c0a3b024f0128409a89576467d21984197e0d67034f0357818d68b330c4109b2026a22ff919f48cbf1aa504b10529855952ca8165842fd026c8af5c5935181c0c1e4ab18d5a831d23258147e0c6b426a23599197e33ea2c7418ea08c284a446c7235ec6d5430d8643c247d2bb285fa0afca2528092204b10529855950c74851c0326058dc190e95d60d6d06bc0d8d065106070586d08d0162b43308354c2c4e0bfe43e6228e82c463d3a123e866e034104e8c485c3ffc1a7c06a205b70b338248231d911d6049c46d3a58090d840626211d0490463b256540f228a3a07a72581c093886d046d3a58090d7806c206fd037f81c4e10110647a18980b581706089804a442be236ad0d801bda18ec86d046d3a1af00d8407140713840440ca0323e123e863a4ac5219840ce40d5306b7048a4126495ec0643a2ff9147c579617f6079142788226808c2857c487e8d8e82950303814ec8d16468d232fc0cc80cd303408356c139e9297115715d44914a19c5197e06912ac3091f4248218e92acc851c0ac305625129404910ad1056a02b6886610669033fc1a7c0d6e0ad702238190e84dc064b0147819340791459903d3909e2089a0acaa1f31254211860cdc06b106b38242d18d4847a0c5d063a4677835b8190e8a3f028f0986848fa3038253c8c1e44a7845c86ad4247d0c7484680ac5219841adc159503c8a28fc190e929e44358253c9a74124109e2089a0230a1b191b1c86bc06bd81b401b5404a4093906922ac3091f4abd21278499418e90ce28ce7465f8332c1aae0d6606b90307918d68c0e064b0c878abb219840cdc086b121f091f431d219c81a7c0d5f06b7024c91476052002508321d16660c0e03100307922e831ae2aa20a764346233181a4c086b0ad104014248255490d7806c60230a1181112c08b3022c01271104e86d246bf06be8a8a84908435815a11a4c869446630332c1ab4067c060f227284d344044545c1a511996067c134f062e18d504004a71212d812dc096f038e01d201dd68f0f03c50202c0b9014ee0635231ad2a3215210a93830791aae8cbf034081ac009cc852a0527862e85550ace831d21924190e852a02732545c340c1ad91adc8cbf03308355c0cd40682094b94e686078541d197e0cf309a306d006d70127116ec08b312bf044c09490a660258848a50ce48661033501a081156409e123e8cd30336019c40d0212290435853d0121c94fb0813a253c455c294c149e11f221c68d7e06f981bf00b2c168229da337e19a40cea067f81289136e223e1ad48664067b84d1848fa294c0a620932449f0c9b848fa273909cc895311570400448fa4f00298e887e043f81c790e6212bc46058534d1acc8cbf0340826384e7418e918d48c6b45e5018a8139c86814341232fc0cc213d646b7121a82002247d0c748fff0a3a210c828f613a24a41847a1118c08c7024a03a5d24700c0b0485a2998293e8d66435a232fc198c0cd3067d01a041a8c06b606bb03568252e0c1e4455813a1139e8bca026a22fec16e40caa190f0fff0635231ad1794062a02f205239197e0cd30340834a81a640d46027422b6c16e612341157063a46ab84f59252e06490643a35b90cc2066a0341022ac274418e9197c8662465f833181acc13d646b7921d831d2309c0ec00c6b48f423599197e32fa0c74945a0a3684e89184e07600a318c6b82002247d171c1466446303a5d2470121a28ba85e20635235991ad68cbf0665819c40ce0516e244c12330914890e82002247d118e142609d12501d170c1443465f8336c1a36069106b3031a918d685e202f2048980ad092290487a20cc0b302aaa0c748cbe033881ad81aec122909f5048cc121e921d448fa18e91ace86b446b521984198c0664034701a301a4e123e0499212a012a40a7643260321d0c5432aa0800863a461381710171c0f474635a35991ace86b446b5235ad197e066106630199019960cbe0338834780d1c0d5a0693819c0245212970487a48f820b888f3055f1236848fa18e927448b8609e924f59197e0cbe0338848a427d40c1e491981ab11ab48d5b4487a1984198c06640347034980d680d1a091f031ad12648c9602540a7682002247d178c05e206352359d1ad48d6b4330819901996068e0693819c00ad0890f4419848f8102e88f312650d5706b3030790bc431aa0c7493c9060f217880c080c6a4643a3599197e1ada0c748d5746ad232fc198c06b6035a0321d0c5431aa123e863a45f502fac17dc072e075d82e1c0f448c1e46aba1ab11ab48cbf033083318197c0671034081a3819bc0d2608f4048a4121c890f491f024c90950094f139f063a495e01c781d2e12dc49b9031ad1acc86b446b5235ad197e0cc603320332c197c0671068f01aa80d6c068c06ad0349c0ce011e8091482439121e938149be8321d0c108b1a209b0400460f21845175c47f20800891f431d218180ca80a76424f024c911e60817441992f48200218e9186605d602ec02ec80c38135b08f404d3926a008174214015a10d228d264693a32fc198c0664035b035681ad44d4e0c748cbe4331232fc198c0d5706b3035bc183c8c6a43290c87820021008999418e9267c8cbf033881ad824520c874487233790ce08cc60665835681ad60c1e43290c6a831d2336c1aae0d6604872307918d4922943290339d190e8ccb1ae5063a498684c6c264a8cbf03488355c1acc0ad342b42307918d48b1a25f3091f433883478245209324254029d90d188cc606931243831d212c811a4090f466da3379197e0cc6035b01a301ab40c87453b2195060f4247d14d61304424f024fc121e8836433721984667418e925d60c1e430922c6825e88cbf0348835980ad08c6a432902af9190e8d1f43308d6e831d234780d540608432902af818d4856848d58d6a82002355d0d588d5a465f81984198c0cfa067f81a2419bc09aa0290a243d105c13720800891f431d22e5d1a8e8d4a46a5a32fc198c0ccb066d834581a36069106af0359819cc0cca0635a48a423d0090e4487a48f8126484a80479829d9102e8c9604f90235c3104494c247011e525690a9f055f0568829503038958c476031d41ca894c430dc0c38237e139e86814341232fc0cc20d5706b301a90183c8c6b42eb0b978587057a831d217581866129e190f06c64475911c8226049c829503038183c89cf46aba32fc340c1d6094ac303c163418460800891f4914847a0121c890f4939a32fc1a3c0d47035b02e5d24fe8d67435a235a90cc20cc6033201ae80d180d2724910400431d231ad0bac05d806198321d181c0c1e46ad233181a4c47f60800891f431d21a201a2c069106ab835781acc120a4635a124414a608f3053b2205d13e40c96046b820cc0a4286204569a15a10bf80b1a055f230791a3e8c0e0330835b8643c18e90ce28ce64673a32fc198c0ccb06ab835981a940d7223b512120499223cc102e88330569a15a116342afa139e89b209a904004469011a8102e8aaa02140568890ca302c919c205d106615a216342bfa0c748cdb466f219c1197e0cc6066581ad81ab40d6b243d091f4259012c4499418e90ce28ce7465f8332c1aae0d6606b90307918d48c6b431501924643c336d22ee867048ea2332c0bac0d6b18d7091f431d21278127c0a7642950321d1866445a08008cdb068b0346c0d220d660635a47e9198c069006a502e5d0bb00ad342b422c688d8c1001123e863a4673035bc126484b20487a127811a4046a053b2205d0a5404280643a15a118662aaa08008432021a0817831d232f90cc48cca465f8331819960d5706b3035bc1a960c6b45cba175818660c1e46070c87831d2336d19bc8670465f8331819960d47035b035681ad60b97460f231ad181c0c33190f091f466d83598121c8c6b4259030dc12648b974673233186a5417092156860922e70cbf06630351c0d6c0d5a21290428157d05c242ef119c82f802f7c3f04337d0cc8349e172e8c3718d705c2463b2465d14fe09df04d58466c175491850647a2ffc0af88bbf0ca105c2430502c590bd813b20b848a8b48c8a1828162c85ec13af040142e1231d9175491850647a45ed14940ab304d58209d085c274e08028c16058b2217856341804130e26fe08008662067b0422c40bc31d9193e15f21a8e2e5e0b2c2cee172e8cbf1a8f0c1e488f06b485eb06588485a331866f42a7c5cbc45b46b3c32fc6b34198469f431d90c1842b20c041942155c0abf15af0cc6067b09a6836421b000e0217060802914f481e217051afc0dff4380a1af80d9c0d7b0360036a80d9004a442380209d10dc08be442d048e8200a452510dc0872089908278369049c8248244f020b405c04247237f90e0286bc036001b400d90049c44ab88be8248244e422601272092084ae04ad022f9091c8d8f46bf06ce835f235f881e41b410d780dfe0b83049044af02a2d1bb485c143610702856923569198c349a16ec257e172e8bf70c2509a74309233d9198c356a1bfc9043093905ba191f0fcb444d079886bf0375c545c2fd864dc124118ec86c6436421af00d8006d0038801c0409388c8f45bb85c08569226990d288ccb0cf90a5e191f040142e121528152e0f9742e0a42ec2bd435ec6f5c1070413c32bc647c43e0248435f8380437f90e028702435e01b000d8406d0036403768093888bf44ad8a8b880885c182e121c100e1c0baa431c22f3c639c1af06dfc197886bc12411b1e06d2080c88bf82802371d1b9486bc06bf036dc1b7c04d609bd040142e1217051bfc8dff438021af01af60d7e0703037dc0e1c0c73431c22f3c1754854a02a60b3b848fa29d9095012120800842902140a07832f07f1831d2412c20fc184a211437ae0d6c8cbf067984d2833081a0827341381177c137a1a948cc61adf0a8a0808a16f90e2086bc1bfd064e180d05ba03048b16831d231d9180e0c0e058b2321d0b740648191f063a465f2426c83dc18e90ce29071465f82fa817d640ce0b848bb605dd8c73829504e68825908785cba2af920921a9208009005123f0e27191f04d4426c09a7826309a686bd8dff86bd86e486bb8827831d2420917d6107d48268c87831d2307d0c228bea032d0c87831d22fac831418e9197c86624665232fc198c0ccb06ab835bc1a96419e0c74867146732339d197e0cc606658355c1a940d7208258321d0cb4104d0308a302c5cbc135827042dd824e4124112cc09670939091f4829863a86cd21b390d780d7e038801c00202217020c8006411265091f431d21258125c321e0cb40bf60c250cb30607061183308d1f84738827858f05c1833086ac826a04e684538817835e06d085cba205d1a968ccb19950bf715d50bf7183f0712080890358200a1af80d9c0827423f048e838005c1835e0d7786ab8c1f828802f7c4d3c1478142e29da080286be036701239123c847e0473082784ed89cb831d213b8203a0a3a0643a26d91354852a060704e885fd828fc4ddc1b4808c088b30939049c44570827827709b685ad03dfc1fce0feb08008c768200a1af81b8c0dca0413a13d011cc13fa0800891f47a701ea8102e8932433123318673419701976323e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18752 22847 == pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18752 22847 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110)) (b8 : f 8 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 41, 65, 86, 99, 113, 168, 193, 207, 214, 220] := by
    by_contra hno
    have : (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b43 b49 b56 b84 b96 b103 b107 b110
