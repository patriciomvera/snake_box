import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 95117487743109) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 97316511015049)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114910844559503) (leaf 114908697043081))) (.fork (leaf 114910844559497) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))))) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (.fork (leaf 31337759285257) (leaf 48929945329673))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671579283)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26940786663461) (leaf 57727112241189)) (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384971407) (.fork (leaf 129968307114532419996565670) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131781917195880447467733156) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 139101174472877))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377182341) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137220976660575446774595718) (leaf 137221566992414602499211398))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 57729259970569)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232238784587) (.fork (leaf 61028197523471) (leaf 61029271330831)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405532684431))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 65427317923927)) (.fork (leaf 52232775720983) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 143870437670901272314216604))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212121))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311194236051052899713198)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217)))) (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 132507057660081) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905775325369) (leaf 136905641107641))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 17114816755)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))))) (.fork (.fork (.fork (leaf 70927023825007) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4309255) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4325687)) (.fork (leaf 4243773) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4424073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055))))) (.fork (.fork (.fork (leaf 4538823) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 1531915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 11543207980) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcb10c853a053b04451628ad6f644bf91504470c87fe2c43214e814ec111458a2b5bd912fe45412a67a1f2ac0a944450af25117297c16179140e0538029c95bd9165e58792c11d0c487ff1604c12fe050e2c3601fe00e520eae03c001f000fa20fdb273d876c83ff091f8b0ced4cf2b63076e87ff9604c0e640734039c839d81d0c0e2a273d8e67829421ff81ffc0fff2b7d9604cb02a58172c1101cc80e680739073b01cf81cfe87424743038a8adf2248a6b7e22bec0b6c0b2f039e3609112fe05a00733b39ed0a60052a052d0283c0a0c05f802ce039bd0e708e7b67432213828bc84280475088250ccc86694369233380cd40d76067d033d80dc24574428e141d5395d605498915c06b02a581c286235be4a99e5702adf958132c0a9605c12fe56f9b0230ffe2a698eaf87ff15c003c0c3ff8acfc1fe60a508ffe2b7d937b8adec8b2f2be82213810dc086b0a12a35b90d748d6f06bb036fc0e2213c52bf232f68a99e0afa03fc01ca41d5c078003e001f441fb607ee07dd21db11f8ece7b4507814180f5887b4431e35bec0a484577451d0326d195c6d920a5087fe07ff03fe81cb60eb703c201f141f5607f207f7a1db91f7cce7b5245216700a60052a052d13a187ebc14a10ffc0ffe2b7d95dd8090c090e2bd303fe81cb60eb703c201f141f5607f207f7a1db9af1cce7b5245270b90b384ccd0495814a814b40a0f028303f5d0f5c87b645ab022ec9d0c85240a2f267540ccca72b46670110419f4e5520a508ffe2b7d9533c15fc07f8039483ab80f0007c003e883f6c38b8076c673da283c0a0c07ac43da28800997405242b82935b82d1414a10ffc0ffe07fd0396c1d6e078403e283eac0fe40fef43b7339ed49149c2e42ce014c00a540a5a07ebb3a1908500856048b902183ff03ff8aee20fef42d056fc87ff15beca99e0afa03e081fb838b84dee2a65a1678aeb08d6e46b78363c0d9206d006df8265daeb4091f047b211a109e86e420802841a8b3704016b7d95c20103ed6fb2b9c15d41123e4aba123e08f64364a1b291b2c8d974366235bc0d720d76035e035ec1bec0e1f06df01c080dc20e0e06d303878132e8957024915c5429e4100516ec863c6b7d8106808c809974cdc81b410da286d246d32124811360d6f035c835d80d78053c46fb038181c3e0dbe0381038380e1c571542e115c6419369a8a0a3d063c43230301c0c24186216ec863c6b7d82e6dae16051e4e320329c0c3085e618df063c6b7d8691a1f141005081256fb337956fb06f3273c437a521ac0b4123ba0ffc0fff03c2b533c73541992b7b43ff8ad8a1f4a125c0ffe07ffc53a83ff03ff8add00fee07f7a1fe41d5e078103e081f480fdc314528622287aa65c1ff8a99a54d32b3f15b14ad828a07053794445a22e247e2b6d3533c1fcd5b5a1ffe54e20733a287a62441ff8a99e1c2e47fd0396c1d6e078403c281f140f8c0fab03fd15b180edc850e2aed8794850f486b83ff03ffc0facd4cf1cef07fe07ff95ae81cd4073a073f01d06b3bc1ff8a99e0ffa072d83adc0f08078503e281f181f5607f207f301fe81fec567f6b4f81db990d6897f02750509510dc0d7a47df235ec1bf6486caca5052843ff021ac086c108543ca23ef91adc86ba6af821414141c0d6f06bb0297c0f6c87ae46f5037b80e22558c2ace23f5d0af40a862b421535e2bbc1ff809d009ce03ce34d683d25591ab3d41ff81ffe0ffb6a678e8783ff03ffcacec54cb0e8507fe2a6783fe81cb60eb703c201f141f5607f203b7321ad12fe04ea2888a70b9999a0401429421ff8aca68d6f036801c30132c8997463b218e93cfc8dfb46bd835e82068081f425514f903d7437d8a7c6852845bb21ff8141e050603d721ed999740c76431d231598e8c1ff8a9c4d4cf07fd03fec1cb60eb703c201e140f8a0fab03eb01fc80ff4052843ff158b8a1d091146af8214140f6c84710493215682bc892290afc057c0e17358391ade06c9047da23e9ac008bd70200a14a10ffc09170238811c0448087b642cc03f5d08cc046503d72207d0a080d7a6af8035ec0f288dfb90d9052843ff037d8122e560045eb921b04480a4826aeda28380f5cd58c02cc0fd7829421ff8153455f344bf9576d141c07ae6ac603f5d150c0598186226e383ff044503ce61e520c7887fe04bf9576c1f7cc6b44e17010d814ec0a6f0ff4a35bc1bec4173208d816e50b70b9794838a1b31194d44aa155c559945eb8c3490cc80d4f46ab2287c199c0cda0683034ac0cd817ee2ad3042140ffc55b92888a92298e800fd7431e278b4416e1fc3063b27ee50c54062806b78387ca7c4966f193707fe029b013a0139c079c43d2356a98e800fd76ac6154ed0f5c84710250144a43db41ff8491407e642da238f83ff035b91ade0dee0386031d9ab38c74007eba18a2a5241ff8491429540fcd07fe2ab601eb91434066403ff156301faed513442701660122e04544d910b7642330315caaf41085047da1b250d948d974366235bc0d7206bc06bd81bb80de20700070f557185bb235b91aee8d6f035e01bc01bfe070c06ef8d63d84808bc702fd22eaca17c1990143e55196a949554ca222857c05bb218f1123e08fa4364a36591ade0d76070f81be0124c0b6e45ad0326d149e21b40b37a1708f1e41ff8138e05360274027380f3887a44250014a10ffc09172a9da11a408e207b644af828fc130e8d06466701998645e97ee0300b62285bb22b3811f486c9436521b311ade06b906bd81c080e240e1e10ab241c50c504292463b22ea8607418f1109c108546b721ae91ade0d7606f701c44122e551a422b108f50b728cae263f0454a22307fe07eba2a18aa245111422a01661371c14a10ffc09c70274027380f3887a44250028bc7afa54e8020035398a9e805982a74849644fa827e9141c21021109c0666466b223ed199c0cd7045b81a381a36526a0800895f04c3a34191a0e8cce0334019980cdc4546020421660938c15e4a6b4922a0ffc471c03f3215ea9ad41ff81ffe0e6a039d039dc1cfc074103a123a1c0cca0a1fa997063c644e028e820de2dba0ffc0fff03ae2399913ae0affa223313c166ed111a9e4b4f84a7feb0d307ff95139138e0a6a029b0445113ae09cf0274827580e640734039c839d80e7c07400743038a81cdc8736664c8399da94a862805ad031d91c348e1b435c835d80e2406f82149218582dcd52690c788d6e435d235bc1aec070c0388831d91936862a2f13063c6a380326da9288afb05b526ad8200a2dd916d4548146b781bb884a6858102e1018a83c780c7669f1238694d6086b9020a815280de22c7e0a508fff0364837b80e180b6e5ac7818e918ec8b1a0737a31680c600a0e025001ce1147f4d8a0a5085ba45bb23ffc1c3e871146b7835d80d92070c037e059956b1e0c76462d14f891cde862a042704e44141c04a0051782e6d0e7885dc031881ce1147e39d229b12c3480b82860175c5052847ff9444515fe247e057b82bec0e640734039c839d81d0c0e2a039e31950a80c542b296ea293c0a480927039c34ac51ade0dee038602db96b1e0c764737a2c680a0852a90733a166a651c3ffc0a68540c69cb8399d0a50863c47ff9502c0b340e6f6651a315c6b1ecbe2428301c311c34873846b781ae41c3e0e262129a1bf819369c84535822558184e054a176f4c48a795052847ff825fca72e53e41ccf063c4323018a018ec870c46b78249a958c3ff81ffe07f8039481ca81d5c078003e001f441fb60e7f58a28d6c115f40afe2862319501f74897f0a1292f883cf607ac429423ff8a7c4076c45078166a73dc57cc200c17e021cc85f406fb21bf11ade0d7606f701c44a7ac3145a189063c69e7943a10b728a6a05ad05a5464dd4be098900c2e057f82bdca58123ba1ffe5303423914e58a222857925ed14be0a76085f805f79431149048aff123f0922915ee46c7439901cd00e720e760743038a8a58239ee1ffc0fff29d4839fda188886b0f3d914e87ff82bfc48fc248a457d82bdc0e640734039c839d81d0c0e2a073da1cf18ca8059829cb9493d2414994cf7443ffc138e1114589e0c51513ae09cf027481cc80e680739073b01cf80e800e860715039ed1cdc8736699314da515ee26ad45b514db1a6f40c76638d8e1b85bb218f10ca40c4f0653016e51bdc86f946b781af01bec0e0f05cda306c617c18f11936ced81c3f0fff073d34d150af20afb039e22a1a9ad423ed08f8c7194427011a408205129487cb234829422a680b3030c4092ca34ad0d2c86985ebea33380cd00cda0295029680ccc0d0e068b0353c0d1406860bf7458e831e29ab5a6568d6f0838a1244a66e08fa46cb21b311aec0d7b037c0387a993c21381ffe532b46b7835b82722073c448b82a180b303bd96445a6c8831e237b80e1843e64f8f85b9829423ffc17ae0c2e087322fbc4d5a8df6439e22d7c1ade0a8606f7016604dc6a9540427039e94e94857a1ed7a2a680a540a5a0507034ad0d2ca6764667019a01a7406b20675035181aaf15ce1ffe52fe44eb827589932399ea222d2f8297b217e0a188cc4891dd0ffe166e872a829423ffca5b8a47e124522bfc15f60af7039901cd00e720e760743038a80e788e7b4733b3265166c097f272fa14c00a540a5a274a9ee8a8a2d1b2829423ff81ffe07f8039483ab80f0007c003e883f6c1cfed0c466f5a1fa90ed8897f059b1397d141e050603d621ed19974063a463b218c00c630b160b31493e0c78d2a6449394aa5149e52b146b7837b80e180b6e45ad02c6819368c764b4c0711831e237d81c3e10e6064da2d680c50433216dd0a4f02481494423e54a10a51c52a146b781b268b5c10050ddc0df602c084398a5265256292d3094d11f6882e031502c7d7b4231da16b4062810a6a2c791aec1bcaa50c8d6f06fb0381820e290e602489171c23e41b24092211f208ca04660493149d816dc8dee437c235bc1aec0df6292d2386c21cc20be18ed0401456702d681634525a46b781b081b340dab036f036fc0e180887029e231d90a3c90e6430a817d00df88dfb4257035d81af604dc46d5035e839c6133a1bec4253487309ac0fcfc1b25a4a28d6f06fb11892129c1b252e3344ae0b4051330294218f11ffe0a1f290ca2f5c21cc861406fb237dd0df88d6f035c835d81b7e0dee071381c44a4468534048b89b8d20dc884e0ac489be90d2c86680337148a90a0a0a0e039c239bd390935a20c78a77d451d8326d16d40b6e448fa60e829423ffc0a78c659429201498109c07384737214152efd1950a320512b0200a2dd91ffe51a428e1a14d0a3f807384238823e908f8d194020a8207d108c51fe46b78363c0e180468431d231d90c621eaf2cf306d8036e25508294218f11ffe04f928f321c311c368d6f06bb0387c19368a3a10a6a28ec1cde9e2d5395a213809cc04a0138531525869414a116ec863c47ff818e918ec8c5a06538326d1c3e871046b781ae40e02070506d78385c18cc8a9a02ee017a40bcc06185348a26b8138c0e6e451f9471d109c1e2d3f7325df5c4322378111e8f6e08028fff22eca2138a36485240293012400e708e6e423e2977d082a05ec040fa20dc1534e21a0c78853c4b53236fd0dc286e246b7835d80d780df607030387c1c360e0f8b7b052847ff81414141c07384737a11c40a48047c68ca014f12d4c86e14318835d8858a9452147409e704f58e9462c6418f10c8c063c452794515a2ba8c5f065d032eca2fa8d76037b01be016dcc89c4f1e145d43f183aeb11f70b76456701bf01c360b9b463b22eb80c547e4e0dec06f8070702db90c30c89c4f1e145a818ec8b1a048f847c85bb21c311c348d6f035c81bb884a6a6b0437881604175c0baf02328b1f8200a59950c748d760386238690dec06f8038881c501ade06b9037f0727984a69071105ba309c16dca6b0644e21058105c062a176f053c46dfa1b810dc286e246b781ae41aec06bc06fb038181c3e0702070d8383ca24c0c7653489645833ca33d9199c066a0695819a40d5230d24df546680c790d7b2f41052842728257c4c342dd90c78853c4b5321b850dc48d76035e0386c1c1e0c7662ae8326d18be11e52c8b07fe07ff03ffc1fec8fee457f874185bb218f10ffc0ffe07ff943a10b9205ca05cb0193019340e57072d01d641d6c078207c303e9c1fbe0ff645c303fb90e828665024c842490e0a8d6f06b7037d8a1de0f2762a093a9476dcb80c65a20edb43ef330cd140e1c5a937f0ffe07ff914ec9f2050b42862342dca17ad0c1033294338a1b28eee07bb124083c643ffca1a850d143a81432c73bc3ffc0e9050cb1cd549022478a1d2a865c3bfc0fa049020f234edd2861923b98a820f1b278293c2e85cd30d285e41dc58a821d820802881a040d9240838e41ffa85d43ff80f033cd60f0b3c9e0ef449020f1d0b7645cb81732481c10050ffc0ffe07ff825fca0d48a7a03910391c1d3c0750077781ee41eec0f9f03e801f490fac87d803ec820581cee8665283693b700a508ecf672fa14c00a540a5a050781ea50bf050742843a1b450da486b906bb036180d8a06e1070713b404574265d129e0f2e648da2cf80b380f9647cdb41c528bc84280475019990cd28cce0335033e819ec091760e1084e043703e599236859c07cdb3a1a221c281c0a1c4e7b1d9f30d303ff03ffc9f424fa767da81cc81ccc0734073501ce40e740e76039f039f80e800742474303a1c1c5432d1039e33ee4a00ad0211329817e00802b254281d941050e0a8e0e46b7835d81b2c06d204cb2265d33cc841a22d10c36430d32a651ade0dbf06f74a5aa813235bc1bec0e1f092f210050e0c8e0e435c835d80d900d96036902659132e895704ab0207d084c08fa48b808f685bb21b400e0a099742ec0c3685bb218f11adc86b8435d235e91ade06b906bb035ec1b7e0dee038081c141c0e071106fd843bc63cc3829061b2186928b6326842e1018490cbc0cbe2547052847ff8399d9cbe8530029502968141e050602fc0787849960e6f439c33f09109c4ff2073d33a1a54e410059fb08c5604ab13f8d1ade30b94383238390d720d7606db81b040da40e1b9fbd040146bf81b401b6c070c0264a31bd108c09fe0437a10544f7d3f411ade07010382830d9616e4edb02da0b6f85bb237d81bfc30b945cda383912ec0c1b0318835d862c806c103690b2c4437cc9504412a200036821b491ade0d7606fb0383892f43ffc140e050e25c98e6785bb218f10ffc4fa842e6030f8187e0ebe05c3832381ff68a1e02fc4a40a7a349bb87ff01fe40f0207c103f707171ad843ff81ffe05390809b2ec41c3e871146b7835d81b0e06d0035d01bf00cc80eaf03c092e8c73fc10050ffc0fff059793ce59e8acf83440f038d80f0a8f0f0735219967a341ff89efc0ffb03eb019924ddc100516ec866527b7229fc0a800e4703a803dd80fa007d927b8937f47cb53dbc0b343b3e0a1d246e61a60fff27ae839980e740e7e07438cb440e78859a0733a14380bf01e1e13162503075e816e616ec863c67a3230f8187e0e5f075d83af80f0c0f8f07d781fd01fee0b8705c7032380c924f49076fb3d22040c143a3e852e4d140f24029e0b3c2a1ffc0fff03fc81ca81d5e078103e9039fd5c06076c66f70166a6f5c3ff89e3a4f34261a11a983c943ffc9e4e86652795a391c0ea00f7603e813c9073bc3ffc92040e6b438e4f2083ff03fec0fad221a9e408f1b62a093c44767d24081e564f059e2107fe07ff038d80e900eee077f81e050f0a87714332915040ec08a1f9237490203c881e300f1c874a05f7b8239968937d89bf2075203bd4df0855713bf50a200e9a03bb03df85a2849021e2f4ef6474f81de00f740f9e168a1240878d53bbd115e0e8e03a603aa85a2849020e93040145bb33ae90934093a049d812780e320748077703bf81dfe0f0602e293b5c0ee2c54103b02287c0b41246e0c788ace032a0c0f86b7c3e6a767a143810d604c84369235d80df0421a9bfe30da0a50876065c9a281c141e0ee742fc122910da286d2435c835d80dac0702037081be01c1c0c3659342147093ac26da9d688716071f8393c5a2849021c6f4e94248103ca81e4c077003c801e440f18074a275433a9c0b3523ba9d48847212122e028842952f8294323b997268a070298014a814b40a0f163183c7d615a8bd7022703c794dc6884e9d0d097f2747a3a3c1dd6077e5a294ae12743a3a6c1efe13ac03b332f59140f39f2090ab4520800847e45430ef651a5686964697a33380cd00cd7931d4b285a290b7643ff03ff81ffe4e6d42e5039681fec8fee43a0a199415fe32d1261d07de8200a1ff81ffc0fff18699397d081c0eaf43ae239990cca0aff1968934c43a9418f10ffc0ffe07ff938cd155c4d3103fb03fbd0f0207c103e901fb81cfe9c5c271aa15e415f40fc766f2028789bdc4da803da334f09974063a463b218c40c60062121628326d0f58862803f522a18117e4a195836a517911ae458a97868a776b6107fe07ff03ffc9c380fef43c081f481cfe8fba66f5a2bf810dc0539053b8404d232e0e1f4388a35bc1aec06d0035d01bf25d1c19900ffc0fff270b81f5a6fe43ffc9c184df626fc93841385c0afb0e790fff196881de89be01cf208028b7647ff829fc0a800f7603e8039dd1f2c8aff024c817e4167d1106159c3043088b05f988830742424c870ba4ddc3ffc1cfccdf10fb907fe07ff81f190e7487bc4e1732d1824c870b968a41ff81ffc0cc7973f07fe07ff03ffc1fde8e7f47dd22bf9acac10010b748a9a046d937509432b12e1c558f6bd150e05440543134e80b828408462f1e33823f216e918ee945e442b010a00ccc8ccf4334a33590cd88cce0334019a819ae0cda033a019d81a560d37067f01a080d2006a4067b035981a3606a106ab0b49899bc08ef4f19a160018bc062e1684017050c8a88c7454382d5c0c00048915bf047e42dd23ff80f68ccba269ca160815344d3c26b3a517910ac06664667a19a519ac8cce0334019a819ae0cfa067f81a381a5606b00352033d81a3606a11693027680b004d7c0242335e9150e0524024b049659adc05d105cf81eb1117413ca0b6208d70b29052847ff01490092c4d6e03d6222e80a3009df4278a129572b018960c788c571102831bd0a788630051d0c9b8200211f90b748c77431e23ff89432b12e1c5582a1c0a883daf42e0b34e81776040843332333d0cd28cd64f19a33380cd0066a066b8235c0cec06a4067b035980d422d2602422160008f488ba0593a1eb10b600c570322a31bd0c9d16220e22acd5440108da956d0ffe03f522a180b44ca1946f321bd1109c854a08fc852842dd21ff81ffe4ca307fd81d700f0a07c603eb03f980ff407426435a126409d4097f25eb215e449148a1e033213334999c884e0a2f22158085006664667a19a519ac8cce0334019a819ae0676067d033fc0d1c0d2b035101ac019fc0682034801a9019ec0d1b03508b49899ce859c07eba2a68150c4cde055d21ed913b44bf003d72245c090888bb05ab016250a480b9f031326754146c39580f392144266ea1ff815344cde07eba160097c42d070f5d0a86982b063c43ff01ed913b44cba031d231d90c62063021628326d0f5c862807eba2a1a5f85332a663d246990d8902d284b07fe02ce12d987ebc2dd90c7887fe265901ed99974063a463b218c40c604a194543108d47ebc1c310e1c8d6f035e035b81bec0da60a1291468200216e9153438ab046d928657b5eb01e054381510150c30df0cc321021177678ce1ffe06652619839981cd4073a073b839f80e800e87992f0fff22a08e6ba623a15e449148af72624225fc143c09d602fc131489916892e98634c844354a35590cd40cda067b019b1c52531ad0cd2866a067b0b49808f488b7187f03ffc9432a6d41e9b0150864740e7b4737a167018ae358f4386238691ade06b9037701bc4a17d319838a08d2b4667019e5c52410010b74b8a4433ca19e919ec8cce0334019a81a5606a403501314c0810854e055da2a1c150c4c3c0b83054494330676433c2333819ae0666069f8351c1a9e0d2f0a2f4c46a2a0a48284974bd68200216e90af41c50650ca2a1c0a880a8602e0a10210b0008da602d07fe07ff03ffc1fec8fee6619874187ff4ba4824c82bfe5eb43ffc109c145e442b010a00ccc8ccf4334a3359199c066803350335c0cec0cfa067f81a381a560cfe034101a4019ec0d1b169312f95150c4c07039c211f90a5085ba492ca236c11de88bf045d813b00908b95642d881480177727060c788fff027c8880013b44bf00737a88250da086d246d3235bc1aec06bc037081c388ae88534051d1094d19368c5603180c6f823f214a1746808bf0477a235c09089162428c01890094a277e1ffe0e7b42ce1ee89ac7a1c310e1c8d6f035e03698132ec929132d0ffe07ff81fd915fe1d020ffc0ffe07ff92f0d17ec072c03ad03c181f0e07d403f801fe91fee07f643a02275c0cca2d1422a08f2683ff03ff8973c8539053b0404d1c3e871146b7835d81b0e06d0035d01bf097624bad43e9219943eb41ff81ffc0ffb433287f987ff03ffc97428665039503abc0f020e7f65d1915043c945094380c44ae0ffc0ffe03320fef83ff03ff81ffe4b9307fd81f581fec0fef43a1321ad09d526ee1ffc0fff25a2915040f22078c03a501c701cd68f27078d844500f248f2b03b883ca80b344b6d450b8286c1e2c878a65bca517911b60917485f040058ea891210af40a9a1c559286511b6315a055fa1510603d244a3c3c1d2325b28c7541e3cac63078fa2a1a50cc14a1109c145e5631822b9089c06664667a19a51e3e887e044d83c79199c0668033502a18924e078942bd034ac1a6e0d1706b30496517ae359e03c42139060fc0adf44933bc884bf8275816ec863c47ff92b8496628b9702e6030f8187e0c96064b81cc41d7c0b87064703a1d143c4b0992010fff2592a1c801d360eee07bb01f100e748a1e09e2a36fd25a8c48a16ec8fff258fa1728172c0e5a95790fff258da39dd0b352c2261a6048507ff03ffc960e87814735228780bf048a4436821b491ade0d76070f81be01c1c43aa45978113a56ac11f90a508fff02cd12b5547ac0a1e02fc0b45064c216a41ad823a18514831d5473da213828bc86664667a19a519ac8cce0334019a819ae06760348033d81a362d262538818f1186c861a460f08b1d1954c9921ffc0fff039401d581dfe07d003f721fc41fd60e7e4e18a28798614c34c16ec863c47ff03ffc952e4ac145cb81730187c0c3f064b03af8170e0c8e03fca3a1d1fb48a1e02ce490085bb23ffc957085ca05cb03ad80e828a1e02fc49bf82fc0287a55acc07986fc3ff8955e875003e923e6d0b391fca090a0ffe07ff92aa00ff007811acc0e7fa54f2b3651df486d042ce035bc8fecc7d921a31244c2dcc3ffc5a280e7b42ce0245e434c37d81c3e43b208fc852847ff03ffc0b040a862526839981cd40e77073fa1d041d0c0e87073d2c984143c05f80f0f05a909432884e0a2f2c9500ccc8ccf4334a3359199c066803350335c0cec0690067b0346c5a4c4a604382a38391ade0d7606fb01b48228c0996439c2257811b608ef445f822ec09d80484429009f7861b2186994b48d6f06fb0387c92f42dd90c7886d003808265d641e85d8037e235d80e2232684302813608744121416ec863c450f017e0947e8b9702e6030f8187e0c9605c38323891fc31be16ec863c47ff128910f028f0702e28b3650da086d14369235bc0d720d76070f837ac0e0406e1037c03838186c861a5934218141936865e08520b6f85bb23ff8937e87d247d501f600b8807cc650d2213a50cd28607156ef6628bc842803332333d0cd28cd64667019a00cd40cd7033b033e80d1c0cfe034101a4019ec0d1b1693127300f6289da24f2a361d0d8886c54363236391ade06b906bb01af01af60e06038101c280da40e1b037101be40e10099644cba30d90c34896f193427388129e060503160c6f823f214a1115c887e24e8b2758132e893f04a781ea5117e306d44efa235c0a3012120da48d76037083838608630da08fc852847972245c746c12120a5088db0477a22fc117604ec083d2e5590b620520062f105dc096c27de16ec863c568a217f967741ff81ffe0ffa072d81cb81d6e075c03c201e140f8a07c607d581fc81fcc074264432b80c0edcc91c4597828780800847e429421ff80b380b3e07eba3ef9150c49834427011380fccbbd94695a1a591a5eb8ab4667019a019ae05300295029680ccc0679033f033ec0cf024b602422235c0b6208ee62b6acb28200a14a116ec87fe05671246892788d874362a45341ade0d7603db235b81bb40ddb06fb038580da40e1b02830236c0acc099744cb3255892c207e6481a0207d12ae0b9b45e7817a82bc410050a5087fe24a586799103e89560254812e00f5cc9410f390b76431e21ff80b6807e664a5867990b8405da0637a32ec633414a116ec87fe02540255c0954079c45cda1eb9097208bf051781e9160da0a3f645109262495235bc1adc491905b7a1005115c889702490207d083009974cdc81b450a7886b906f5c89c86f7415c84ab012a8cf34353d0d528d564667019a819b40676067b019b05a4c145e72970a1e048bc91185eba1c0837c21be51aec06bc036901b18895c287a0d94c37c20442dd90c7887fe07ff923b5172e05cc061f030fc170e0c8e07fda3a1d92000f2b62a091cf6381417e00c70870c470d2386d0e1c8d6f035c835d80d780d6e0381038381b4c142522b30fff0735b1506441d1c083b0c10051ffe48822445322f1102c0e774493018f10b708dee46f7a1be10df286fa46b781ae41aec06bc06bd838181c3e06c80381036581c360e0f06e3011380924053c6464217e00c34863a461b232e88f243c6d8a820ecf444d8247c08f88468428e027ac147426e04e7106388200a2dd91ffe092602dc237b90df09e1e46b7835d80934093b049f01c641d1c0778078303c381cd48efa436e01b4891480492914705f859b3044e044d8247c1dee8ee644ff922683ba418f1159c493e0a50877162a0814140ec0a7a3421b021380ef4857a05430166015340abb52efac5a4695c1ff81ffe078503eb487c83ff01e5190d647338e0507fe07ff816088fe4486903c281d09124c05b846f721be128100d6f06bb01db91adc0df6070d921ad284a04921091a2fb8e2bc1ff88a821e5216ec863c47ff921441cd41e1e0b5208a310b728b6a05ad11d0d19368d6f0388a1c141aec06fc0b32a43987592861a461b217988f2c100516ec863c63fba25fc8a82092602dc28a311bdc8def437ca1be98fb2849a049d024ec093c093e038c83a380eec0778077f03c180814076046b781ae40d780d7b05eb82fbc4f4686dc03770387c1c4c06d606df01b900de20e0f06e301de92746084e240322d6819368a4f048f810010a50a65544ff822dc08cc077442230113811360ee7428283bdd1dcc84e50b58228fc12be1315068324cac15340cce6ed7063c63fc0326d149e053c42c084e8116368466063381479197e8452061304dc83141b6a8493016e14518c7d942fc07718200a2dd90ffc0fff053d029fc0a80054105cd01c881d3c0eef07cf81f500fac87d8040b010300b880b8f073bb1f3c1e3685f80835237b90df086f946b7835d80d780e1f070d8383e3c9c21ad3d1c18f112fe4541238131cf81f2c906a46f7237bd0df086f9437d235bc0d720d76035e035ec0d9c06d406d70387c1c4c0d9b036b036f80de2070206cb0386c1c1e0dc6022701f310af427a3442711e4d17ae479a02c722c6d08cc0c670314012b819368a4f029e272790a3c8c26060f8114a11f418f18e860b5a064da293c8ef247920a79433a0c350a9a0200216e98eac8d06434331dcd199c0cda0333033781a9e06ac034c015797b5e8a8702a2016480b2205c15ca38102108408ae70bc505284507014140f5287b1431842408200216e91a0c86864667033680ccc0cde069f8351c1a9e069802c001579150e054402e0a10218eb426554233011181136226c094e87b18234811c4165c8c5e0f63474d031c232fd16340c1f023e23cf908e216b00f63063c465d018c00c32a33643d8a12f8135c16b004e30f3e831e241c5124e4fb2150c059877b3043621e907fe07ff91ccd0e620ebe07fda3a1d0cca05a009cb106a986981ff81ffe4728429c819940eb807c607f301d094ca24eba0ffc0fff144c11c890f8ca6ea0e7507fe07ff91c341ccc0742638a3c7f86cb235d80df0a55208028d7f0364810e1084411f20b400a1f0873298b11bec8d6f0364baf6a382054bd210a8d6e46b7837b80b400a1f235385b883ff0e4743ae41ff81ffe0ebf03b723b5c0ecc0ecf076f83b381dbc076503a203b681dac0e2f03a28399d1c5c06652363a2bfc155c3c7f45eb91b25109c46d2029422b3821cc8df646b7836fc1bd40dee048b91b4d140e0a0e028283b1d0ec88524029e228e8124c228c230b044e6e8b063c4597843991bec86fc42cc035bc1aec3d1b0ed541824597a6e3831e21ff81ffe46bc03b723b7c0ed08e67433282bec83c4e08e0ffc0fff235a01d091d0e073c433282bedfc841ff8385c46ae07fd83ef9086c54be0cca05a0050f89e8d210a843603f024cb8493a5fa83ff03ff81ffe07f607f7a1fe00ff20729039503ab81d5e078003e001f040fa207d207ed81fb81cfe876c44978331c0a508ffe1ac1a15e415fc0afa07dd23f1d8c8c8bd71869217b01a9e8d56450f8333819b40d2b033605fb88a9e467803d62283a337d1950210a467362d0a293e32ec18f18bb28a3a0833970d831e315448ca810852331916842f3e86c946b7837d81c0c0e1f8c714657232ca14d08cba46234891c63f8ba43188d1ade0df68c4b45d94527853c8370a35d81b2d188e0c788d6e435c21ae91af48d6f035c835d81af6070503860381c0e220dfb8ac545bb050f918450a68462123158247e31bc18f11adc0df607030387c8c4690e622e38c9b831e223e90d9286cc46b7835ec1bec0e1f070f0326d194e10e618ed45a14ba4235bc1adc0df62311a5c4121cc5e9608028ffe2cc5063c4842a35b90d7086ba46bd235bc0d720d7606bd81c140e180e070388837ec21cd158a16ec863c62fe11765149e053c4b53236fd0dc286e2465d035bc1aec06bc06fb05c211c360e0f087305915175c31da0a508ffe04270421511560d6e435c21ae91af4c57722cf035bc0d720d7606bd81ed10d920dab06df81c040e0a070c0703836a81bf60505029e31559099c10e622a2a1240136c8c76427b047c831e317011ade0df60703038581c3e10e6064db171c11f484900238814f12d4c8c664370a5954f9b436590d988d7606bd838381c3c45bc0c7506c906df915e047d4326d8aba31da1ffc0b2f050f85bfd0b3c0a9a0695a1a590d3087ea4667019a019b40a860333019e41a1c0d1606a7833ec0d1406860bf705fc98b341d872963063c465701918cc0435b91ade0dbf2245091f11ed052847ff0297c0a60052a052d014140f68c587428e03cd92962a67642d8c56b831e21b701c3e050143180c9b82002100508fcc57708428245c0908c57a445b8119060cc881f443fb6aa8292011c4acec124029e435b91ade0dbf0292053c863ba1120384a0aee4bf62305a2a74223808dc247a080084480e12876782fd8b3140204218040880135a0c748c7662ae8326d2f2c5e2616ec863c43290313c0c308b9b43071ce28873018e918ec9ce213488618859791530b72c2cbe2a6419150b5461f21ffc0bda02f61866829421398145ee74a088049d21ffc07ac4b72a5950b1bc14a11ffc0fff0239014208a72892e024b0e7f98698100108fc863c43ff03ff81ffe44fa42028101810ee043c043d838a90e320e3f03910393c0e528e57072da397c13ae0665057f8f03517ae451b4216107883925141d165e0b3e031b016700e489e1e072721138150c07255ed7a15e81a5686964667019a01a74069c1de53be885f7843990e488df642cd035bc1bdc05b854aa02d7c0e4abbe8483bbdaf83ff03ff81ffe44d003fb03fbd0ff007f9075701e000f0207c003e081f440fa40fdb03f7039fd628a44e042bc82bf815f40fba47e3a10b211943ff889a80ffe2269b13680b35136217ae0cc76b610ffe1c558f6bc089c3f1e08580fba466382fbdad8410050c7887fe07ff911b9168c0b4e02d403aa80eac077e077f83df81f3c07d003f801fc41fcc8fea07f5839f90cca0aff04eb870c51bdc8def437c21be51ade06b906bb01af01adc0df6036401b900de20dd6070d81b181c1e449a4427010b0115c87dc55eea221820a6447a440fa2cdc1134c1420a508b76623c111e80fb890e6030d230d9890807e9459b10f9c1f8c889e060d81e89173684e5030201e69576cba4b61a504015ac7911f9119e882f020a88ae8200a16392740bade6763142e0829b964859782cf80b3807dc43f4b0f9c79180fc66225022783d14100516ec87fe07ff910cd14f40a7f02a003a781dde07b907bb03e7c0fa80faa03eb21f600fb20e77433282bfc13ae44372228a2cbc167c059c07cb3113c7cdd1108888e3e5a87ce3c8c03e6222781e7cc2ae18970f4d8ec3c1668855c38ab1ed7811383e642fbc0ac286e946eb235bc1aec0e1f037c038380b72b23e726d084e021603e59167c43ce090c040145bb21ff81ffe4331424d024e8093c0e8e03bb01de01dfc0f06078381e151e1c0f0f02050205c0b8a05c807352c5000cca0aff21faa21380858359f43bd2333d0cd2866803350345c1a1e0b3e031e22b3817de43f65f3e8e75c0c348c36430410d187238c33a46f7237bd142e0d6f035c81dd11c2c070221f090d4d0c8c303e25c241aa87b28b2f18fa02cf80b38077a477d30f9c855c3c8c1e9b03bdd3b0e089e1dcd057a84670ace06f5037b816bc16e61476326e0a50863c44cf0181409980c9b460f90af8773418f1159c43d142cd016640ef48efa45f7c36e9c558c7d086e80efa5e460f4d8878843bd470fa35bc1bdc07051c9b05b985eb82fbc3b0e077a47732f6bc113c3bde876086f9435e0383c0c34c3b103bd30ab83b0e3daf07732184077bc2aba1c8416e50b708b5f21d4235bc0e0a0c365c8e061a823f214a183648a6b050d8285c1dce8774445f8236c08f086764667019e40cfc2d2621ca812110a40bb3e634437051c9b21dc9611426de0a50863c4567037b91bde86f8437ca35bc0d720d76035e01b940dc80dd6070781530186c861a42b0a1559183c0610064da3b990c0a04e50ec3b0a6c3b9418f1159c435045eb8c3480ef4b9d71f3e830d90c34c3461c8e30ce91bdc8def437c229ac142e0d6f035c835d80dca0e16036b01c081bac4353432303078181e855604db21148563c18f119368c66693143360773b0cd517de39d71f3e830d90c348bff21a2b023c70fc18f186748a1718ad01dd111b63eb10773256dc183e301f0ee5063c463b218e90c50435a84f6077a5ed78113877bc42e063b41ff81ffe4319445783a3c1d340e9f075581d681d6c075c43af03af81ccc8665057f8275c78fe8bef03a9210b00b34392e18ea8ea7829421ff81ffe424e039901cd00e720e76039f01d000e820742474303a1c0cca42c142160213c6b3e873c43332333d0cd28cd6457d833380cd0066a066b819d819f40cfe0348033d81a362d2605f782cf8781a8a6f04e7813a41cdc8736613123ffc0b323a340737a13b085b6166546bb01be052a805b942dc239e90b520b5f20bb905e4837418f11ffe0c5a215d81ce10c6206302162831d90e188e1b46b7835d81c0c0e1f037c038381936a95402dca195039c430be16ec863c431483159857d0a5517ae429a857104e5051f8257c4dfc14a1147e095f09f90fff21400f035138e0a6f04e7813a41cdc87366156a1669ace414a11ffe073c614d839ed84f63f481f3e839bd0e70863a4250028fc12be08db062d0261925ea13fa0b33049e1ffe0b2f18fa0c348167c1cf21ffe427a21488e6f85ad0656a14010a15167c0fff05f7909ec781a8e7b44e38273c09d2059985070fff2127873c873721cd9807ad2f21ffe0579057d8922984641cf217defcd20a508fff212b01cf115f60b3e05f78f03514de09cf0274839b90e6ca6d30a7fa8ec01a0c8d07536d033380cd00d1f067d909681cf6be7d1fa4018e90e708c5a051f8257cd45c22fc7284b6264220b93a8557109410af508ca0c788e1f0b488c9b9245016698a3c1ff8846285790e17291f849148aff021603fe81d6e078403e283eac0ff508ca14360c570c7104ce09b90c7743ff013a0139c07a443ce2d2807286d88a0c50062a615f0b367259059a7243066405bb218f10ffc3e1e20fd907d5165e4220461f030fc192c0b8e032483fed0fc089d7802d07fe210c83ef90fbc41515bf22f48031e41ff8842a8ff645f7c15183ff105f882a2059907ebb0831285c8d6e60ff86baa105229be1025046c0b7085b958fcb064c1adf065a0802c08e46b7835b881e0c7e61ade0d7606f701c4591f418f10ffc078203c221e1883c81de616ec863c43ff10541109c084f20f5230f8187e0ffb600c87e0831e21ff883b2875143ac83add13ae415142f8900851bec8df74e27211381ade06b9059bc15b83ff105b48318416b03ff1061882a20fab03f903ef96b3e86664667a19a5199c06680335019d819f40cfe067b0b498080287fe20d3902391ade0d6e070f906e9836f03ca823605b860d905b983ff0286c142e07ae590f07b6831e306bd0c8c41c60c788c9b4653032ac124e0c76429e2566870dc11f90ffc0a6f0274027388236079c43d2216e10b728b5f02d49064c832c8d6f18fc8a5520bec2dd90dd2070c8223063c46fb21bf11ade0d76038601c4592c41ff81f0c07c547bba275c389d00860ffc418107df21f78389c439a0ffc417007fb0713a0b9c1f991faec17702422c13c1176e5520a508521046b8112048f42dd917cc05f6173709d70e27100a6010c1ff882d08ff643ef2275e014c1ff8167c0fbe44eb905450b3806360873278781bec8d6f04930124914cc37b80e0a0e0704930226c16de908d4323019500c24186613af02020ffc407845eb9042d138e0a6f02740273813ae079c43d223fe81ff60eb703e283eac0fe407fa07fb03ef9167c063c43ff1046c0b7085b9609383f5d7cfa31f945ad031d90c748d6f02c6032ec0dd20c9b42b221c45217250ba0800bc8c18d10f4d8823c0408445f015180942c58a0b7488da0258409785bb237b90df08d6f06bb035b81bec0dd6070d850b8158e8564463b218e90bb205e8173707fe203e0c1d081120ffb03e283eac0fe407fa07fb03ef9167c40940200a1ff863e840b40a17102391ade06d406d701b941c3e40ee07ebac8f9811a40cf103f04004200a2dd90ffc3c8c1e9b01021106e08da040fac070819e29542068811e1813a88bf04af012c809603e8e43d721ed90f48b520452381559179c3f84357906764872c0c78200a1be10df28d76035e037580d8c33b10ac905ba43ff016e10b72a95405af816a40fcc855202cb216511776393c45cf01744173e054517eb222ec2c4c10010ffc0d6e435d235bc1aec0dee038601c4452a8323e03f323f5d79183d360204223680aa43e8e204ea19d9199c0cde6043052842dd211e108f288bb02988bb39130c85d15e9f04100200a225c103e8d6e46b7837b8835410050df08d7606eb10c585bb218f181008c3e061f83258171c0649200b07e09e3fa1f7965ecc028285d07fe03ac83add1d76f1fe7f1c89d7203921d450eb20ebb7f21406d47d383ebc0f948bef78ad4069461b81ff07f203efe080084016006100bc1eee0fb707dd81f800fbc3869601da1024807e04084333219a5199c066a0873219d819ec0df646fd29b505a4c105946b781af07a6c047a46e381bc00e0a0ddf07db222dc117413a302c081670163e8c570f55403d02260f3f936989b7187bc100580688410040fa35e91af60dfb21cd040042042f4d862b42c631f6d40202014050b880524021459f1c4e85f7b2f686b7235e91ade0d7b0382837ec2124105378ff0b76431e230f8187e0c9605c70192600b42fbc167c1d5f18dd0bef059f031b90e188e1b46b7835d81c1c061a42271097841b8ffac800cc00447c783fddfeec3ddc1f76ff767ff4844e022303de90aa408da044d83ced2a5c84b026c33fdd45fb0f1fd20a68df6437e235bc1aec0dee03888c8f81facbc8c0a970226c7a3c11f918ee85a402d2811380fc48552046d0165111360d4743d0a33381a0c54ba16ec863c5fe422578096004b21fe5230f8187e062003f023dbd0f4c8a4705f78285c18de85005372070c9fcb0226c79fcfee40fc007de18ea81f690aa408da02230108119bc8cdf4667019a00cec067a600f3fb646832e2a4342c14a1098c84c54273014c414ac3fa842360c03408f28676466701a301a3ef8b208028b76431e2fe59187c0c3f079d23dbd167c0a1705f7818e50e188e1b46b7835d81adc06c57f1f3f9047b5a285c49960bef0a1732f685f7bc7f8a17244783ff03fe81ff60eb703e283eac0fe407fa07fb0fe087df414700a12f8ea16ec8b3e1fbe22f980bec1c4e17370400429421ff863e83ec31f99a235c11b607b6450b8fd201faebc8c1e9b0c9047e7e9d871f13810210f48841002a30291c7dee05b942d48fd280f5cbf5b023d214b80a6227347e1b05ba463ba19d919dc8cce0334019e40d020d4603588422d12dc8589443f82ddc0c4c865060b314a904a330f685bb218f17cfa0c76431d218a00c5406300318b0af8200214a179183d3602632131508108531052d8104460b2b8d27cfad63e0800852843ff0c0787dc086764677219e14da60cce03340335c0f488666033c81a040d180d1f06a381ac81a3c0d57034282738081084101f7b816e116be3f0c1f648fb50098c87ae43db2afa409cc0a471f1d879c8294216e97df405c144b721290131c8a5b1f7f2117813be89e644fb01891936c1ff80f5c84ec050dbef382dd217800bc2165a08028dee46b7835b8b4d411f90b748c7743ff025980b828a8e02520f33c0908b956462d018b80c7486455f3e818001fae86220ba904004294211e508f0a6d40298824ac5a4c9021433ca1048199ce5220a508676433c2333819ae068c068f81a1409d804c6452b09f782002c53008108946022f08c58262c10010ffc0402046d0c0787cf00fd742c00f9f46b1e07ae58a60fac40f4889ce1f4a0fa387d5e1eda4da626da600f05ba5f51a31780b8289470262a34190d0a8cce066b819e40cf0b6660a50be99433b219e1199c0cd7068f81a1409fc8a56098d313616cca2cad0cf486680d490b76450b8291c18ec863a43153e8082dd22dd90ffc04b002590259c0f4887b642e0a285c148e05ce063b218e90c6006310f578b9b83862386d1ade0d76037c31f9829421ff87918152e03d2227387cc80479423c214c45a4c88bf02632b2980f5c84b203ce2286c0a3830200f6d07fe033b233b9199c066803460347c1a8e06ac0359034787c9484b21ca3a1ed913b418a5050b8291c0f38be3a4517014700f5c88bf04a389df829421ff8098c84c542730295814b6079c5f1601ed913b40a1705238f8dc0f5c851c029e2c0e55fb036fe0b748c77581ba251c188e05c14322a2a9818b60596465b85e282dd227dd09fc84ec462f135783ff0271c09d009ce04c7213190f3887a44258b31483ff02ab808583e0942740273813ae0ffa075b81e100f8a0fab03f901fe80f3887a442cd0d6704da623b0136d38a48200216e90ffc3df7449b024dc0f04078443c30f1fd17ae04c54343233680d30059a1ed78c75477b410010b74bd165eeb229ec0a7c0a7e03a701ee00f9c0fa707d78f15917ae059a055f234ad0d2c8d2f4667019a019ae0679069d01a700cf02d26023d2f76463aa3e5e08fc857a14eb3c46863baf731186e0641032103ae80ff83c7f45eb81669dd1431dd7b7e8bf606430321c0eb00ff71e3fa2f5c0b3438ab1ed78c7543f24100108fcbdae422c011640eb20ebb1e3fa2f5c0b340478433c2335c1a5e31d50753215e94abcf65d17ae30d246a7a1aa51aac8cce0335033680cec0cf6033601669ed0442c470d411f90a50a6d41ecca23fc0900092b62491095082e395b8200af5411f0c0f8f1e3fa16687aee3d7b42080151021ccb1d506fda3de91af6057a092caf43c1af41b70034c2207d19b406860ec38113079dc14a109cca092080084085e878c7547bd410010a508402046d02a7c21ccb1d506fb23de91ade057a0a31a36fc1a568d2f434c2333819ae0cda066f019e00d0c0446089ea54b826800420429883ced1ebeb94744c729c28142e0a4704a381e590a78851c1e9f047e463baf50d0b4805a502d303f7c0fe80482063f81668706a31d50fc53d3445978c51d625c38ab02ce03f69150c3c8c092c83f3d7a6c1d877a43066658a536fd9e92a15107a52044e1e96a3f3d0b34eea60c78bc7f58a3af481bf2442491c1e86bc037c906a82cd0f464628e844e1f9f089e0f4d10e646fb21bf11ade0d7606f701c4591e410010af430c02d2d07fe07fd03adc0f8a0fab03f901fe9e87415e8ac4cf2e90b34359c02002f38109803c984667019d819fe0d2b069b8f3a44f94857a1e7e220fc627044f60800847e42dd210210cd2866c43350336819ec069a06ab0b4980aca0479423d2235c647428141e4e90218200216e90a880412025202af908f485e119152d268200216e90ffc3cce42010151071561259055f21f990bc23cd118750c3d92032c3de0ffc095f791b087f597304005e6421078107e300d180f31218200214a10ffc04084333233380cec0d0604c7213940f48a6d41a51822783f34f2290b343c984667019d819fe0d06069b8d6700800847e4294216e9098c84e60298811e90824113d0204219a50cd40cf6034d09b5069460484591d015940914048904a722a1c174c2b7a0ccc067906a78b49861a407fe1c558c491260826d303f3222783d2434195b1ce54a0b3431f41869013151a0c868546670335c0ccc0679033c312587ff8f158781a8718038d01d181d1e0eea077d81cd10932382303bcaf1b878d68b2f02cd3c5882942142070ca3afe08fcbc5742d003afd085831d5077b216700ef88a861deca34ad1a5e8cce066b819e40cf02d26136a36f58a0c8ebf9cec106a8200216e91ffe0a7b029f029f80e420e4603a703a7c0f7007ce073b2126470463c430f95048442448122856d411f978223c2b1e16a16800b380ece47cd210b063aa0f9742bd0ef651a568d2f46670335c0cf20d3a033c0b49853acdbd673b03949784f05284503814205c043b3a08fcbc0e42160c7541f2e857a055da34ad0d2c8d2f4667019a019ae0679069d01a700cf02d2614eb02b6908f4848909090b2f02cd0506476744fac7674100108fc8fff1de12101010ec0877021e021ec120c0e2a438b039581cbc04991c1181c9177ce3bf442cd0efd1085839d802dc22d7ddf9c4fac717411380e4a857a054d0efa11a748d3b4667019a01a5606a8723d057a20eb0b2f1de2816801c5c842c02ce03939150c3bd858692353d199c0d2b14aaa15e965d4ef1d70a4044e0392a15e8153412594695a1a59199c0668069d01a7015d48ada45af816a45b7c14a1628c38ea0a50850802d00e2e863ba3ffc773c8641032101cc01d74075e07432126470460fbf5dd422cbc60e83bb15704bbb09dd78168076f410b063aa059c07e721fb1150c38ab24b305285dcfa14200858059a183a0c7541f9c857a716714191dbd052847ff8e56c0e640e66039c81cf80e800e2b1dc4a281c0a100e67424c016802d481e1e1316250300b72baf1752b0fff1d7501cd97052385204970edf1165e0b3e07ff81cf1470c842c6e170fff0a06016e50b70baf70733aedc176e6059a0e790fff02cc8ec9073dcec4914d63b13429423ffc14360a1718b5839bd0e70bb24073da22fc767808db1dad2d67d0ccca42f4667024a80cece8c20800847e429422dd90c78b15a023c219d9199c0679048b81211726c8518182ca1c151c1c887f06b7835d8081086e50838a37581c360837065302b1d18dc85e80aad084e18ad0236c08f086764667019e408008401423f214a1122e04845c9b2dc140a300706582ca1ae410fe06d602042df74106e207e16ecb9d718fcac8f9186c861a46b781c450c0806e90386035d80df80b9b45e7017982d3215861ffeec3e1ffe3b0c1d8681cf10858ebee72caea5a109c3afb4b520ea5516ecb9d718fcac8f9186c861a46b781c450c08070c06bb018e90df843521ffe073c58ea8e4b473d4287c0922265b11f50fff050f8eb2d16b410714248835bc08f8870c058d0c7682942267809cc3a7f424a014b875908b2f75b30fff0233039bd122ed88a08028b76456702ebc105c2a5e1ffe39d802dca16e1759e0e6742cc839ed0b343a840e790fff050f85a9075920e7b5d363a2685ad3a0387ff8ea00281839d802dca16e1754c073c5d150c6e51a9e86a946ab233380cd40cda066d833d80cd82d260733a287c3fce96a41d53839ed16b41071448b81244124e0d6f1307106e82c13a9587ff8ea041ccead26433ca33d9199c066a033b034180d1c06691acf8ea101cf6ba8e0b52018f1726c87054493835bc0a788cab20e30fff050d8285c1cde87384250022fc130c89df427d047885bb218f1159ce69e26fee8821ffee9e61ffe3a1f073dae9d1165e092e02d002cf81cce873c5d1531ba849705030748c3a6a5d1323ffc74d805991ccf0fff09bfba2487ff8e9401cceba64050f8e760ff3c4dfc63728d4f4354a33380cd439d8050f833e819ec05b942dc216a4122e04910837211f1088208b772a90d6f2baf31a2023f2daa50cec8cce749106a95806a19a9bf2c19e4122e12120a50884e1d130e8a97456b59f4427819990cd28cce0335033e819ec09171827841b91176051960cd05284517822fc5a12c1c21ffe0a1b050b839bd643c1ce21ffee8861ffe073c58dca42a8bf743ffc744605980e790fff02cc8399d143ec82a1ffe39b84597824b828183a1544270e5940e78842c74210fff1d078e5940e78859a1cbd8e6787ff8e7f80e78859a07ff8399d143e39d802dca16e116b4168a0838a35bc614a06de04939a1987ff8e75c186c8bff1cb8ae7090a508b7647ff82b3814360a170737a1ce109400a2f1aff0e76063f285b959038c8f91ade0b5a038821ba40e0208db0607a245c0d72047642e101520647486e602b0a20dc2ab4c77dc03c1c151c1e8d6f035e01be58fcc10011a9e86a946ab233380cd40cda068301a241a1e066c04c32257c0964099a181d84088f0f05a904518b1f942dca249c1ade0b5a029e2c294d5fc167072f0092e05bb218f11ffe0ace0a060e6486372b9655cca0399d63aa380702dca16e163f28b5a06b781c040e0a070c061b218694d220c0f5c8e2197818dc8c7642e101c41142e06b9070b8c66850f8932c9c8c11f90a508d4f4354a33380cd40cfa067b0e5f5143e1e1e1146216e5122e049102d48121108f885190220822dc48b43ffc63e8399e143e228c424888fa87ff8213872e0892e1cb281cf10ab8dcd226fe399e1ffe084e1cb4a2cdc1674073c42160e6787ff824b872ca297b0e79324a46f721be10df28d6f06bb01af01bec0dd60707b236824c8c34c090ae46608820b57122d0528429009fa82942146448b434190d0a8cce066b819980cf20678023d222edb78416a42dcc34184c7410010b74866606a7abde830106458294253fd09400a2f068325278683c16e90ffcc0960a50ad261b1321461833418f1159c0c36430d2195072388b5e5b7f0e1f8216015e9c90c2a18724a85ec05ed0c3492fd8854e619f15890fbc2158135cedbce63e838ab054d0c34855fc9ba83a2c18f10b72907f0b7105285c118e435165e3912428401669c34ce44127d61d12283239094503ae0a9c800e404720c26ea03b283b681dacdffa0a508a0705070b808614e3b1e4dd41d120800847e4294216e908e405081c34a10b063aa38e9422c011640eb00ea6423c215e80cec867846670335c1a9e0d2f1869158282dd231dd71468bf702fe02fe8190c0c8703f2215e80a50b8b4079bae3111bdc86f94f0f235bc0d780a1b050b837d81c3e0e0f07ad23da9186c861a5b8ea28bc28b6059c07a3a3f59147e08db045fb2289c5603f59150c31a21c5d82b6d5a08854e1c558abb869ba1a71199c06680333019e419dcdbc270a4e2c6153438ab157f0a9a1c5582aed150c0fd642ce106a8695a34bd199c0cd70333019e40cf02d266dab047e463bae1910a2205120513018f81ef4857a1c42ae14820d4b89058692353d0b380cce03df234adc00456244df48d2b434c2333819b40d4f03430761c11363cee6ea010020800852843cb2b2dd09cc30d242f602f681a9e8d564667033680d12068e0358019b06076040842a705fb1150c07be43128e1a81e9e8a1b0f0f30a5825004f087bb81d441f6e0fbb6ffd05a02833047e463badff9168e05a402d28169809000482063d831fc70ae26ea1dad384d42cd03edd606805990fd10dee437ca35bc0d780e0f6b3707fe07ff8e09d133c359e44270e0a4285c0fb758ea81f890af4245f586922f681a9e8cce0338834dc1abc0c0602b6215b90a88110a0af4245f58692353d0d508d564667019a019b40d2b0352019b1c01435b96290dd120a50879942730e0696b66b0340a17235b91ade0dea06f701c146e4830da1f6eab0242160c3491a9e86a84354a3559199c066803350336863aa0d2b0352033d80cd8105642bd3802837ca1af01c1e0c365b8e861a82002a27d67842a68150c2aee6ec8870543832383d0e108d6f035c81af01af60d6e036701b941bec0dfe036b037ac0dfc0712037101be41b1c377b4239011386fc441aa19ecd6da0b3405991f6d0b2f1bd222138285c37dc6f9537cc0803059c1bea22dac20e289270302828ec685214f20802863c456702dbd16bc8cab032a09ac1082804161377359d023f214a10b7487da4797ac7d009cc36d05b4fa18040c0405c142ce02ee817760fb658d10decc0908a6d4446b8bd3d736c14a118ee8679433d219f1199c0668066d019d80d6c0d671b54a191514cc0a5743eb040142942d6786b6608ae42230245c112e092602490226c33788b6f4208010600832377c0797a3cfd09cc0b76431e22b380b380aaa07db22d7969200cab032a032980a788bb706350285c173687b244bd02f590c10d22a0858d6766ee6359e1ad98113820d48b2f0a978dd9c3b4c2138210a142e03b4211380ed2857a1bb4906a866f04a7420442cbc122edd1a0a50876242733737861b2186917fe06081375014a16e5a0917022701da56ea4359e1ad981d8909cc37534597b7379b8d106a84270dd31b8fcc34917b40d56587117ec85978dcf96e88142e03b4215e86e6025ea4bed06ba46bd235d81af6071106fdb591829421d8909cc37374a1722cdc6e4e35ba0ed0857a1b98291f82f602f680ab40ab72fd905ec05ed0615541a4da79109c37224a17235b960680d6f06f5037b80c788ace673d370c45978dc786e3a41aa63bea5521bdcb71a46b7b59b86f7237bd0df08d6f035c835d81bec0e06070f81c081c36145b1348873886374dc296b38c51e6dbe36e80835237b96de8787a0c788ace02dca16e10ca80b5e4838a35bc6f5411f90ccc86694667019a80cec0cf6169307c282424d839b75410010a50892a6dd90400423f2b4980908847a5418acb286b78d66c797c14a116ec863c4273013941e5e8f3f430281811b6bcdb401e5eb59b4302835bc1bd40dee1b6a367c860f81839857cc7d820042b380b040b5e04930b6f82002100508fc852842730da7d0b380fb658d10c7540fb4b6a80242219e50cf48cf6467ba33380cd0066a066b819d80d120cdf033481a206d52852e0223010846b3284100204223680aa404204260812c09c2420dc2044b8d023cc16e911ae26d457672bd3d16ee04a205cf817417eb4c595af9414a16b3c044e1ad98d8fd0858084f02150d67d0fb48f2f43332333d0cd28cd64273033380cd0066a066b833e80d120d27069b8345c0d480cf60687835980d422d261b310d9d1122ed9ee0b383eda08fc85285827812110a32059c110e8fb6823f214a1122e304f02422d9510a3208e70245022ec09ac8580025102a3c15bc8adf42b8815c82ca414a1165e08eb1b2a2b829142e0a1b03d921ea909400a2f04d3a26690890d22a08fc8528463bac13c0908851904d521359122c899a598a216a416ae04de02ee016e50c8a8dee4657035bc1c0c184a6c248b2f1b1d81668797c14a109cc059a048b811f90a50ae0a450b8286c0f6487aa4250028bc6bfc35c14667019e45a4c0484445d0236c23b411f95a4c0484446b0476823f214a109400a2f0a7fa56dd1a0c8d0751d809b68199c06680242234380d140441388f359d029423cbd09ccd7c20a508a17050d81ec90f5484a005178d7f85b328679467ba333819ae0d06034481a21afac19d919dc86784667019a019ae0d0e034501a14134e898644af899a95f389b51ade411f90c7889171ade2d7490b380fb658d10c5a00908889b0f0f024980cf48f3f45b7a19a0088c0492048f8225c0ca8108d4853a345c69140d6f060d032e859161eca08fc852857052285c143607b243d521280145e35c14667019e40908ad994220833b924c2cc561a0c068904c3213590964c13e08fcabe71654a128459541325131d047e58d10c79d867c10056604840967ad07fe07ff03ffc0fec0fee07f7a1fe00e52072a075703abc0f0007c003e883f6c1cfe84966b312e0c08013297663d277d58fa30d286fb0387dac8cc224200c3ff86b262d140f250ffe19688fba84bf8225dac6c30d96438186a14360c5718ed052847ff0d619140e05081a4b04eb83b643ff86b02076c450f8d2449d7410010802847e429423ff86a020917022703f1d6aa4842c0427810a81f74840859cd219990cd2b2970667019a81e6c8689067b01398609e04845a8c814646a08b52006b7837d81c3e33b805bb23ff8186c861a45ff81359662a331443d62177017368a1b21b70401429423ff869460fba59cd2ca5c1e6c84e61a8c8d4111ade06ee06fb016046a628b2f02cc84c710fd486ea46eb215240d720d76037881c080d8a0e0e0457230d9105e2691163f0401429423ff869460fba59cd21040652e0f3642730d4646a088d6f1a900cee00c3486086a310401470da1c391aec06bc03628375d9d94d03da42410010a508ffe06fb0387c28b60f46492f2285c62b40a1b03da210210f58895f051f8223c09400986487d04e18200a361c0dd2ceca1ffc084e022703f1d122e052847ff0d2d869460fba4a17235b90d7086ba46bd235bc0d720d7606bd81c040e0a070c06dd01c441bf60c36430d2516c17fe321c1348818201e8c8f364272811180924091f1a6ca2cbc6374100108fc8ffe06372d30d0804044002508b34c09088679433d233380cd00d0603448345c130cb3151a4502578692e1eb21ffc125e459d8285c0fd487b45a48348a820028ec0594c2be702042b49889e43ff81f8eb4a307dd250b91adc86b8435d235e91ade06b906bb035ec0e0a0e070388837ec0c34945b39c5059a18970c3491f841ac91acc8cce0335034180cd206a918691d8783140c6e9a4587b4829423ff8140e050803b62932c842c11f91a2eb4894334022ed9184142428144be0294410011a2eb04243340213c87dc100516ec89261a2b235bc0d840d8706db01b781b7e06e9038081c14209810c8045721591186c861a443f020bc165e0bff05e702bbc65a88492044d8247c0dcc8dce46e7a1ba10d720d76035e035ec0db207100382036ec1b3e1ce204bd8d094239a14f208028b76431e22b380db006dc03728387c1c4c341304572113810fc041902490247c0aac85c205e7017a80bd0061a465f81c191c1c8e0f464da1ae41aec06bc06c3037ac0e04071206eb0386c0dc40b5b02b222cbc6850342a029e2329c637c29ac18d6195a17fe1c64029e2281c14360ffe04ed81eb1140c331543da21a250d1485a10667019a00ed886791832a33b8109eb66616ec8d8e58ed035eda0342dd90a92340546c3a363963b40d6f06bd81b940e104b5a080288ae44178249867f60c364707235d81bac0b3b0ac90b7645670cf991ade06f006f501c040e0a2691030d22f3815de0556437321ae41bbc0df702c082e6d0b208c070b5d0b76431e21b940ddc0e1f0713011380aac8581024902f380bd0061a465f81c19216c326e16ecb3bb59e2830d90c348bce02430c0d00c788ace0577824980aac86e546b7837a81bdcce7608028e0e4384235d81af60dd606c7022b908320b3e0ac9040159d8030d91c1c870846bb035ec1bac0d8e0563210644574ce70675486c546bb03758167c2b1e0802863c4567022b908320ac64375237590d720d7606f581be0124c326916df0b3708790ac78200a18f11ffc331d4513814500a2a0516071f81d301dd607ba03e0a3e1c0f90064a03c62cd0d66f68b37194a8207d66f80ac746eb235d81c1c061a4223018219b741094200ccd200c3486080200a111866dc081f46b7235bc0dd210c8190322bbc868c10010802852842dd220dc084a089a02260211c0848320643cf235bc09ca06dc07030184939c405dc050301ec10a0a095f051f813851a2c8d174667019a01a0c0ccf0354010210b8284a404c3210a8167ca0ae080287055994235bc1adc4d1608028b764567030d90e0a8706470721c211ade06b906bb035ec1adc0d86036b01b901bac0d8e040fa22b9084a04454563a2b19136e8b3705db054c85bb22b380e0c8e0e435c835d80dc80dd6056322ebc2a64734998c410056630870546b7835b88b1c30d90c348897662114650a51040042dd21288094242b208028ace040fa35b90d748d7a46b7835d81af606c206c381c441bf63296115d040145bb2225c103e8d6e435c2c7981ade06b903828c8190dcc4b5a08028b7647ff02b381d6c0b8602e303fb9212484990382a1c191c1c8e0f4384211381ade06b906bb01af01af60d6e037281b901bac06f906c7022b920d48b37196a0207d0a980425158d04014204810659474100516ec863c47ff03ffc0bf232b445cb017f81d6c05c607f721d0521248499043701c151c1cacee46b7835d80a140d6e036701b48380004ca42120226c4bf418f11ffc0fff19530ca79144e0514074d83bb80f82873a424c821b8143c4b2a1ffc0fff077f81fb91cfc849904370c868e18c3ff81ffe328d075781e041cfe84965a2930562a51321c088b0d6e46bd235bc1af606e90382837ed91b415585634100516ec8fff1937224e81276081702e4039a90932086e026521b410da286d246d3a35bc0d720d7606bd81b941c3e06e4036281be01c1c06ec191f022b90c3490c45771048564d905801655092e19302c9858fe419505af418f1159c0c0f4e32019500a78892716df0a1e4997063c590d02cf8143c214402dca16e164a80c76431d232981976326e0e188e1b4387235bc1aec06bc06fb038381b4c320f186d0b3718fca35bc0dd20705061b2186928b0a2c4647d08e60473822ed71a418f1166e05b9484385b88200211f91174045e20370c364a2c061a8200219981a3e12c70811067a090905ba468f8353c0b828c5e643f0cf6489485c1823f2c16808f0b1a00242219d95a4c05b102242cb584b504fe845f8236c477c2dd925f818f21bdc86f8437ca35bc1aec06bc06fb01b481c1e0c36450f02dd9132c89975656817605cdc2cfc2818135411f50b3752a90b7645670371c0dd20705056322b1d186c8baf059b854c8200a21a80860207e166e05b9497185b8823cac3dcea6c10011a9e86a946ab2c035199c066a066d023680cec0cf603360c3dc204411a8242435b90d748d7a46b7835d81af607055bb50dee437ca35bc0d780e0f61730d8746c7235bc1af6070861730401545b010f8090ac7420c622e6e0a508fff022701cc80e680739073b01cf80e800e8618c501cd9636c0e6b42730c6f517ae0bef1589316587ff8c5ac0e78b12e07ff81cf162d4a47e1ffe0a1e02fc05a9051480e7b58d10c6b10b68319416df053c451f03ffc122e05260292041b91cdc8738446db1a082942146582d410010cf28cf64667019a80cec0669023c222fc117c3091425a0408831e22b380a680cab128fa2d791ade0deb585ca1ae438343ffc62d6073c58a3a2f5c616e87054383235bc0d7206d406c301b581bd6312e18b5039ad143c28a4031e22b380b68045105b7a133816bc8a3b032a026dd137484a8110f0b3e52a9307461a5128261a50a1718032236c3d94af9d628c25dc0aa82f5a08800827466da19b9199c0668033c833b987bc11f90ccc86694667019a80cec0cf6136a0b4980908847a423ca22e811b6afa60ccca42f4667019d936a435bc382c245d419413994bdc1ff81ffc0fff07f7a275c73fc1ff81ffe078544eb8e6a83ff03ffc1c5689d70e5d2d2649aab1098200214a1107c083f023ca14c45a4c9324098d0d4f4354a3559199c066a066d019d819ec066c16930100161ee928a284a4b2608fc85ba47ff8c3006212113d433b219e14da60cce066b8337819cc0d47069782af9150e0a8602e0a160012ce289f42102123844b414a10b7485311693219e5199c0d06069581319157c8967270106664334a33380cd40676067b0b49889ecc38023f411f961d42caa136a012110cf2867a536d033380cd00d06034130e3833b219e14da60cce066b81a040d0a096e098b0cda02a2107296552818854382a18330cb06042c003338602c86760352244f50cd0067a5a4d043e080305ba42f602f682e0c10011a9e86a946ab233380cd40cda033b033d80cd82d26596705ec05ed17ec86f72b38c37c415e82b12057a0e7928fc11a5e9aa150630df6070f927b85bb218f1186c861a430281810183c0c1b064da8b105cdcc210610c2d1407ff01e490f149e1e0b52309e82ce0315c451885b9463b22d684dba1c32159c04920493014f145180b6f451d0947d16bc8d6f06f5a37d81c3e9b320cf48cf64334019a80d200d1a027609f7936f0706840fa10e54b8e35ba5a280a1b0f150b76431e217f81e4e8f5b42862cee8294231dd0c04153002dd22e780b828bba05df01118270c16e918ee8b7e03202e57823f21211609ec19a0a50945e4333290bd199c092a033b08ef85ab0916820022b380ccc04084208044582dd234fc1a8e0d4f02e0a160180b411040a50892b045db04b85bb218f11b0e8d8e46b7835ed82344310868c100108fc84400220901b85ab011e9122c8cee43340cfb86fb0387c0e104bfa09b46e421a2c8d174667019a00cec067a1693047a8250811004d3440ac148e14f2117e04784a1384f1831e22cdc60268b5a1813a50b91adc86ba46b7835d81bdc0711083785b88e270b8a4835417051a9e8cce06ad8bdb822304208523afdb83028c9b869fac02c35041a891a8c8cce0334019e419dcc01e0b748bbb02ef0b2b82dca37b91ade0d6e06fb050b9714c353d0d528cce0335019d819ec2d2608f3052842dd231dd5d9caf4f45bb81740173c05d105cf8bf5808f284784533014b85a4c88bf0583819e50cf48cf6467ba19f1199c066803350335c19b40d37034f01a880d6806a40334834d81ace2f6317d1a19440c8a85b002cb218b95f4c14f11b7e902b46b7835b8a174100108fc8528463ba19d919dc8cef433c233380cd0066a066b8199819cc0679033f01a040d180d1f069501a641a740d470359035ac0cdc0672068f01a480d380d4606b5034981a7c068503570b4980908af5917bd22c985f400589445f010215f46888e048f214a40a580a4638cb07fe07ff03ffd7adc10010a508c7743ff03ff81ffe05aa058381915148c0caf031701964123c8bde44ed013c85f0c8402041d02238130c8af602b28139808842b6e0800852847ff81021104e8440056b02b3c146e05740533a1394225410010a508c7743ff016595ec685aa058381915148c091e441d82a9d08900ae6032e229780a6409e605ef213b0130c89fa12dd040043ff03ff81ffe0589445f010210aa40af602b2856c863ba1ff81ffc0fff02d8816c815ec05650322a16a82b6411f90b748c7743ff03ff81ffe2f2c4583016180b080478433b233b919de8cce0334019a80cf2069906a38353c0d64069c069f012110b828bbb02ef016590b6205b2057b015940c8a8c9e0ad904004294216e918ee87fe07ff03ffc5dd80479423c29b5014cc0a570297014c45a4c88bf045f02c1c0b0a0679433d233d919ee867c4667019a00cd40cd7066d033fc1a0c0d37034f0356c0d680cdf06738345c0d4806690354834d81ace040842e0a2a9817760bba05df0165908408bdf44c3225395dda064542d802bd80aca089642b6213404dfc1808328c100108fc85ba463ba19d919dc8cce03340199819bc067906a38353c0d640d4602422170517760bbe02ef01659091c05b2021001915081085aa045f015182c4c111848f4100108fc85ba463baba2517762eae433b233b9199c06680333019e40cfc0d4706a781ac81a8c2d260242217050ba00b9f0587ab4840b5404084322a32d80cb4091e441d85948200214a10b748c7743ff011e508f085311693222f80cf2867a467b219f1199c06680335033681a0c06a206ad81a900cd206a906b3810210b8285d002e882e7c161e85aa0322a19680b288bde441f89868200214a10b7487fe1736811e508f085311693222f80cf2867a467b233380cd0066a06830356c0d480669035482cad081085de041f817050ba2098617bd047e42dd231dd0cec8cee4667019a00cf20d4706a781ac81a8c04844595a2ca90bbc05b202e0a19150ba00b9f02d50b0f82dd231dd0ffc0ffe07ff82dfc186e061c061d030ec0c3c06410321039780e60075e078701f200fb00fea03fe02de816f60c7e07fd21fe11d0c8665024c8275c15fe2e0607dfab8215c12b86e0800847e446d0235c09088679467b233380cd406760334acb38200a2dd91bdc86f8437ca11381ade0d76035e01b941bac0e0f098e2434c30d410010ffc0b3e168a02f6d1e548d5b43572333819ae0666033c819e05c14adb042150213c204478788354b7fc29443b79167e50665c020ede450fae028435929382d013fd82942b7f50a102d141e552dac42bd015700ab20ab607e72b7650cec8cee433c233380cd00cd70333019e41a8e0d4603570b7910ffc0a1b050b817b91ebcad8d1edd0400423f2a2900fd8ad2402c4210211176048442350b2b8388a52096e18b7595a42a95a08008ffe16e4a19e919ec8668033501a901a9c066902042a0c416cea27e08fcad26023d2a2900fd888bb5031040043ff0b6c10cf2867a467b233380cd0066a06ad81a400cd205ee450b8286c1edc8f5e56c08b64c2044285c14360f6e56cc8f5e82002b4501e54842c16bfa285c14360f6e47af2b6345b262d99433d233d90cd0066a0348019a45b02102208fcad26023d211e5117408d609090946022f013c908f4868e493fad268200219d919dc8cce0334019981a3e0d1e16c081021128c045e09e5046c025909fb96920b5a81f9cad4a56a4010010a50ad33020421538227a852e1693219e50cf48cce033401a380d4804f144730b2b8200214a11ffc0570145201fb1150c2d5316aba24a85a4c867a467b219a00cd406a406a7019a416cea2820800847e423d222ed688c10010cec867846670335c0ccc0d2f020422a7c55dc3f395a8686764667019980cf22d265a21040042942b4cc0810854e089ea24ac5a4c86794667019d01a560abb45430231c11b411e208fc86694335033d85a4c047a536a01211117607ec514622d7c1534443208fca8160a51054416908b18c3f6422f80b108d464334033b85954047e4294222f808f48588449506aa835142878499614253a99113d54d50400420421538227a88da033b24394595c235c477c2a6811b6059442d8a42f8200211f90a5084410220010210ccc8ccf4334a33380cd0066a033b034ec19ec04844495011e51236048c0aed040842a22cba861b21c151c1c870846b7835d81af60d6e036903638284a44ae1ade0d7606b7037d80da4142522a507fe07ff838ad15fe1cba08028b76449d024ec264c35d80d7450960800852842dd231dd0a322cc2026b226ad09c80bfb04cd234391a1e8cce0335019d80cd2b2ee080086894345233380cd0066606770b2a820442a6855dc117047bab2aa0a5084e6576d091e4667067e823d222f82044100521de1146420b04c985bb21794179e186a4dc414a208fcac9b140c210010b748679467b233380cd40d06033481aa4098c98a557bd0400423f214a1088205190495811e508f488ba0245022ec58d4ac894683233380ccc75360d9c06dc46fb040042dd231dd098c96ad020f010210ccc8ccf4334a335947600cce0334019a819ae0689034101a901a1e0d660350825b91334058002a88178013548b274301016c0322c1f850fca0f56563105ab41ecc85090493228c83ff03ff81ffe0d064683a1a11199c0668033501a640d28069c069f0159415ec056e4300abf18200211f90a5087fe07ff03ffc0ae02c311608234191a0e86844667019a00cd40666033c81a640d140694034e034f808108565057b0a0c409088441028c8afc50c0204a209ad052843ff03ff81ffe04400250826391a0c8d074342233380cd0066a033c81a640d3806a6069f0159415ec26e20200211f90a508ffe0242224a808f48826045f02b6d15b486020b590400423f214a10b7484c64c528b00408108967020f0a0c40b8284794354a24ac940c11f90ffc0ffe07ff819990cd28cce03350349c1a6e069e067b01a6815ec0565140c211f90a5084410495811e9091408bb05478ada850d8285c7a7410010b748676433c2333819ae066606a781a1537fc42602e0c100516ec863c47ff82b380eac07f10324039f90fb89c3146f7237bd0df086f946b781ae41aec06bc06b701b941bec0d860381037580d8c0e0f0a170414c4dc288ae461b21115181e8409020c81708158c8aef0aad0aae15d68ae9d1d54077e07bf03e780fe00fea523f051003a603bac0f740f8703e4291f8200211f90b74aa3c42b80ae19101c080f022c011640eb00759075d011e10cec867846670335c1a9e068506978131929fe18a5074b2170512cc05e1074ba2af90a120a86145207548200211f90a5085ba5594a29ec0a7c0a7e02e001ee00f9c0fa607d383eb8100e05be055f234ad0d2c8d2e4697a1a61199c066803350335c19b406790340834581abe06b2034501a701a4c0678034301319131c94ff03d42ad59133e04d0056f29b500908892b53af047e429421ff8568e2b304220813440908892a159d811e5182e048c046b02469598c11f90a508c774301013480c8aab3b0242224ac08f488bb14988f9a823f214a118ee892a0523011e514ce88d602460196009c025ba08fc852844d5214b80a320479446b84848200211f90b74aa861589224d809380eea077d826391a0c8d074342a33380cd00cd7033c81a280cf028184294211040a32269a08fc85ba463baaa8856042aff422001284131c8d07433401a2809a889a645fb8144548fc31dd0c880fde523f0400423f231dd55b8851103e1023fc0902282413e52ab98157c8a870543015a40ad42aab549803338098c8666033c8353c0810896720cb2ae302632629554ec34191a0e8cce033408e090d14060120f9040042dd231dd523e8bf605fb816f0559aaa9d026323419199c0666033c8a9542044100155568cce0333019e40810aab9433c2335c0d0a0d2f0263253fc157c84b207ad22a181ed4850914520fd68200211f90a50a8310242211040a32092b04d5211e50d14841e03340341c263419d00cec0689069582afd157c856a05430a7fc4d5411f90b748c77451302fed48fc100108fc852842dd231dd0bc2083f13ea010210b82905f0333219a517ee0bfb0667019a80cec0689067b09b50090884414fd50400423f216e918ee8fff05bf8187018760641032101ff01d0caa4b1534a33380cec0d06069581a8829fe0f5e450d8a2900fd88a860587a2d5824e226d4203704004333019e40810aa551530854b8113c1e960d0a8686466b833680cf006980bdf02af91edc8a86050b8a2903f64100108fc8528441f020fc098c8685466b819e05062a87a0a8804a111bd026390fd88d064342a333819ae0666033c819e02f7c0f6e450ba8a482dd231dd54388b7e05bf819040c840eba07e7215e8545c93084e6d24cd0695c100108fc8528454d02afd1a568d2f434c2333819ae0cda0333019e40cf00686140d04088242224ac23cc10010b74a99114f90a7e91a0c8d074342a1a19199c0668066b833680ccc0cea0345019e00d3029fb42bd09be90ac09308049b01270150c29ff04d3a2b5c4d3414a10a5c0a2f028ca925877b29a38200216e9098c898e4a7f86294126e04a153a10400423f214a10b748a7b029f029f80f7007ce07cba2af90af40d2b434b234bd199c0668066b819e41a74069c033c0a75809088441049582b69091411ea08fc85284495011e50918091b15d504004294216e918eea9a342bd09c2939920bf702fe02fe817f60c86063d0a6ad107e04084333219a5199c066a033a019d80d120d2b0352833d80ac08a8614d821104502a41a60a508ffe14d0226a90a3216b208008abf4695a33380ccc0d3a0204220e8575c3de80fc807e24e95040042dd231dd0bc2083f020429f500ccc85c1466702fdc17f407e4469b815e82b74100108fc85ba44070203c08b0045903ac03a9908f0857a033b219e1199c0cd706a781a141a5e04c64c5282afd0bc217060800847e42dd21ff81ffe291f443b821e8120e0e2a438c838fc0e440e4f072b8396d100c08fe1490210b05248295302e0a353d199c0d060695853fc1c7c8a1b14ab22a181c9ca8a4149b81c9515342afe24b2044e0e4b05b40b710a9e14a582af90d308cda03430520011361c7a0b748a8607272a4dc157e8d2b434c2333819b40d3f06a381a180b0004c64a7f817801c7c8b27450d82d7d146415e80ad207255498053fc1c7c8a1b514905284683a1a150cd00cd7067501a280cf009aa4297028bc118e11ea0c0204a20c52a49d426a49ba871749ef8504828f514642151010ae0440025082af9131c8d064683a33380cd00699033701a700d4c0d570413a11f90b748c77548122d1c0b4c0ade430082a782e0c159408fc85ba463ba3ff8153c27e902e0a18040ba88ade42450327c2d64100108fc8528463ba353d0d5086a953ea233380cd0066a0214819d81a0c0689067f033d81a1e0d660263254b8107e041e041d02668157c8abf4543015a40ad409aa4297014a40a32051a023c8a0d0519804844322a16c848f41ff81ffe0efe07cfa7a2823f231dd0ffc0fff144ea2d180b4805a5077f03dfc1f3e0fdf03f921cf90fc4a6ea076b210b1457c37b90df28d6f035e037d81c3e0e0f50592838454301fa151468cce0683053fc2d5a0f5747b3a14240b688a320800866606a38102111b40a9f0b29288b13e50a251109c2897512d05a0506105a04f490ed703b3288482dd21581157e8a8702e0a8e090bc20cce068304c6944022138085827a842d003ffc4496399e0ec00ecf076d81d153c54100108fc85ba540a0a0e1150e0a8602b4015a40ad40aaf02e0aa12d1a0c8d074667019a00ccc0cde033c834381a7e0d47035601ac819d40cfb034501ac41ad4040842c00259c50b40484423701081091c16520a508c77428c81359135484a004cd22318189c09164533019440c8a8c5b030485e28200211f90b7484c64b568259c0bc004084f19a333d19ac8668066b833ac0d4806a1046fa160012362c9e0b748abe494d82a791d4416800b381daa4bb69286285214a20ffc0fff07f324fac73f4439893dc1ff81ffe0eee07bb01f190e7493eb0ecd040042dd234ad0d308cce066d019981a9e06860bf726ff82632107940bc9b50242411e51254a01a118e51320800847e42942a0151a0c868546670335c0ccc0679033c010214da8113d449584848200211f90a5085ba4c52813190b828967054f0178029000408455f219990cd28a8602b4815a8199c066a0f19a1a2419ec0d0f046b8266809088519135505ba442b8110009420abe44c722a781a0c8d0742e0a33380cd00601034c819b80d380d5702ea21594104e8b0e15bd040046a7a3559199c0cda0683019b02fdc04084250898e8200216e908580560455fa2a1c47048cce0683013190bc2083f395307fe02bd09c29109c042c042b85fb90ccc86694667019a81a0c068906958343c4f5085a0076d81db90ec00ecf13c49d8093d289e7d4f481d821d9e8a1f048f916583f921cf927d63b5a1ffe2799073301ce81cfc07414f1507fe13c689e511fcc93eb1daf07fe13c801f182a5e1dba27d60766076da78a83ff01d7127d61d16122e92320a508a17050d81d911d8e84a005178261d12be133844cd018044d3c100108fc852842dd21ff81ffc0fff139889d281e5c0772071d83cd90e6c879c479d01e61093209d70332815e82b1226fa4695a34bd0d308cce066b833680cf20681069d0353c0cf006860ec389bad2f7c23f04495011e508f4846a048d81230081084120262a25b90bc20bbf15dd052843ff03ff81ffe04e6138501c981d4e0ef703e603f3c1f8c0f7b07e3a1f941cf487e6424c8275c0cca27234535a7258220012842666263a0a508ffe1395a13984e14248a1f8f07fe07ff03ffc1e6c8736457f879c848b89b25151c10050a5087fe07ff03ffc087c26f8427309c281dee07cc07e783f181ef60fc743f2839e90fcca70b538603d99142e16a43721225c2d5b26ea0ed3040042dd215e82b1226fa4695a1a61199c0cda06a781a18314a04c644c7217050942426208009463261307fe07ff03ffc1e5c0772079b21cd90f388f3a03cc215e82b1226e903b1216809f5c8fc139e48d2f466b819e136a435bc36e4245d250c24ac89f4424816ec8ace215f06b90dad0d6f20e30cf64b3d019e519ec8cce0335034180d52761e295614a20cec867846670335c0ccc0d4f03429d87835c81c181c34497a4bb699220ffc0fff132da271c2228a68e045381d040e8489cf0274839b90e6ca3b01356a16d01cf4857a0982273550d3084a1066d01a184c7410051adc0421103f0b76431e216800b708dee46f7a1be10df28d6f035c835d80d780df607030387c0e040e1b0b32a383c21cc0c765348830bd39c485e6060f02e6d189e326e16ec863c456710e38294214a814b405050453810050ffc0fff03a121ce1139e04e902d0011c41cdc8736533b039e90b6805b8532aa37b9082a0d6f25490400423f215e82b120a9a0982234ad0d2c86984667019a019b406790687034581a9e068a0343012113b3c04410204215103b4604a10bf621804e23c1ff81ffe265203a081d09124c98b20b70914f08f9262f080304924bf507fe07ff8404d0cca071143a121db91aec06ba210b25f6531e2249c4c80908546b7235bc1bdc423a0ffc0fff03a0898b03a1410050ffc0fff12fd01d040e848e7a42bd056244c58a4cb1316839ad10bc0867103f097f4c5705a04517047e431e23ffc092213044695a1a590d3085a00f0f033380cd00cda02dca19e41a9e066e0343012113b0e0e6e5307235bc1bec10714873032982646965618ed04004200a18f11ffe0ace06bf81b241b7e0dea023e214f1116e04150655810e116bc88370233010212b7239be210a8d6e46b782498951c11f90ffc0fff03b72399d0ed2857a0ac48932c284a07615202930487ff8281c47ea857a050f8399d48488a17050f81d914812852842728257c39d273b21ffe04721289897184b868a0712e7039e9113607a0522428978142e3d9a1ffe044e022888f7d1cdca25e050b873886b78d7f83ff03ffc0cca94564a2e8926029423ffc4b368a6a029b0445113ae09cf04eb014201cf48e6e512f01ce10802863c456701084123e043a46bfa1b010d828d6f035c835d82548a26c46db837ac0df00415020b013e10b708b6f465302c585af43ffc092425974e3087418200a14a10c788fff02108247c4a9e844e0228839b94aea0e6b421d2142044bc0d7f436021b050e708d6f035c835d81c3e226c438101b840df00e0e029e22dbd1956051c064da307919b48f580b708b6f52b8235bd2aac100516ec863c456701b941bb40ddb06fb0387c2548856608778105824f68e0e4707a35d80d7806d20371013250a788cab064da30780af085ea1557063c4567036fc1bd41c520a7909db13ff063c47ff82b381cf4889b03d0295091ade0dbf06f5037b80a789c530b7104014294218f11adc06ce036e0387c1c4c1425040fa3c79082a04160284089781ecca26c52928326d1474053c4370237190d720d7b06db81be809f08ca616df063c432308a4412f606300a050dfb24f7063c4567036fc1bd40705029e22d79195430da0ffc0fff11248742870d8c76823f214a10c7887fe07ff815e82b1223f0088a071411a5686964697a33380cd00cd7033c834fc1a8e0cfb033c012113c36092b1252a281c14b40a0f03320937c1fec074243ca21eb90f6c94254292035b90d748d6f06bb036fc1bd40dee0388814f1124c0a3a02dc22dbd1936859c214924c7454d092d80b00063c5265850941e4e0f1f4f0f01670451885b945af82da816b40b27464da31683ada1c461adc8d6f038284248a11410011ffe07410f0f02a68495e8b5f125b016001cf6859442ce011d011b405b94204216a4f74c100116ac08bb04772245911b4087f0811040047ff816e116dea28c0f0c816a41cf68408445f1ee98200211e908b8113d0811063c43ff03ffc159c248c47fb2323c0e828665057f8275c212487064707a24980d7206bc06f581be40b709c5116df23d44503a47a83ff03ffc490a0742457b8e7a83ff02bfc0af81f9a0ffc0fff0735a2bfc3ca41ff81ffe07f2457f873e823f231dd47d2244642d2016940b4c0c7f03f1215e848c4850e028503b591ece8a9a046d816511a8e86a44667019a01a560ccf38a10790522f8287c76b41ff81ffe042c0ac4873c91a568d2f434c2333819ae0cda0673034e81a9e0d5f033c01a183b0e1d19022482ba90aec8a9b0c190a1e1e3d1528103f047e51f7a908848488a17050f0286c1e2c8f1e43c52236c0af40a9a121785178157e8d2b4697a333819ae0679033c0786c242411f90a5086664334a33380cd40676067b01211125608ba11df0a1e050f876184bf88fd047ea857a054d016e9142e0a1f03b2290212fdc885703332333d39920cce0334034ac1ab4125945438170518bc135643050226c763411f92b120abf4695a1a591a5e86984667019a019ae0cda033c8353c0d00069c033c01a180908889b3b2b0a1f0ed323f0050b83d9944bc8a5a0af47de21ffe0e7a42bd028781cd69f7847c30fff022701cf847bea3e1450b81ce144bc8ab61ffe0a1f1ccf0fff050f0e6b8413a4c5867742a7c09680420427f26d94338437b946201be60ffc0fff112408a8c0e7c0742473d219940b680af711dd28ef422280e6b51e204b10733c14a11ffe0506050781ce11cde85244629052847ff814211c843ffc46ec89c7088a2273c09d20e6e439b28e351ade8e9e0b74866643362333819b40d0606ab05200314a1706080085ba47ff88e48471e0e67495221040237a228f454381118452a04084333219b1199c0cda068303558290017061ffe042c0733a1680123e73ee1ffe0dee02dc28e2108588e1a1ffe238502d00e6787ff88df00b3839ee080085ba43330353c2672102212f6140a150c2377445f0110009424bd2237a8a3e1ffe235e0733a124816ec8ace0951a35bc0dca0dda06ed837d81c3e056611b1815e108a00aab42f212b985bb2306c173685a008731f9f82490100516ec863c47ff82b3845eea3140735a10b046648d6f035f01b081b7e0dea06f701c040e0a053c42dc22dbd1474051c05af211100b140b17119b2306c183c0c9b4388a35d80d7406fc05cda1140103e895a106d0b76430d21865175471920802863c47ff82b380dca0dda06ed837d81c3e0e2602b3011441cdca25d039c24a910812231f451d231a829e21b850dc48d76035e169c864da307845220aab0af104784d5086859185814f11b7e86e246b781af01bec0e1f070792bf851d0147046008d6f038081c14458e8c1e030d2186517d671921bec0e1f0877849ed1c1c8d76095221b480954265e0c788fff115d039ad45b88d6f06fb0387c21de127b4383238391c1e86b906bb01af01b7c06d2037101be4132c8997429e22dbd1956051e50929ce4831e22b380d7c06d0036f036fc1bd40dee0382814f10b708b6f465582d790a3c858a058b81144458e8c1e022822c3831e2326d24dc92ff0e23061a430ca17c817d604da026c020d80990903339bd063c4567025fc085822ac46b7836fc1bd40dee029e22dbd1956228c16bd04511cdd040147ff811441cdca25d039c24a910812091f44d9225511252199415fe09d709d702498089c0769514c224c91378b6f821608a311454226c3d042a7c2a5c84b0046d1361831903068e4f410010b74929b44e5059c0f0f05b88200210050a5085ba43f0a2a1811361e1e03d022dbd09ca0492044b88990115ca26f46b7835b8103e84100443046f425360798493885200314a42b20c788dbf09f6108d85bb21b380db006dc04ed827fd0a0285e912f7063c4363248990d7806e2037c9cbe821605ac11a0c868546670335c0ccc0679033c17be9125214a10cca0aff04eb84eb84496850802270753078f411383b4c1ff8089c1f9a0ffc0fff02b8015e840c807f203a1219900a5087fe10f8a87e444368530052d087d022280794423f214a10ffc059c02d003f5d0edc8a9a054301418141e0aba43db21eb91a5686964292033380cd019d5033c833ec0f388484422082d581176245a08fc852843ff016700b400fd743b722a68150c0aba4695a34bd199c0cd70333019e40cf0145e3e19099744cb22558095440ce1b7e99b946b7812a81adc66f21c3e871146b7835d80da006ba037e114683ff087d0222821c00f2905b00cb907fe0fbc016803b748531124c0528431e21ff8430c21be429a0149809200a4f029201e910f6ca1c003ca27de00a0a04e504af81db939d208fa4e7621b250d948d964bf7235bc0d720d76033321b601c3e0db7037c0333809dc0c9b45b72341816b40ca604c3a3f5d127e0a8604f704a483d742fb8385672a20ffc21b603b727de00f288bee0e1582fb8e5ec4eb9123e040145bb22b3811f486c94365236591b2e8d6f035c835d80d780d6e0377037d81c0c0e1f0713035f81b7c06f106f581b840df0214d06d301c000a788b6e45af2225c113608a6040fa11944310218a0e4f22f1c0bf48c6702a5142f85bb22f18308c8494225013220a5087fe04e384451139c1f7803d221db942f4850503db211c50ab416e90ffc216d46b781b2411f48469023881ed91534095f0e7488578982410050b7487fe06b702a6842ac84690238811c00f6c881f44af8104039d21cd5492ca19b1150e0a86066d078cd1aac0c5e0b8308fa46cb222a81aec757a1ade06bc06b7037d81b4c451a3e7418f20ffc20fc03b727de02228079444930124909dc387d0e228d6f06bb01b400e1806fc031d279f863b410050c78a1234386238691c36870e46b781ae41aec06bc06b7036f80dc206f806d3014f116dc899746558225c103e84aa0254051e85bb218f1159c063a463b282f8421c8d6f06fb0387c3cfc8c9b4368a1b4918be06b906bb02e6d1bd606f803151c5d85bb21b401b5606de06df81c04227689974f3f214f10bb409ea037e27abd0a3c8d760bc4836a8e30414a116ec87fe106f212443c5a88fa44e384451139c06c9436621e911ade0d7b06fb041c51c3c063a463b2313c0c52062805cda1eb91fae8631050702a183fde1eda08fc8b76431e21ff8416420b7031d231d90c421fc30fdca35bc1bec0e1f105f0326d18be0b9b4315031581fae87ae4543049651a5686964667019a00cf20d46024222d58969c18f1194c0ca705b7214f10df48d7b1b8d070c46b7835b81c3e1f2b3f190401429421ff8138e0a6a088a227380f48a0994386238791ade0d7b06b701b3011f488fb4238011c4103e87b64208011940a0a11bd40d70528431e21ff80c748c764310881fd194c0629031402db90f5c8fd746f7a1be1141c0a86035c835d80d900d96047da22dc08d0916202081cd5829422dd90c7887fe1035235bc1bec0e06070f8389839c40c9b4e3a8317c0f6c8b9b42828257c0c541ce9092d0fd7856701b241bd40dee047da7eb45b7418f11ffe0ace033287f95138e0a6a088a2275c139e073e073727c783ef00e674ff68801c40928d6f0364837a81bdc070c047da2db918ec8ca63f5b0401431e22b381adc0df6070f880b4193697105019a38691c368e1e435c835d81af60deb037c01b3016dc88fa4fbd08fb829423ffc0c748c764318018a9006c2dd940500c7650098313c5cdc10050a508fff070da38791aec0d7b037c01b3016dc88fa45ad011c008e20e7b440fa1ce1150c04100282846f492cc14a11ffe063a463b218c40c500738473da141412be0a860e749259829422dd91ffe0491047d21b250d988d6f06bd837d820e28e1e031d231d9189e0629031402e6d1cde8e7b431882838150c0738492ca257ce74c30b821cc8df646b781b241bdc08fa424885b88200a18f11ffe0ace0e9c078503e120e6b4f8f07de01cce9fc54873237d91bf68d6f06bd81b241b7e0dea06f7035e811f488fb42488124008e00b6e429e2207d1956046516bd1e2d0fdfa12403e5688fa48918e1f8fd607ee51ade06dc06fb0387cfb1c18f1159c06c906df837a81bdc070c047da14f116dc8c76465382c685af418f1159c1f9f46b7836fc1bd40dee0386014f116dc8c764653818a85af42dd90c788ace06b7037d81c3e1f8c063b2313c0c540bae064da59150e0c8e0f435c81af01bd606f938bb0401431e22b381c348e1b470f21ae41aec0d7b06f581b840df006cc029e22db911f488fb4655811c02b762d7a0800847e4294210b00a1015890e79234ad0d2c8d2f434c233380cd00cd7066d019e40d00069c033c01a183b20121208fc852845bb23ffc17369f410733a10b00a1015890e79234ad0d2c8d2f434c233380cd00cd7066d019e41a9e0680034e019e00d0c04844f0d87655125607384293011e5097806313365063c4f9585c4019369f36470da35d80dc206f8029e232ac5b742dd90c78863a463b21798194e0652029e218610dc486bc1c1f063c42480293c11f48c9b46cb21b311aec0d7b037c0387816dc8ca618ed047e429423ffc0b3805a0073da399d15340a8602160142015748d2b4697a333819ae0679033c01211125608bb08f50400423f214a11ffe05f80f398399d3dd0859c073da2a68150c0aba4695a1a591a5e8cce03340335c0ccc0679067d819e028bc048445ab024ac11761e19023d2102114b4087f122d0b76431e27af90e188e1b4387235bc1aec06bc06b7037d81c0c06e1037c038381b4c099744cb27b3016dc9ecd05cda6799179e04a8030c21950c29c6b48200c100516ec863c45b50249c20e2853c465501861179e0b9b43092255c0970207e0c78863a463b27a9916d409270f57879f90da086d246b7835d820e286e10653853c831e237d90df88d6f06bb036fc0e22053c46538c9b85bb218f13d1e8d6f0368036fc1bdc070103828265d3cfc8b6e42ed01bf1194c0d7603888326d149e0cba029e26aec38c818620c788ace06fb0387c3cfc86d1436921ae41aec0deb037c02db9194c0c9b45af2293c0c545a4616ec89974f30899685bb21b251b2e86cc46b781af01af60df63ccf0b7642d0078b43c968d6f06b7037d83cbe8d97436621af01af60da6070f0265d132c863a463b217a40bb42e6e0802863c4567023e911f6849002380207d08ca041a04cba1b450da486b906bb037ac0dc206f8029e2493c5b742dd90c7886c90368037b80e12070c047da265d16dc8c76458d01768194c04f60c590b764364a1b311ade0d7b06fb038781736862a18ed0ccf466b219a019ae06a403509776831e21244124e08fa4364a36590d988d6f06bb035ec20e286e1070f014f1194e31da1bdc86f84b5086f9829421418bdc43ffc0b380e7b446d022ec477410010a508aff09d70753011361dd303b0a75c90f128530052d02a683c089cc942011b708200211f90b748c774eb6049651a5686964697a33380cd00cd70333033780cf20d3a069f8351c0d640cfb034e019e028bc04844eed81021111e08da04772108109140489045d825ac15be858002e0a180016568594432d0645863ba21fc08b8091645ab81915182c05b020fb0400423f214a10b748c774ec0234ad0d2c8d2f434c233380cd00cd7066d019980cf20d0e068b0353c0d64066e034001a700cf006860bf7012113b2a8a5f0295014201d8c9d9e02042151010fe1da302e0a1290104e848a056fa18000c020645426603058088c13820c1404b104dfa1311094213320b7484b0044781311137c84e1426621828094417060800847e42942761c1d8c892b023ca11e908b808ba0245012240810841e3a8104004294216e92a5c14800272873e4204410010b748b76498404c18399204084ac4a10b024b28a870543017053acc1daa0ec29d5d0e7b873243ad849661aec59960b748b76454382a180b828f1f42ee01670389c10e605cda18a818ec90f11c3706f80b710400423f214a11a568d2f46670335c0ccc0679033c051780908892b023ca11e908b808da081105f808ce044ed1ade0df608a921b491b4c8d76035e038380e1c497a0a5085ba42632131509cc094e454382e9856fc11f918ee8fff05a3816900b4c0480039f22bfc275c0ed64e86234ad0d2c8cce0334019e41a740d4f034e074451b0e86c546c7235bc1aec0d7b06fb0387c1c36070824bd040042942153815d4883a020e013190a6211e6115c8446043f02ba920d22b6a39ee1cf543332333d2b128cce0334010b01a6e0d3b03c8245bc115c8446043f02ba90ab02b6a11f4914f0b71098e425205c182a2021582b04100128bc13050811130636d10d6f035e035b81bec0da6255f158902b021510e6ac1a61237a8cda042b81a18263412a4cf34227c40fc2dd90c788cba02f306128200a207d12fc9a320d71040042010128436d0927e131d040048de84c18204410050e0a870846b7835ec1adc0d8e04572225c811410011a9e8d564667033681a56066c020424c180a9c1c460ec311670a790be70e2d237d91bee86fc46fd235bc0d720d76035e01b401b7e0dee06cf036e81c0e0e27038881b68390c132236e017060ffc0ffe02fc01f181fcc0ff607f7a71d10af81c9b38b5063c464da41c465fc2dd91bec8df7437e237e91ade06b906bb01af00da00dbf06f7036781b740e07071381c440db404c84809817941136061139070b6a38eb063c448f8225c0924092604bf214f138ea0c9b4655828e816dc89db031a050183180cbf85bb218f1159c1c4505cda37d90df89c4e46b7835d81b7e0dea06f701c442026715a0ca219160c788ace06550c0f822707e5856706c5d1476181a16bc2dba0ffc0ffe37c307fe0e2ba17e07fb46da45bb41248124c053c45b7a32ac0b382d7a28bc130536d10df6437e235bc1aec0dee03888404c835466242944517855fc2dd90c788bc605e381794099086d04369235bc1aec0e1f071301b840df010130249024980a788b6f465f940b831e22d38169e2dbe0ffc0aff02bf0fbe85bb218f1131e1c0d42ff017e0e1142a6c0c14132c157507fe07ff03fbd38260b76431e22b3817ce0b9b46fb235bc1b7e07010303232a8dc842b3820268cc6070fa18191ade1c0637ea8d6f06b7037d81c3e10130e0101ff81ffc0fee08778fef85bb26da508028b76431e21ff817fc0ff6457f818650e108d7b06c71b9483ff03ff80d840d87036f036fc1bdc07050df423fd91fdc8665057f909283ff03ff8090c090e048b86f80379405f81fdf0b76431e212a8337886b8435d235e909240926035c835d81af60e270388837ec20260b9b429e22f18178e0a3a065f8c9b829422dd90ffc1b91459786e710a681b7404572247c089c0579057f815f80fcc8e5b075b81e101f5607ae47df22f9c0b40059c031a02e6d0edc8fd746fba283c15340a86035c82ae91b740d2b4697a1408199c0cd703db219980cf206780a2f05ee0845c10053724871146bb01ae80924053c42db022b90830458e20266e42371a6e3e092414f2092406640a79040145bb218f114dc0534044b8249816dc8cab028f212a0103e86b8435d235e90d720d7606bd8389c0e220dfb064da2e6d178c0bc7197f0401456701060135e11161a9e8d564667033681a56066c36d1058116370be717370400420425178aabc335c348c3ff835520a1e0d8c81eb10bf019d5079b26d59284a8d6e4d0c235bc12ac66ee0b7499f642e70255833720997429e21b410da286d246d3228b81ade06b906bb01af01adc0e2606bf01bf81c1c070e048b866f108201a0602e0a2a6c16ec863c47ff02298124c089b07a32182836568cba061386cb50bb231be106c89eb176f040045bb23ff80c308cbf45d783168106c88ce03f522a1815748d2b4667019980d58040844b585e284ef017e0d8841005114c0897044d8207d099c04a809b9052847ff06c15141e076c443586c1935a21a8a0d62853c8d231a2785bb23ff835ca9a8a0d232213810d6142543b621ae11aee8d7a435c81af01af60dba071381b681bf609db05cda306818be0cbf4248814040f688a9a0d5ba2afd0cf08cd71a5f1a274d68814f108a80b76431e26b5d1ade06d0038281c30132e85d802ed1ac686b706a380802899744cb2255c88bc2dd90c7886e14371266e51aec06bc02ec017681c360e0f0b210c6f8d470265d132c89570d5f235bc0dbc147a08028d6e222f099b138d1a2b426c035bc0e0a18620800847e4294256242f70145702042153808d80abf423ca34ad12540cce25c50bd7050f03ff8342c07ac4d37a6a2808a86a8219ae19e2353c8d6f3437040146b706a4512ae081f4d4b014f135281b86351c1a9208030d760369010904cb466e4132e853c4368a1ae41b7c147a11b613fa095206040d3c8265d0da086d14369235bc0d720d76036a01b581c1c0618460f81338114c13721156142546b721ae91ade0d7606d581c141b54167109b9052845bb23ff8344e9a464427021ac284a843203b6235b91af48a0f06b7835ec0da00dbf0382837ec0a788b9b42ee030680c308917026c01325206607b4454d06619150e0abb4695a34bd199c0cd70333019e40cf017b8202f040145bb268c51ade06d006df81c14132e8996429e212a0206604d8030c2307c1834042405cda25f91bee86b91b3d0b7646fb0389817368c1a0493168b826c012a00c3099e6258d0b764cf006860284a09964d0da35bc1bec0e2605cda30680bd262ce0dbc0dbf028f053c85bb22b38cd8c2dd9159c19d50d0425095334e8d6e46bd235bc1af607010382837ec33a466aa33ec99d2334f0528463ba353d0d528cce0335033fc0d120cf6068783598094c10174322a11040c04662608028b76456706780132e89964255067991ade070103828303c0c308c1a05cda10908cfc100516ec8d6e06fb0207d12ee2e6e16ec8ace036821b450da48d6f035c835d81bec0702070719aa828e0253c337214f212ac0c560cdda35bc1adc06d80a128265d0da28da6435c81af01b6e06f40387031bd0c6004ee04f7a66f1119c04640b451163080306d0022a099786dfa1b851ade0d7606b701b48284a265e08d2140a1adc8d7a46b7835ec0e02070506fd8303c17368c1a0c31199c462b05e5912ac0c7646b781c391adc06bc0a12836984cbc2dd92d0897890b5385094331e0c76431d227a818be099745cda599836842dd90e18985346b7830681bec2e6e09ac89ab4272099a82dd21ff80b8285ee46a7a33386adc14a10b748b76463ba3ff812fe17dc03da21494320e194445eb82f680bd805c1450b818c02d4c8d4f4354a35590c748a2e0667019a819b4070c470f219d80d120d2b067b035980cd80d6f06bd819152fdc0d6e03660652d30ca851c02e103cd9122e04e603010405d088204d64261060e0ca3414a11ffc07ac450705ec40ed890852f3f0ffe0c9ea281c0a120a160b72a10b03b643ff83260884e021605fb90ed8866643362333819b40d2b06ab05d1cba5410010a5085ba463ba3ff82b1217f24a8a234ad0d2c8cce0334019e41a1c0d1606a781ac80d140645431805a99145c051c079b213980c040917080ba110409ac89aa425101284133485c14204246f50962060a0447814a8270c3ff8142e06300c25863d9085817ee43b6219990b3c0cce054d01fa91a560a860b7fa17b0881414a10b748b76463ba3ff831948508050701db10f58859e054d01fa9150c0abb4695a1a59199c0668033c8353c0d640cea034e035181aae064542d506354173685dc02e0a2f68c3e43ff81bec8d6f06df814f10a380f36448b81808202e844115bf0c774c3985fc92afc158904ef054511a5686964667019a01a9e06b20675035181aae06454c592185021cc8df7435c8389c124c32fe0b748ffe0c49062880b8298a5079b214700a7886e146bb0379c1c365aca0a5084e60251098e85bb23ff8159c05dc0a4002e6d1e8c8df6460f835bc1b7e07010382814f10c30851c181f05ba45bb23ff8159c047202cf02a680fd48a8602d5061f00b8285dc0a4002e6d1e8c8df6460f835bc2dc607010382984c8200211f90c000622087c217510b1284110244846282dd23ff817ae0bda02f6017051a9e8cce033b061940f5897b103b621678c2b42dd930b00c6f43862386d1ade0d7606fb01b841736853c460d01470c29c3ff818ae07ea454302a68bf642b381c348e1b435c835d80e040e0e060786188294216e916ec8ffe02e1017380be8180403b6214200858183803d625b950bd805c146a7a5ec5199c19da0a5085ba47ff0315818de870c470da35bc1aec06ce036e01b840a788a2e028e03cd9122e04e60c11017050bd8157e296504004294231dd1a9e86a946ab233380cd40cda033b01a2419ec0d0f06b3019b0202e86454495811040c040479423d226a908d2045c04cd21409081084de041b897b87ff01678153407ea454305fb10bd816ff4695a33380ccc17ee0bf9231582fd68c6f4842a4b50386414a11ffc07ac450716e582002215c85944a142dd4315818de870c470da38791ade0d7606bd81b700dc206cc029e211c40a0289e711ed052842dd23ff80a0a177545eb82f680bd805c146a7a1aa10d5286aa46ab233380cd0066a066b833680cec0d2b0352033d80d42066c0bdf01db12f5a859e054d1797823f214a1085817b8024222358a14410010a50892b023ca11e908d8045c081105284a5ba24ac117411ea143e178e4bcb235bc1adc0df6084285e7d16ec86cc4b2e235ec175c0e1e18ed040147ff023ed11f48470040fa2a6808ca11ce22050b76431e21c140e18063a463b232e8175c18622cde0a4f0bc4842142e2e5e0a16ec8d6e46bd235bc1af6070c06fd9668847d25c4108d20d6f038481c300c748c76462d018b10b040a9a02c00b2b8200214a11ffc16d103b625bf1109c08570214810210ccc8ccf4334a33590cd88cce0334019a819ae0cda0683034ac1a2e069006878346c1aac0a1f0b7f85cd40f5897470ba5228f8149c0f4642728257c130e935f425001828099826fe2e208d6f0364914e8200a16e91ffc05ce02fa0170515360aba454301fa90c540c764386238791ade0d7b06b701b30af9c16e91ffc09de027605c910b9c0c5602fa0170518ec8a9b070f22ae91af60a860366050243f543ff82e2e8a3e052703d1912be09f74234823e90d92966f46b7837d887342b382d4e171046b781c042e1a8c0f2cf10b7646fb04be4b84410050d9208fb447d211909d6c2dd91bec0e26087302e6d2cde0c5f047d2124465fc3ff80b3c11ce24b30ffe0abf05ab42d600f3647a322938183e0a1f0b72a14700a788dbf4371235bc0d780df60707843980c3086040b4221678b71c3ff82b5e1eb208028ace028e014f11b7e86e046b781ae41adc0d7e037204214152c044c040fa221809580464106d0b7647ff011c80858157e0b5683cd92d5e8a1b028e05ac01e8c8a4e060f814f11b7e86e14371235bc1aec06bc06fb0379c1c360e0f0873018610c08168445cda317c18de8c570b4515d60a510ffe0a9387ac829421398131c84c642510128499c41470b42414f12b3459961b7e86e14371235bc1aec06bc06fb0387c1c360e0f24bd044c103f058c18dd0d76037e10e68ac484088b48a35bc1bdc0b6a0b710b7646fb0389820e20b9b460d0317c65fc36fd1b8c8d6f06bd841c40df416e216ec8a1b029e236fd0dc28d6f06bb037d82cca8c5f1737066a0cd3062a17370d6e46bd235bc1af607050386037ecb22c1861183e133a16ec86c94366235bc1af60df6070f02e6d18be18ea1ade37da0df80e1b0873063a847da23e908e0081f42cc011943f5436590d988d7606bd838381c3c59161c1c8d761c370b76436481c140e18114e4842a1ae91af48d7606bd81c441bf616454302049bcb20c18f121cc063a465d06188200214a10b748ffe0adb0226c1e8c84e50a97051d04c743ff80b34076c4b1925750add418f12bfc0c9b451d818142c4290e646fb237ed1ade0d7b0364836fc1af4053c48428124047d4100516ec960c46b7835b81bec15eb484282e6d110c081f4238023e91b2c86cc46bb035ec1c1c0e1e030c2179831d4363c0d920d9a06d581c140e1815ef061b231d9137686280443022ac08d023ee08028ffe070fa1c451ade0d76036481ae80b30108503f5223ed11f484650238081f8200a12b9082c041a11f7063c47ff01b501bec0e1f08730326d0c0a15e0063b218a0add438691c3686b906bb01b581c1c09ba430c2138826741c3063b4139412be131a16ec863c42e1018100be8062a063b21c311c368d6f06bb038181c3e0e0e064da30d90c3095c1057d0612851d8313c18ec8e1b46bb01b848914119440fc16603f5425180a884cb6271c14a21a0c8d074667019a01a9e06b206ab959987ff0549c0ed8892f0abc215e415f40afe07e3a3ee92afc15890a8a252c50a5084e504c7225188dec23d90a788d9646bb06e182dd22dd918ee863c45ff818100c0a0b9b464da1770195c05c14322a251c150e0c460ba905ba4333219b1199c0cda0695835580ac08abf454382a6c2e0c34190d0c8cce066d019980d3054522a84040047ff055352a5e9085421b035b90d748d7a47dd235bc1aec0d7b06d581b780e0a0daa0388837ec20261556079b253fd1a0c868642270333819b40fc7433301a600af454360a881582113604ce087302dd90c789257061b24d940c0a4bea2a5e908546b721ae91af48d6f06bb035ec0e0a071106fd95318200210082a5e8ffe0842a10d81adc8fba46b78361c08a4052847ff054b111360f46427291bd8809947d82910645850f93ae8294213948da43ff8115c843602271516844308ae8294253f10a3008ba0495811e90cec8cee433c233380cd00cd7033301a301a9e0d1e0342950c87e3a518c7dd410011ffc0579057d02bf81f8e93831f7513810ac1040042dd25418297804084a5485c182dd252cc0b8289470262a277d0964276a0a5084e60250098e8200216e928e014990a5b85305080414f30a5985c18200214a10b748c7743ff03ff81ffe094704c7213150a620a56052d812c81074041e041f811e50cec8cee4677a19e1199c066803350335c0cf2067e034601ac80ce40d1e034e01a981a7c0d2f080ba247913b404420278218900ba40ba7062302af80c8a85ac05b302bd856fc10010b7494bc02e0a52a4a58414a11ffc094704c721394a58c11f90a5086a94a41949287ff0520011363d1a081086694335033d8122e405e125408d708f3052844a301178131c84c542988296c12cc047a433b233b9199c066803460347813b4277e0a508d064342a51c9199c0cd7022f144f8200214a11a9e86a946ab233380cd40cda033b033d80cd810174204224a808bc11ea28f8866a049512808294213940962131a21cc186a1a9e86a94667019a80cec0cf6023ca11a880bc2518128e42b2080094360a51052842730128028c4898e468321a15199c0cd7033c819e0a15428bc0940135a0af44c1a0a508a2f027301280a25c1001085008560811063c49918307c64dc42f45bb414a108bc054402b0234ad1a5e8cce066b819e40cf010174495047a8200214a1131c8d064683a1a15199c0668066b819980cf2068c068f019e008109017422f024a813be8476446b09da868321a15199c0cd70333019e40cf050ae0b022c7e0802842e0433081f82042405d08d4092a08f30cee43340d1e8200a216c0864207e1adc86ba46bd235bc1aec0d7b038601c441bf6497a0c78941345a701d580b728a1f2811140a4200a1168116c0eb60a060287c23e44eac31e432ac64dc287c9fec119847dc10051bdc86f8437ca35bc1aec06bc06b7036580d8c10852765139602dc216e527f01085275d063c46b721ae91ade0d7606df81c140e22109205b50249c19368cab0a79040149eca1168116c090f024403ad8143e047c4364a36590d988d6f06bb035ec1bec0e1f0707125f831e24f09210a8d6e435d235e91ade0d7606bd836fc1bdc0705038601c441bf605b8484902d3c143e125e431e2289c0a2814f2090c0401431e2287c275c8b4e02dca37b90df086f946b7835d80d780d6e06cb01b1811f688fa4457220bc9d6c4a4c92dc211c40fc21ac96941b251b2c8d6f06bb0387c0df00e0e084105b885bb22b38217e2a5e16ec8ace02dca37bd0d7206e4037882c790b1c85d9152f0dee46b7835b8210a091f263d0401442f810d040fc28bc09cc04a004c7234191a0e8cce0334034380d14099a134f056049830151020442a1c2e0c10050c788ffe07ff810d810be0434039d039fd0e820e87040fa35b90d748d7a46b7835d81af60dee038281c441bf605b842dca414c16d44d1216ec8604061b217584dbc10812674341a0b74866643362333819b40d0606ab0261d128e170612cc178a20301aa616ec84700248816e11bdc86f8437ca35bc1aec06bc0372837d81c3e0dd6070793438212881f883a0c368563a186924f64bda0964042902a704c1908408d2b46670cde82a805c18200216e90964096621590cce0ccd0d064683a33380cd00d0e034510a8843f8827883b8aee823f2251826368857043f813150908927f1a0d0b76430d230d90c1c43a616b4326e124c089725e31053158f094602a20215c098a92f2104f06680cdd06664667a19a5199c06680335034181a2e0d0f04c3a26f90940133208108544042b856082148153855fc10010af40a9a092ca49f055fc35d837e41869186c860503020326d18342e6e12be0a3f09c30bce0aad10f91a3f082744c724980337410050b708dee437c21be51ade0d76035e035b81b2c06c6040fa23dd105e22ba16b441c60cf212121bde86f8437ca1ae41aec06bc0372037580d8c0e0f0863056482ab22f3830d435bc6b7411802c4c18f11ffe0a27028a01f240e74878c4287014f11b7e916d0dc304b409fd0e0e483d8996895e235bc1b7e0dea06f712be8877927b8249016d0950437d81c3e10ef0249016d024f687064707a1ae40d780deb037101be4950443bc8a341190095408f64364a365d1ade06bc06fb0369821de265e253e10061b7e0dea06f70494c29e435b808a0207e096408de08410400468321a19199c0cda033301a6024e210220a1c46ce080085ba42632261d0852085704a381021237a066c455d23368153646fa220485c14695a33386a7c19a819ec1212199c19e60d0c8cda0d31054421650b76431e230d90c348c1b060f10ea89308d07842b8251808c2209e08520a9f157d05dc17370b76431e243bc186c861a460d82e6d180e05d8064da265d1c3e8d6f0da106680d1506681a0f0e1e0873030d921d8186a123e493a150c057a054d0aba85bb218f1186c91e90c35063c4567016e123282dbe19562d7a0ffc0ffe09250464c7f7c18f1159c122343328461122ca8b3a06b7835b8231c09260200a1138112e081f4917023d9105e08ae436221b191b1c86b9035e035ec1bd606f9038412278365236590d720d7606f581be01c1c10a116df0ace036224624363410051ffc0ace07f7048251ade06c206c38363c0d920dbf0457223d911f488970249020bc103e8445435d235d80e221013029e214700b3c11a208028b76431e235b80d9c06d8036e037d81c3e101308f1a1b110d8a86c646c721ae41aec06bc06bd836f81b2c06e20384023d921cc0c36430d2225c0924081f429e2119019540c9b428f230680c082e6e1954326e080288ae444b812481136081f441781060110c08f64365236590d720d7606db836f80e0406e10707014f121cc4736150c1faa16ec863c4567030d90c348caa064da303d0a3c8c1a065d02eb813de897b028104ee86ab05c18200234ad0d308cce066d019980d0c04084214812c026341ff81ffc119507f703fbd232e08ae448f8225c234a8d6f06b7037d821de4486080286c9089da23d921de882f06fda207d1af635ea1c3e871146b7835d822d244ee1b0e916622df091f23270cab2167118446b78387c202605a022cb0c8f084921c191c1e8926035c81af01bd606f905af0b6f8200a2b380d840d8706c781b241b7e08ae447b223e9112e0492041782ce8088a881f423421ae90a380d76222d0b3a08d10d874362a35bc1aec0df603691152837e10ef82d008fb86558b6f88529013847d243c46cb4225c40fc11f90ccc86694667019a80d440cf602c4a2d5824241005159c099644cba30d9181e84a8222f10ef04cb241084cbc439037c4247c47d4361d0d8a8d6f06bb035b81bec06d20200a2dd9132c899744bb012e817368957103f045c08f50428046d04798200a2b380d840d870368036fc115c899644cba124820a08418035d211151aec09af222d099648280997833506a985bb2263c0bca083645d58b9b86b786c98293053c8200a22b9112e081f44178106011ec899746cba1af06d34109040fc1c44202614f20ffc111042750275c3ca41ff81ffe074244eb0e6b82dd231dd199e866c4334033680d480d560593a30ec2e0c10010b748aba455da2f6810ae042921590ccf08110d1646670d06856fa2ae90d3886680d2d0b3f02b1237591aec06f820d50b7642f902fac5cdc2dd921c218f219368c0717370c9b465f053c886a8b7686670d4786bb0d96832902eb8607c436c173685e6060d031bd0ca4326e16ec863c45d70301c18de8cba193705f420e705e617370bce021285568200a2dd90c348ac645e701094103e8556485806b886c38371c218822ba084a2b1e08028b764567010640a988baf05d58c3682b222b1d175e0bce17370d760d750e1b46bb06f8832a019482162164216742d7a085210220d721bc60d721b9a0c32861a45d50c0f8204217050cd88cda1aad099a134d063c4833908d86b78e1f831e22b380c8c2d7a16ec863c456702d790c8c0654061b21865178c425e12ce10221c0c089b0c25047e47c303f7c24242dd90c7885fe05ff061982d005b88567037a85af411f90ffc07c503f9048485ad106f82d0106a8200a21680862207e0b728c36430d219500cbc326e088c2bba0944269e1aec1b4a08fc87b907cf8484869d23338695c2a685754195064dc17c05cdc19b0204418f11c3e0b6a1937047e47ff81ce40e7c1212124c16e2150e0a9b20cb0d6f070f8c9b823f216e920be048447ef03f9c2e0c16e90f840f8e0b83047e47c781fd0242411f91f6e0f770909047e47bd01f8824242dd917d405f1173704014457210900830207e08028b7646c3836680e0a08ae461b210600bb004d912b7040145bb235b81bec1034040fa106012ae08ae45cda3639179e0d7b0384061a821204018200a2dd909740976040fa2e6d1af48d7b1bf7040146dfa1b891ade06bc06b701b18115c844c0443081f8200211f90ffc07c507d581fc8081084844334a19a867b411f91ffc07c007ed8484831e21ff81ffc100807f703fbd0ff207c103f7019800cc4326e0c7887fe0330833180cca0ffb03e303f981fec326e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18587 22682 == neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18587 22682 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)), ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.upC 18 0 [22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 0 [17, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 46] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.upC 38 0 [46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [45, 33, 57] (by decide)), ⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [43, 46, 10] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 39, 23] (by decide)), ⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), ⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 2 0 3 (by decide)), (m.bitC 5 0 0 (by decide))⟩, ⟨(m.bitC 5 0 1 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 3 (by decide))⟩, ⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 50 0 1 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨(m.bitC 1 1 0 (by decide)), ⟨(m.bitC 1 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 3 1 1 (by decide)), (m.bitC 3 1 2 (by decide))⟩, ⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 1 (by decide))⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 3 (by decide))⟩⟩, ⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩, ⟨(m.bitC 41 1 2 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩, ⟨(m.bitC 45 1 2 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 51 1 3 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 2 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩, ⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 2 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩, ⟨(m.pairC 21 0 44 1 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩, ⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 156, 159, 193, 214, 249] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b43 b60 b71 b77 b78 b79 b96 b107 b124
