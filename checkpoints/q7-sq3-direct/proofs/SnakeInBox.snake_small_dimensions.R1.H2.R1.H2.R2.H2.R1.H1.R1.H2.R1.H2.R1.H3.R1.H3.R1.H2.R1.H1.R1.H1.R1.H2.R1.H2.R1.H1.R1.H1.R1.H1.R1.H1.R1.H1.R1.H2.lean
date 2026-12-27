import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939949187) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (leaf 8247209713667) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217805837)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447385737))) (.fork (leaf 128104984289417) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98530627489893313900199942)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 57729259970569) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035271) (leaf 128107132035269))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 51132727140365))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 47834326425623)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 141302345474257)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (leaf 57731273482279))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856913489))) (.fork (leaf 62129856716849) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528440295481) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (leaf 4456879)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))))) (.fork (.fork (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 13825368142)))))) (.fork (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 117661971955796) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15033327712))) (.fork (.fork (leaf 16309289056) (leaf 1990763)) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1f180f3404fe07ef81fb81d440f3303bc01d4019dc0c9a03ea16e101f540fde03f023bc8cb0e0fff319c98cfcc69c3c5e1224052a07ed01fb81e6615cc44db01d400fe0630745b71911d1b04867e069184908cad2655f455b82ac80ab404bc02ee02ed80bb40760311aa3b0cc468d74cc8030b6e3184b911daf840d7f43612792019ee068031c2234cb27f83ea8c3a68b6e3184b911d182e060e30c3835fd1b048d834361233dc0cfc0cfe0340034681a9606aa06cd0369c1a460da306a5033fc2484224d329c994e9140c3808711aa2e0816fe076472060ecab289e535852b87eb90f748b82c8d76517728001ee91ecce5096cef02158a08c07a862d7226a815140db30271239dc1bde900606d7015711c040704029b02828853aa3365cbaa31fc11ec06544285048e83af388d5b6be8856c96f0a5a3285188d517040b7f325ba1d911d948856c0e165000fc10400613f2247dbb9a0fc34f242237c11c419ff6ead0440c96f04944659232cd14ce0534053503e180f88e22f43b022e0816fe0b6e0220028180b3407c847c9b8c25c88e8c170306035fd0d808d8246c1a33dc19f4067e067f01a101a7e0d4b0355036681b4e0d3306a78354c1a460d3b06d183528248464b9050383d8914b464c707b937a40190e601c6b4e978c8a09c1982acd2c59306d98371c08d0a27046f7a1be11b5c06d80382066b9135c454f0a456402723da24db24401f50c612e4474307035fd1b048d834361233dc0cfc0cfe0340034381a340d2f069f8352c0d540da70691834ec1b460d4a067f84908c9128b8205bf9861c449a648c03b223b291d7ce40203af38c44b4bc8c4b3195a2a4cc8135696b95257c22beb5ead87ffe394845f19158c8d463097223a305c1afe8d83467b833f81a960d4a323915cc865938074bd488a9302a002a0c138e06604633231085c102dfc0b346187112698d501ebee4020f79040047ff82aec157e0fb342020203846a48f634471831a8168c8d7246b9a33dc19f4069003410346c2484e3761ffe61f831351910524848d224691a33e80cfc0d7606c11911d1f668b7f3206e44691a2e309820021578157e0fae68c20f73820023ffcc86e855e055f83ecd16fe059a3206988e71b3432c9c6128c17030708d151afe86c046c1233dc19f4067e0693834fc0d540d5a06b5036381b4e06a206918368cc81c15cc45c102dfcbd52059a30c381ef11e968f7a4d01236b80dac635807bb378e97e760c4b033022a1b195c5731c6238992c8146404154f0a9306592e255150c066043191c118539853af195c238ce27432cd1ffe096631f7a331c0eb0078007cf83eec1ff8878e7114a12f017040b6e076923fa9c4018c261ffe63dd475303bdc0f9407d807f9a3c59c3a884bc05c102dfc19dc052a0765a3f8d1fd6d7c2aed50fff3114a2db8c79a8530074b03b8c0f840f974785a12f01704052a3184a1d81af841f220800892747ff98ef5081408d30235024cc1df4b7c70769b8c2c0978076e43ad214a2bfcc249d19648fff31d4a298814c6074a07c103e591e14e30b025e02e0816fe07b0475fa3e3d1f2485282bfa1b8e87ff98e040ea80fb3078ba33b8c72607be452718e5c1ed6e30971c617a910ecc854022d4b82f83d643ffcc3f045a931c6076687ff959a51b660ddb22d481d990a5463096be108d159ca28d7f4361233dc0d000d0e068d033febeb41001c61610b9425e1830017040b7f03762376d1b5c0db306f783958acd2460602712265cc6c6db6331b5a204819dd8d8a19dc040071ada1578157e0f4e47d738c847b9c1d1319fd6d8cc6b68ea343a923a3d0e90dea61d27630970c38dd4875f420091784d7d146d9de66824a359a5b3bc0db306e38376ef38d8d1919668fff066301d600f000f9f319f8ffc87ef18d051d4c0ef703e5630fb114a2e1cae643c49170e0faa3197988a50fb18c8a7f166308319198cc0c662630c47d5159ab0ea422083c34220878d41251093c0e8a45c3e2298493a32c9154e8a720539824d90cc08ba6b51508820f1d07fcc61f0540047f146110d748d7646bba33dc19f40680068d01aa81a8e06a8024722a9d707379ce156c626a200d0fff03be188c47f9c3ffef19c1568c3f042e60a558c1a11041daa1f55875219dc5b84238310d202b98dd8445e1232cdc58885f003170317818be0630033218ba5b95211e7025b15ed8ae820fd664781251c852c8fea43e030a799ceeed4e1da48440025e01668140c622945bf82e081fe48fea6bef95d70699443c96bb0a36691b3686ce467b833e80cfc0d46036801b501adc5e4203e02295cc58a0f5e614f238291c1686d806d9836bf115c3fff15f43ea8c3a68b7f05c118af0ae823b1e21f6e265165f04944659a22f8140c0440025e01668c51c85340535029ac0938066207c9a1f21afbe575c1a6510f25aec28d9a46cda1b3919ee0cfa033f035180da006d406b7179081ee48a572b34a36cc1b8e070007330233dc52656b10f4d09aa027d211689c881a04342d0cee029511c1886900fd76bae04908aec288560503189fd15661006713508ca47b3d898114b461f8311c81fb187928d9a46cda1b3919ee0cfa033f035180da006d406b717908c4d4626407a5b89a1f1fc39ddc3ec1cf2c4c4626407bb2fcef11bd59a5229788fe1ffe0588165f625e119487b48493a125187928d9a467b834a81a8c5e42312008ca41ebed66946d98371c1bb6070c07218393c119e84686f2f222ac129e094e049f988d10ab8893642e9029fe8b14febcfd7559a51b660dc703860390c1c95665aa3344606bd530cb25fd70660adc2076286ed8393c21722efa1e2c8b87c3a90fff07cba1f381f4588261b8e0ddb393307f030ff01f181fbe07ee06771881809fc0ea203a8057311de45c893104983a41e6607d402002249dc30c88d3023503bbd77245e30452597954c3b4e1354297012d89bc75fe61dc60f2703e161d484fd01d400ef00f3303ea03bcb0ffc14aabe143a8b0f442ca81de404fe03e3187bcc3e257321bb686ee46d9836d81cac1d14630336f182cd01d0b0ed43f7c1e6661e703a801f500fdc077830ea15cc87ff8220c1d0e0e9a075523ab80b300cee074fb72a4b8c857446db8986f83ae03b081d06075a03b403b381fb40f8e067718619165407e042cc186b9149605500529832680a540a5205279870575c2cb8170d7e130b0df01e11ad5f6bae12ee5e1b480321ce91cee8e7a46d7036cc0db80dd206d9037786f063b3e147c8f5f9edf510bb0d5a25dcc33c3c4ac338619e0789214b811045e3068bc28d151b04867e06918eb8530df421212246118c1b70ab3055b040190e748e76473ba39e91b5c06d806d981b701ba40def037b036c81cac0dde30c4a244b0c1d1818764d359e182f8046c304891203f03846306e585f91564097730700f0fb0af983781f7e8f0f5da68f8591b660df2072b073b019345aed42971854d182e23456bf0036090f50867e0691861bcc2c26163455b040198b57760ebb129ae7a1090a520527ca4484db03268c29a5aed4787a14b8468a8d82433f0348cc2a68596abab07626f1ba21f8140c57b50cdfbf62af2a984d81d6e888202971351477225d6062e50e0210ec8e1404c38613caba12154015340a4fa36323454307035fd19ee0d8e06d3d62b82cb6131b096345e1bc628c17bc9f5d50044b1787ca06450fea20f0cb24525814b88c4c8a5a28bc23c4d9bc60f0751a2a31a81afe8d82467b819f81b340da706d1819518c4a73561fbe60f730801844c1f1d724614960558055903e3819dc5e550767181e110ac3b2644df01b591b648dae06d9838580e4c0e771d70e047824a232cd171605c60765a12f00b34601a70558bbb825b183bd0ff460dd03f421660af92d7adc0450cee07c718399c1d00fd242cc57a4855960e082cb1831cd69d72a4bae48b2a3070a2acb06f583790ab44834c03d3e240fcd0596bc41052a07d503f7c19648f8e3039182dd185c07fa07ad21400c1720ece44ff812d819dc60c0248983f490b2c0c5246c72364d19ee0680067b01a401a27444e156410b946eda36cc1b640e56230345ad825e033baf2ac12511966e09e45c5817189ca660a70677182a41d96ce4d700d21c994cdd181ab95257f50fd10966025e0fa511d968b2a02cc027fc0fd0d11eb4c504fe0677182291564055a085ca1bb11bb68dae06d9837bc1b640e5630479308dd7ecebf58c0c059822d7172a47a95820992265178460b972a4c0220f76452bdc929c04181e0a30a5e30475da33a8200cd178473ba305e2d7c295c19dc519d6f2a8305cc0223afa10ac0440c0dd427e446f9ae2b032a15687010ce533034214007ad433b8b9523e2493ed3b26436b236c91b6e8dae06d981b701c2c072606ed839dc1cae46063023a2ca80b3004fe03f7181451fb442e61fb410062f182295c19dc6048076323dd9c0232ed6b9523b1ec03c60220b2e278ac2292bb4d080311bb0905ade31052d0295cc06089ff0551815481d9c0ebe476521d916e341b8d4d7ca345b01523b391fdc8fe647e9212daf1a433b86e34493b51a2b804484fc87bc44718f5f824a232cd171605c6af5f0ab77ea94e65bd490a3b5c130a3a822001668140c57af43932393d1b5c0db3036b5e4d8493b7e0d16dc0c2211a2a18300b7405bc06510327c1afe86c046c12360d0d848cf7067d019f819fc06800342034381a340d3f06a581aa81b4e068606998353c1a460d3b06d18352819fe12422fcb8271cbf445faa2fe3a23ec08f809160d9f824d9bf9248fa0553a28bc0a180fde2feb03b481d860762476321660ae9f5f26097807f02fe8b7589af4343babcaa07a847e123d991f7e8a5a059996da62eb42a4c14de6e4e0800dfbf4549828ed147cb83904d32108048d432c991f40aa745418198146200a07132b22699083c48f207ef03b1d097807f02f59a20090880087703e90dffc7e1c479cbf4c5e024549dfa38200223ec08f92ed27f8ce002124e8cb25c043780914e40a730537024d90cc08a07023e37fe82a00249d468a8c9f06bfa1b011b048d83467b833e80cfc0cfe03550353c1a460d4a0553a29b8140e2190225504004493b7cf112cc0ab202ad012f021728ddb46d9836c8bea2854011a2a1838be485ea406bfa1b011b048d834361233dc19f4067e067f01a000d140d1a0355035c80d940d9a06a78348c1b460d4a035c033fc154e8a07059d17a08bd0c853a049b211f0123e848e420908e7afa128d151afe86c046c121b0919ee0cfa033f01a001a1c0d1a03430348c19ff7c0a1d9e0ed2075da1d891d863b268b5b5efd6f91b7ca4be54234546bfa1b011b0486c2467b833e80cfc06800687034680d0c0d23067fdf03825b380882a017c910a9c096a1c4aa345af525e9091a2a18381afe86c046c12360d0d848cf7067d019f819fc06800687034680d540d720365036680d0c0d4f06918368c1a9406b8067f8490816745f0342a002a9dbd480a07bd1138085b7c2479c11f6047c23d2c77d82002249d468a860e06bfa1b011b048d834361233dc19f4067e067f01a001a340d270355035c80d940d9a06d38353c1a460da306a501ae019fe12422f65223ec11fc047c040ba2ce8126c846e213f2209cbda20aa76f52014e8128e0b43bd0d0cb2454982a0c146c1ed843302199832a41001124eb6f8048fa123910ac0412040ba1080bd548a930541024d911be08de050389959190e0c9b247d123c81fbc07f02f58b6dec761d7ab53c9007e65f0287e091a603f0d7c483f3ebd486c260b3404402db4de608471829babf54249d1964a34546bfa1b011b048cf7067d019f81a3406aa06cd0353c1a460da30553a410c14de066051a5893691a2a1b011b068cfa067f0353c1a940a07bce75e820539832c90cc086360641865482002249db6c2de77441f8122808f80817449b2209c128e2d0e0800848e532622388d85423f8190e44aa1c860e4a0727839dc119e8468480317979126e094e11dad69c86f9039583a2884e244c7813211c0c8d9046c579660928893e454582588b2ae15728b5c8db306e38376edb6c1668140c044028c2b792d14975f221b660db20401379145e142009178484400837236cc1b640df207138395a30d4100111fc486544710238c102e8a07021046118629378bd14e653ae1ddc076245035e3082cb5e1e84410f17823e2d579faa37ac864d5e1b82002249d19648aa742a102a189b348936433022f98112e05ca0817212919c1a2c6a096d749a112d584216e4424d235957eeaed622158bb9007c60200233b8bc0c8816079596e101e5cddcb03ae227fc906a8b2a02cc01e6135e684b604410f0387ef81fb8bc0007d4bb0909276bf68aa782bd013f810048bc26ef5a2ae80ac00ac203a601dd0bbe4d7a16e548220878743e9d0b3057aa64192305c1b660e27160d5dcb03a801001124edddd42050234c08d4075a6bc9320d50a5438006bfc4e27aeed923ca41ac3b1d0b2c07d425d9a8d151afe8d824361233dc0cfc068006870348c19ff1fba0b7440f70921059a1d7e2519a419420091784881f04bd0130013040746076b81e500f2c0f4207a396e1019dc0f2f4220022081d74878262b6972a41e64c8c72bb5b20c9182e0db306f904e0aecba25e80e8c0ed703ca01e581e840f472dc2033b81e5edd9d44ff92f110b343aea97888b2a02cd1231d1d74dca9b8d30f332eb017588bb125d8447c101f681f740ec247d1a33b80c205b5627d48786845f027fc19dc5d6b6eb696e103f04305c468a89c646bfa36091b06b6f1067b819f819fc0f6646a581aa81b4e0d2306d18352a8234fb157b843dbe1f11b5edd1a2ce0ecb3ce3e8ebaceb83b03c32ec1c7d1d6e101f8e0fca0787b7032d76c2ae8b7081f4a0af45cf92e929753d1574074c03ba03e0c1f6e07de07a7b43b9ba4089fb02cb033b87b7d5756ba8a5d492ea521d11760c3a0e19dd751e1d84bb060f0d5c952e94dc9384ff833b80f8c07ee0200374c910240eaf1c6128d15182e0c2206bfaedfc19ee0e9e4681834380b2d578e0fa80fdf04db1421916545d2b44e5d83cae9403c19b714e3b67b7c55d57bf9511eb0170cee029501d40ba3855f6440122f090ac00ac2b95709ff025b1744d1574077407c183edc0fbc5ca9a1dd5cfc03ea145e1182e3b7f03f703f7c468a8d7f46c121b0919ee067e0340034381a460cff03bc172a423ce0f52684322ca9f11c3e080f980f9eb9d709e22e72a1d281f040f8303e603e7819dc5cee6afa227fee75c3c2971da8c17b86d052a025b145e19114a34548df06aa82002249db970840a0469811a811ac093203ba03bec1dfe080b2e42833b81da6dc950295145e1a30a0c17030608d150eb4c5ae46bfa1b0113fe04b606d9833dc19f457f94355034cc1a9e0d5302de016e8193e09a60779a3bd94cac0edf45454d90840122f09b94a8aba02b002b080e980fb703ef143b919dc5ca66e5483b0d70fe67a213fe0596025b5137ae3e0f0e83f7172141fbe07502e4901e1819dc5c9344ff97254a10cc913059501e21b5d65c64a33b0a530611519da8c28eb7ae4814614763c27fc096c5c8a459501658af921f9a0fa972220b115f26922607e6688f513784890e3b5b8d88c1705e30edfc19dc0c222e36d613ae3622f3c0bd00f4207db83ff4193438ed467716e10182e0c2207e3b60ed76fe5c348b5d5bb103f801e6ae32c33b8b8c85b710c37d1b387d55c6091a2a36090cfc0d23abab5c0b1c76a305cb8188400424a232cd102c097b025f025f812fe075c44ff96e101e5cbb7f22d721e611b660dc306ed837dc0e00070c07218393c1cee5c1f6e10024dc399c04e42e1382258199489d34665814f81a7e855c467b9d7c9dbf826dae17c36cc1bb6070c07218393ee10516b91b660ddb03860390c1c9e5c2006775630824a232cd151e055c5845212a019cd6992a1ad462e8b5c8db306df0370c1bb60de606fe01c001c1e070c07218393c1ccc0e770741138cda1c4d0d628c3b97c84db5b8a824a36f741e665be72dfd16fdd16ac2f0b2ac90fca96dd8890602aa024f954ba86ec45b3278c859512a8c7f4edacaa044b8181c018b3a471f65b8346d98ecf8151c0df703800383c1c9e0e66214636d78e67c1251126e3159460b9402cb7bc5b9e2811236cedc4423aedcfc125175e4b8142dde96f5d126ec5260928dbbb5bdfb6f1c124c84926de2a240c127c8ddb46ef236cc0db80e562436a39e9c55c3749afc73fa2100488ee020821b5975c00dae06e90d0582494b5946ebb402e9c668db306d901ba81cac4e254493212496eba51814de90f3303f816e9d1574079622e08ec181f4c8fa34595bb1b83cd16e84b7443b062dc245dbadc250ee82c403eaadc653fa04934125114ee053e04a5824991ba48dd343752375d1b5c06d806d981b700e7407340727839cc623cc1c2136c4b8046770272eb1843928afce8a8f193fb7f182bd5b5a840121251127cdb7a46eda206c081c0db3a045387f46170494449f21bb11bb48dae036c037481b9e04887d1b0d264e3ea1a001b4c681e092884684e58a253ad34c1558200c86782b2d039dd3b2b16be149c05281ebf0a4e2d77c27e8294397e824a232cd0a7c0cd79db90c9a0677018401e676d5216f404feacb70cb247ff96c9918ac0c570316032f81d5e0eb2077f83c081e8e07d003ef03fdc1ffc0ffb6d9c03c6d12ee5b3a03b43171116dc35e46d822de784ff82cbad0d414a816f4142b170030bd81b3486ce46cfb348519ee067e0340012f019ec0688068f81da1165d463619648fff2d7fa1858197e0eab075703bec1dfc0f4207cd83edc0ff40ffd02f102f28196e0cba07fd36c300f18852a05bd16bc0861e89ff1d9d091204bb96c09117c45c445b70b72d6bc4da6c27cd51e48767227fc165d6802b5f60fff07eda3f6ad76c24480a540b7a2d7803b1d13fe0b2e025b01d406f882343a2e108bea2e3091f44711b1183f035d0ed73c293c14a4243f6d328f0787c7013f81e248ea20779169d00fe007502d6e21dd01f076adab58a8ee203ca03e68b5a08b2e059583afd1f14c5a145b716add6f2d6b001d7edacb2690b40216f2c2db80b8405c007c7a3e49385618aab56c8ed703bf16af4b44688be22d0a2dbad4942cb87f7c875a6b2022db8b4fada6c9f550faa2d4716a3d16dc0b762d4ca22f89e681a4f2d539402037c88fe70297147ae8124200917848c4a0260026081e860bda05ef03cc91e3e852e1f0b214001b66e68210048bc2429716a45b524898207a19140a8045a7d83b223aea803d5926b4a42cb8b5048b6e2d3691a2865921b011b048cfa033f036ac1b4612a20cc1079a07ef13485b4f44e369c81559d47f3a2dda79343f789a42da76043f1be68f158e2e8763c2ca80ea007f007ef01f180f340faab40708be8b431006671b2e2f873bc125147549d0d11da893e87ed5a5e84bb82e1c2ef416680b300ecb689b87e8aceb033b80ea05a3144b302aac217284bc04bb837690ddc86d806db037fc0df807e04308169011dac07a203ae23c0d0a540b7a043387585135409cb0272145862cdd68e917a40eff03b423c6d0a5566f2b470d9e70f0d5a35650fa2de83c6538f480a40f1242955a0c8200367dcb4005a23440b01e881e5c86102d13a2deab4fc3c0dacb68b6e2803ade983f0232c90c205a1245e90315c0c580eff03b4367c4194c8d9a43672711d19ee067e04314fea83ea168111224052a05bd10148b412564f12ab4c4182002249d11a6046a2433075a878935a5116dc5007ab3f0bcf02f403f1da04e8610250fa2db816f450070f1908be03f703cccb3cc861007efd9ed85b702de85bced0081e3759e46cf381e1910fc38ed45b7565b85bd3b0387e503e8c0fc0861028b89168516dc5596ab3b0e164386236b81b6606d60729837c83b2b36560af4566946d9836f81b8e0ddb06f1037981bee0dfc038001c301c860e4a0727839dc1cfc10b92ccb166fd1e7e07a2067759898677166e41fbf66265c008d9a4a12cdcd85e783aac1df60ece4d69a36391b268cf70340033d80d200d130c37966740f188b872b1ea2208b0768c17053b0262c0ab8d69c44e322a28207489cab015052a08f3922b575d40b6e07e9216628ae41251b31e055c6b4e22a2c127c85d0b10504944659a29dc0a78093e48a559578493a12511966d8ba429b0155014ec0a77029e01390127c8cca44a982eb819b459216c9e9655c0eb80ec203ad03a0c7b7c09366cb7960ec75bc14a824843ae1020034571177c8b6e05c102dfc171e076447652237c7c7ea34546bfa1b0919ee0680068d0349c19fe048e4f6c1a8c82cd14615088008cf4459811a1177c8b8205bf8c75dafa2d7cb458f836bd1b6e8dae036c01b701bde071207110395c8c0c05844271226bc579c3cccb2740750b24d04004493a102811a6046a1ee1160f10a5404b62bfca2db80b7805ba28ae23bcd1dec85982acaa3bbd1156aaeeb248583b1e25052a025b01f52bfd41001b226897b04bf03a2c1dac0f1e62cda26a809f488b6061f01d7138f0314ab1d858f16c849642cb21a052ab20b0ec26c838f4e8741b641c747c1d691db6859a022019e5ac80a8d151b04a302a2ef58f4075da26a809f4d032257b030f824840c534553a36390a888cf71aa5059a0220072c47a9d60ec1d6e8f0642cd01100cf7d6344b0760ed303c301d10124ed8dd2b1e83c198b36d0320d2f022ac126c986f703309276b1808d151e0c8d7f62cdb40c819ee08ab049b261bc1a1ce066096c04004493a14a8a338517703ea08d140ea058be4469811a81db6c86562cda697816dc4e0c4455b90291a28479cae824bb5a2b9049442ae35a7114fe0a8a05458332c1394093e449f81740b104589d6c3f03a3c1db60f1e07a7162790a5404b6289b83d490b30515845c115cd5af841eaab12e3c1a1d768ec2074181d70b1280eb76b1ea305cb01558c20a5458860dfd8fadc0ec88b82047981781a33a895242cc010f80b04580a114f060e11a2a53aca09e35fe0b34518545df22dfd93fc1001b0b88c17230321d401cae86dc06db961c9097c097e076b1ce6ac37212d80fa80778aff7040044012249dac7a0ed303c30f6f87b84186f049b242cd115e08c344470208c12a4bbfb423c1c22ac05161640fa9610608008927425f025f81d160ed6040381018700c9c8b067b861bc126c8d030687022bc216690da421b21a890a541da1467d0368a82d5604cb07487501edf061bd1da6d630ac7b58181edf0f708b0648ed36bc902e1cac60ec12080088024493a2f09126cbe234457821581186888e04118254977f688ea023c0107808208896036b236dd0f108dae036e065601bde0e57a36b04004493a2218110e3dc2118704004493a12d80ef057fb44430221c7b849992a91d5f8a09288cb344c5813b913bc894a0669028ad0e048e0646d701b600dac06f81d93227082951422df62d5fde485c52411a2c8d152920123a0b315f260d548d57467b819f819ec068e08f3d1918541024d9112613aa11fc054008f9048e86ed81c301cee504a8b55266e6ebb0596025b5129828045a38921216e80d208cf706cd0195919568c8203211e2582dd0479c6df0c27e63751ae286e38376c100484944467afb09848c233d8582c2461f1d5f1e182f45e2af8a855a7d3b57c31e4e3e8e855b3e9d82de08d151afe86c2467b81a001a340cff08f38124111c51df66ddc1b0a19dd5d220daca6530249224999caa8ab69cbd0bbb455b8bba8393236b80dacec9a0fa857a244bd01db01e4e0f2b2ba795d25f4743eaabd041100761d5dad14960a9f02a802a680a540a53052782948af20578a6bc895e48998f478a11043b4e11043c2e10048494440f0234812760e86a3bf079a2bc2947891da689777b9d0802424a232cd14ce05340535012700cc40f0b47b923d897ca809771f46a2499208289070485011d81b66041047250393c8b268ab602ec0bbf87c757648200216e88e0c43481b7c2479eb2ec1e68aea00ef2aea304004493b0a240920c1d4123f06904691a33dc0cfc0d8e06cd0360819568656463387b4e2d941d42ba543bc8769c8ab71faa236cc1b64ec9aa33a855a7d2305bc248b816f08691331aa3663a7e12ee3c4a6f07467616dc0b87238310d20ae7256e403c703a2ab9ac12d830dea3544e84569685b702e0816fe0b87238310d20ae588e862b72076a82002249dae0888860443811100e8c0e9603a601d111d4687526b7290f25ad588d9a436722ac821728cf7033f01bb11bb68d430344036b81b66046046f7836c81cac08562b34918188b460e93427123a3d132e0540206356e4078583c380f0423546b4b2742087928d9a467b81b40adca56944559042e50dd88ddb4377236b81b660db606f7836c81cac56691d93118180f0889c65b788fe94783c156ab6fc10016df091e72663159751a141d40adb484b607999599eb54c249d1e6656932690b3949ad32c3c94e84036690d9c986f067b819f8ad860daa06ab86b05ad1e8c82062102a18154ed6b40ce14d2145c393949ad32c3c95a65036691b3686ce467b833e80cfc06d0036a035bab59c2e98a3cc14001e0c9bfb513d563b8803239dd1b6759a6ad3c07502b4f810018e0c43482690adbe123ce4cc62b4987920acba3f0eacb63cba0ea15a6a11fcdffa1966a792acd30f33accf569645c3817007e1c3c3d16fe1e2a1de55a4a165d278eacb60f332b35cd218493a32c91e1e85c00c3923f0d69941d0821e4af8fd1b348d9b4367233dc19f4067e035d01af81b1606d0036a0355c1adc06606b1d829cc0c6406685bc72742544940b93030003008126ca24416bd07e045c38f1286d90ec9a6ca410019a42c70621a40dbe117040b7f08f3933181fc4847e23d088178799d6528659a1b591b648dae06d9838581cee1006395d07d403a815936b1f414a886915906165c50320e1281de2b21c1d580efc4f264597140c8384a186f0874488b8295563fa2e2075a8909c1f6a2e20ec7844102e1dc76c32c91ffe06605f9d829cc6f1cbf9a4597a18801726178456450c17030801838ac548b870fc13f3ba08f56134441073b10eec074e07d183f281f8e0f8706d928d151b660d7f46c121b0990648cf7033f01a0016540d0e0691833fead25581d16540fdfac11054e0c37a1a410d248cf7067f034fc0d3c8c320fa957ea1004c83266a2836cc0dd40dee06f9039588b5c3e8d4493213899b2b40a6aba855f22afa81d8975c3421aa30a1f821f0ed1851d7f09ff03f708d151afe8d82467b819f81a060d0e069f8348cabc655e247c3aedfead855700200557640eec07a84c379442ca1168a4f0529123ca5224edfcabac0eef9add07780c37d10b84f101f81a30a3b7f03f701001468a8d7f46c1233dc0cfc0d030687034bc1a7e0d23069d83b1d13fe55bd420102028086c449a13fe55ab2ad80271ca1a08400444b013a9a102854e053702629100d441e124e8cb245310299836ec3e2a124e8cb2454d02948ab4a8a668b7d09c78b7d0856043f01d8913fe186fa91b06101ab3cd2183081348516f40b7603b223c4d10fd4792a0103c4a0bac0486279c05de83bc14b491b660dbe06e18371c1bb60de606fb81c001c1e070a0386038c81c860e4a072781cc01ccc0e77073f03a08a7968e6e4737a39c91ce68dae036c036d80db806d606e7037ac0e20071a038f0394c1cb406f4071d037cc1bae548c460b83bc809288cb36aaea14c014ce0534074b5484a8f801f18a97207502a7c83e8c1f940fc70787b55440ec489ffaa5f0b330eca945504796cd951b78944e0aa8405de6aa1b3d11173605ce053f2938859dd54082eb02eae9afc32cd1766553b06652322e9ebc200909288cb346610174019ae37f142ae2257809603977420d547e8625022f8096c0b37424a22f091966858828a981ea1a2a888562a87a2e68a7b405de42eb02eac76d4c6aa289a824f919948c37058d8314917c6c88705a7a30f809ac0b5f862b0802424a232cd167654c6066522e780bbc85d6049f273500ab88a8a28c1953f109ac2cb70270220c820842f0917c6bb798aa10fdf2a73a27fc0fdc0f124433812d80fa81a7b46bfa36090d848cf7033f01a001a1c0d23067fd23f827f1538c0fa854d11e250cb24617018601d9c9d9528aa09c714796cd9507ad2265c098436f107bf21ed90a800a6e2a1709ea8d3da35fd1b048cf7033f01aa81a460da309210681ca9883b1ea6ca862271ab1d9528aa08f2d9b2a36f107a9a3d9d1eee8a6e02a0014a0553c1001124e89fa050301400a9308c1e060d1529d10240887075583abc0e888e8348d9a69ed237c343a1fbe07d40763b52841e0c878c37430cb24433812d8a932861807ad31aa8a0506d86349c3d4e0e9c0fa307e503f1c0ec48f0f4d60a12d8a26a48f26893d1529d7548f2824a232cd0ea0548042980299c0a680ee603e101f400f88c4d3a6070ef2027f547585e128f2d4e3888cb44552263817c6864603050b6b8659350ed17a40c57062d832f81f94cd2168f80429c1e368b7703fa351593b2a0a06245d08f2d4e38cd9503d7213086de2099707bfa15001edc8a4e05370285d593a6c7a09288bc24659a1da19e808867025b02e68a7b44e2a42ef214008d5405d605d58eda9127c8cca461b82c6c0c508be3644382d3d187c04d605af8c1683ea13485a85e885628f80429c917407c603f0350c024263c4a220e3d4ea85b506e8622350e19648c2e030c13fa5214e0d8e467b8350c9f0e8a060eca922884e38cd9507ad2265c1efc854013d50802424a22f0919668c4a29fc139c1a3e010a729b7b3d0171fc0b9a29ed017790bac0bab1db5224f919948c37058d82f8d72e08b4f4323023c811e60b5f02082265809b004e0460b21400312513500fc0d366424a34fb8760485d6049f228183b2ae19a10048cb346610322c175605de67a2217380a9042cf433a2103017848a060eca89c71214e4d9528aa0182026d432cd17340c6f39a1049445e12d249167609370d16a2da9a6ca8aef0607824390a8c19d21de407e043ea01d40a71e853003e603e78a2ea38de68f80394d0e548f0a46d701b600e1c071c0711038f8a7420f8f45bb93485182e1a7b4657a19611afe86c246458323c19ee068003dc34bac1a1c0d1a067f829381d7e9213a31b08024659b4e441994bb02463782e6c76dcbb6a4657218500b600b4f45a922c6c08382b7e19162709a67f0cb36990a305c214e861403090394d0e548e5746d701b600db8070e038e038881c7c0db729ad14db8a60651f029b7b4cfc1994bb8a1d8133d0117360cae42d80eda916362d3ea5d83c4a117c0b330503076548b88b99316b294d7470783c4a10048c8b05d582d9d16d4885215e504946842893e824a232cd18954d3609288cb3462501f40a3e04d21478da2ddc0fe8d3364599828183b2a533f06652ee2876048b9b06572175876d485b0049f21879169ec5a6172eb06e864582eac195c85de67a222d2852028b6744858af2862501da113fe0867025b138a90a00532b464582cdd90f232ba09288cb3466533d0177143b0245cf032b90bac4887127d0cb24659a32bd0cb0864606458323c18c452eb2983a316818b607d003b4345d4a3e03b8a0665227fc1e3687f4431c0219c096c0b7728b70f6ea981945d4a3e052fd1e250f9b03b02e64d13fe05000d2787a68659aee2819948638297621fb834f68d824361219f80d000d23067f849082426524444ffbb639c1e4d218401232cd140c399328ba8e37919949d950729a18e00cd40c6e0669836b80ab8a95306f3837bc152484e244e32e3b013e40996420d08cb86d901ba81be40e56039c013f808008bc2691f2305c713c0caf432c21918191e0c6205f1a31cca5608abb055f83ba80f840fa347d5a3dcd1ec6852628f7147c01d8487864433812d9c20c32c9a53c8c5a062d832f81d5e0f0203e803f290fe88f6e68f7147c00ed08f1b4433812d816ef45ba1964d288465f83aac1dfc0f9b07e3a3f991efc87b64293147b8a3e00ece43c62219c096c0b770471812418d7cc9b10d1d0802424a349d108d808da074301dc81ddc877a43b823b798a941a7b429301da90d848b77047181a0070bd09fa124e8cb243f0269ed1afe8d8246c1a1b0919ee067e067f01a001a1c0d4b06b90348c0d700cff059d149590a600a62029903e3d0f7087b068f8014981e1488e30a19524d442b02bec15f452500909d21683a423a8d70ab485aa494912628f70e83a9239485939d83c4a248451ee291f83af90ebc8764452702ddddead45748d9c1d40a4108856291801f101f460fca07e383e1c1ddc51ee280681d8991e63c3ea44e8eea07c101f081f7451ee28111403434cc1e1aa440521f478101f409a42b96e2806d1ff877f51fda90d21dc88a92d20c6479b81aa90ba219ca3dc3b1ea41c10a728f714088195e86461de383add35143c1a0a60500d1e150802424a211b0124c1daa1de407d428fe947d90fa00fca6690ae5b8a3e007f445bb8f1b87cd83f1d9a42b96e28f803f9916ee1e32a3e68f8e28f94d21a8f74e70a8f783c4939d9403616ef47b23b2a0a065857396e1faf1cec46d9278ac1b660e7708030deb1832d3ea59c6d34860af4075003ea147200f088e8a03b503c281e36078c28c283adda3988db306d9037c81cac3b2623030ee449b2a855a90890ddb073b842e4200d211212ee088228db23ac81e040f6e6690b35147b9c3b9122e5127450fe88dd642dc036d80ff087149aa30ea2a36923e809c50ef2a36305960e3ed10b865933485a35486181ee71381c8b8ccebea34688be28d2b380c7b9cca0a9c0e3b9194c145c61dc8917280ec885b826aab050a7064d21867b274b033e4394d1cac8e5746d7036cc0db806e206ed836dce4cc1001096c36f85c4c049084ff812da449d461c124cb97c281eb96886e9343986eb412f22e3c23f8de8420091096243a0dd88ddb46ef236b81b6606dc0737039581cf4e2da9c5134861afe9d2c0d8106d646dba36b80db8e4060c21398619dc061098f50528047191af985f6049048dca33dc1a369b7b467d029bc0d4c143211f4256e09f488ab061f091bc8d9cefa0463412511966bf5428aac83283d303d5c7ea8f85a17161782214f228a349f23caa224514b48f3a33d919ee0d0e06c75070a889022588d540c52446322ff81a1c8d0f42f5233dc19f405f42815a34e81ace06d006b5869bd368c271e98ee2f0aa24e2345a253054c054f02a88340e9b3e06d1a36990cfc0680067d8349823ceefaa366a11e791890d7f46c121b0919ee067e0340034381a460cffa227054c054f02a88340e9b3e06d1a36990cfc0680067d8349823ceebaa1a7e86a0467b833e819ec0d0f08f3bbcc844b143f8a20e8c22948350f0467b835fc0da023450d2f142b9a0b4506da0550400454d0294ca1e08cf7067b034e81afe234523612c609602a883e253189c786871425a8574200917848560056103ec80fb80fa765df07d286d7036d81ca60df3a06b04944659a24f99c668a8e1cae0c7ad384205de466b8d3e49c6829fa0dac8db746d701b701bde0e57a06b049445e1232cda1868c33061b03f4d0b303ec046d98376c0e000e4f7d6d04944659b42bd19860fd642cc0fb011b660ddb06fb81c001c9e0e66027201781177e8b9f049f22a3812c4e71691e5421a080088c34463220f877f6882604139427519ee0d3f06b50274d75f289c7469f22c390d001ad21a740d6704e38274d1a848680035b500e8200234381a7e0d8e0daa2230d18a488ae04f30efed104c274e468a8d7f46c12f6f87b8541da772320d61524e1f60a003c2e283d0f5386bfa360919ee067e069f834ec138e274e468abdc206bfa360919ee067e03550368ca0da505a154f089606292f0ac461c249d15260542049b2224ca0c408c344f18279c09d497bd18a50d0f4689a33e80d0006a006c9813a909e4314a124e8cb24539829c80cc089364621022bc118689cf115d25390629432c90cb406321b840544824a225bc12e624fa29d6314a19648a6e0553a2a180a80066051268319828b214325aca503546f7a37cd1b5c0db6036b0375938542f095c10229c138d06904691a33dc0cfc0d8e06c108d14315417d04eb52bd8553c41f228b41530d69cb72c19dc061059390fdf07ed502182804256a804140490cf450132690a140071f62ce91c0c01249124c8fd7537a02dbc3f653b60d3dc18409a42ce36028038ed85873af9a805ab594853cbc2c5aca382e716d075007c703f789f3e4d4d030813fb00a5c04005d780e3b5155c4fef27f693ca49fe04ff244bd812f812fc0f2606773acca690b3eae7a942f4e7a6c17a09e988a069fab0a5f1d784fe1867b4e388d978cb286e92375d1b5c06dc072981ce81ce6e2d272a43aca1d75a36cc0e180e43073b93e946bc04f291cbe2281a7d3c14005e162d65273029a201ba48dd34375236b80db00db306dd81b800dd806f0070f038e80e68073e07190deb19e808802424a22f0919668b9a02ef217581756093e445d8332911d62f194d150dfe816c40b5f020822f8d09b010aa0c213ea617353a020a5c0a0671db3aca27a0baeb86e92375d1b5c06dc0729839cdc7d53d7d9f38cf01200d052e27c8cf949c5d33dc11b5e8db24f15a2eae7b2473b110fc4f411b650b9a0e7621b591b648dae06d981c980bbc85d605d5cf808659217a0185c0cbf077d83b39787818a209288cb346ed837881cee3b1f449f2332911d64e6d42c7073b10dac8dae06e901c71bed432cd717486d646d9278ad1b5c0db304650377c1bb60e7727368cca836c036cc08c806f2087acf44a7a8a3cfc0f440f3746770184016e642a203cc33ca5156c06780679cf25a73a4f3fa7a7b39d279ed3d309e96b5e49e7b35e29e7b4f46467502ad80cf00cf39e3f4f29043f4f3f824a2376c1c9f39ba1b660c4a72994f3c27828fcf83084d2183080eaf19cea4f3437cd0b9b05d98a4e10aa812ca9c849a7b46bfa36090d848cf7033f01a001a1c0d23067fcf2782c402e6a780443a23f751684767c32cd9e424f1f4793cf038659a1f0a781d3c741f1d353609288cb3442b13c190a600a6b077183e6c0fa00f93430802dcc9e1e45a10ec111c70e090e4110f4c8f7244559166d39d8a3601bff4f021967061005b9cd21a6a6a33296ffa39de9d968c17277e2184275a43a881fbc0faa030813b6c9deabc9c0fc54ec703a701f101f46077607e503f1c1f0e0f2e274001d890a5c3bb646bfa360919ee067e06870348c30de4edd2479045259d033a1210ad3b3672ba177a1e5ec8c704413b8686bfa36090d848cf7033f01a001a1c0d23067f861bc21d004625df808c683a803f681d440f8e9d7b059802f021c991c9e8dae06d981b581ca60e271bc1bb40840122f099d0c4e8c275a13ab50ac00ac225e007d285e1232cd0c5c0c5f07e5aed4d0b31397e9d504eaa47a3cea6a75333a407e5425e89d283cba10048bc26747a3b5c0f280796040d0206c17bc0f2f646382b4c22928db3071192f0c1d748af38c8705981d92845251b6709e2764b244e0a5c07e042cc45ca85e1232cd1864061a03f221662146c3f781e673a0a769a1cec375707d49cf10db396050b3322e1339cc1b66426e4375015609604249a0fe139da90f41c126c05348616e63bda16e63e4a166638ba567a05e087c392ed43b1461482ef4125119668cc205cd8ec090bac093e429f4526865922a5c15063fc50cc10b7a8b7f26886bc1428a1c750494436b236c91b5c0db303710376c119ecca708d106d64887be3d82800f578c39235487ff83f190fe48b7e0fed04944659a3ffc171605c607f9a3b2d0fc4859a17770bc246254c25a5d9a6cd487442cb89c78852e05bd0f1285bd03b1d46f8b7c11e250d230c37c9b5a6a713535832c23bc493412511bb60df7038001c301c860e4f07330c83849f41eb921e0448a0af5383216540778976b080245e1236c80dd40e1f07118389c1cac486d535aa24990924b75d27098104110a40b0a42fe0ae2840122f090818041c058523048579c1058c2ec326809fc09b626dd937f57d1c4de3429711718d11cfa389bc6852e22e303e290b2c3afe9b98858826fbb378d0a5c45c6650534e226f1a24480a5c3f455dc8917188b944d4526a781fb89bd4cb919753076442dc0fe450c54cd5146c7aa9fe6b1c12519bb28db306ed8393c1cee10061bd602efd7702dc6a10048bc246d90389c1cac46061f9002c2d0b0cb71a456b815b1d93c479e4d9d37249b90beee0fd53eee1f153eee07e903bbc9b863ec60fcd05581ee7117180a000ec647a9270947d8ef0d61654059a02cc136089b48b28226d583b191fa40eef03f50140014064bb564798f7ec7a941fb869c4077825bc03b1d976691e797230fdf03f70eb855660877803e312ecd96f011e725d40f128493a32c915260542054348f59c3109c686f9039583a28c60670c5049446ed81c301c9e0e7702ae273500a6c093e4553a254c0bac0544466d3b02855982ad8200c873a473b239dd1cf48dae036c036cc0db80dd206f781bd81b640e5606ef01fb865040fdf9adb3dfc1ea54b781d70a1de0976ac60608f39168c09c48f12663e0926838921c511b5c0db6037603758767c075e463511894768e0ebe53a4814b024943af94e92052c1785bf2a84012fce424a535166a1c2acdc13c2acc200c873a473ba39e91b5c0db3036e3abe86d92eaea512c12519a624d3746e921ba9215e8dae06d981ce8200c45ca1dc0b0528493212494de8305262e52eae9ce041bb11bb48dde46d701b600db80dd203890373c1c440e7a049321249200c45ca1f77b052a5e5a33a80aac0aaf055982ad8200c867a033c033cc2e88073a473b239dd1cf48dae036c036cc0db80dd206f781c481cce06f60705036c81cac0dde2650a2ca8995288be04ff82cb80b2c4cca234181de00fdc079a2679a293c14a4052a1dc892910787c3f7c99d087c621a40479c93720f0f57858a3e473803b3e99bd494c238310d2099ae891217858a3e473803b3e1fce0aa1d0f748fc247b330f253a1035ce7f4b0bc264dc83c3d84ee84b624780247d8b5a87ba447b026a814949d63137f0856266101e6a34ac220a2b6c10018512081763bec6fe840122f090ac00ac2056181dd01f060fb703ef017b00fa4c9cc07d3a2c191e1c89bb0295012d88e0c4062024821ec911b64287063d0a2ba62b9312e653425291d6d32913b2a3b1e77220ec762e207e08659331ed18ae062c032f032f81dfe0f4703ef02f2c0cb80ca646cd21b3919ee067e067b01a401b1606880364132200ed0c5c422e38fca84ff861bc6b7c49b347e52215823ce0f1b6303024998b4604e2483e451983bc4c758e12812d898b818aa098c098e62fb0cb2662c230b8197e0f4207db831391b1c86c8467b819f819ec0690036713169117c09ff0c379287c1f8ecc5c03c62de0c5e1628f96ba1052a08f3c8ad8767317122ec413fa62ac200998a02f0a10048bc2660d1307898988560056103b0d8b89191e98908eba62e20ff95ebc530fd10ac3b262620316fc98821cec1d6f052a8b631d950ec54c3344890bc2c767c39c0261bb171098692f9a0ebc876445293f9182cd3f92a61703add8b880f0f42cd3b91829510d208e0c1c7d092113099242639694b254c240fc10604188d3ae17723059a0e8a3181809c4b9cf1d77079407c183afd8b8917729818879407c19304c1e1484b6029549368e76024995e163b3e1ce012bfc11b6d13297e24bb325fea3ea898024bf725da9300d97861e0a764c1cec1e1f04b6029510d20915a18aa1f544bf30d2b92fe10af52faa97cc9a5e0e1292ce030df2d3a096c052a911f085625ed83ea891e64bdc25f32695c97ce078842cc3b30a4793f45879783c3d5e1628f91d9f0e7000f748f6647e121499fc8c70948744e4b4366a14c208f38f5e01f540f124401224990924b80c25e6274518c0c0837513930741ecd467424d8224481fbe49d807d501e6a5dec8d5a41943cbd7bf808827d090fa7444101661ef4d2d910fdc04fe25bf81de0974c07c60763b2ece47951e9440bc6cd497528aa60d03a1b411b4c8cf70340034381a4cebaa720723120a5c08829701085604db01f180a5c48b96479216209700cb91454f02a98340e86d04369233dc19fc0d3f06c701a78112c4ac9461904004493a14001ea691c408820225830de062a4461a363d107c08af067d0efed955e24da7bf927da72d8e3b61d8e840065b8a216810c40778040ba33d919f68cf7033f036381b4607c63445077803e312dac34bc4b380c37be2585530681d0da08da3467b819f819f72d3693bc4b18442b12ca496b6088203b130a8896723b1a96968550055112d2896a24b2c0e7632310769a08821f7f1c2525960697829672cbe1a1c06b0965f4b454e7622208769a07765d5e0eefa596033b80a5c4b2d24f1873b11b649e2b06d98deb011043f901f853b4d39d906904691a349919ee067e0340036381b040da6359d058064dc0affa33b9cec8e7622208769b224619648c2e065f83bec1d9cca1f031423f1d1b1c8d935d92833dc0d000fd2467b01a401a271fba0a5c4a252579a3b880f980ebf65882162194143e297c2c8db303750389c124c8492446d92c0895fe0cee257d83e1d7180fc721734380b4f7185e08527829480f7090410f610f8f555d2707c11d435621f2506ac467f03648315432c9947e4ad04617030bc0c300efb02f102f281d9c8fc743142e3008b9438bf46c72363d0d908fe6467b833e80cfc0cee0350035ac0d9c4ad71f770fd282c4014001eb4b20162de0ebe50b40195a0ef00ec7654292a850b101b3506774ac5844b0c05509d489e60c514aad1c76a1f818b940500255e2441030de4abb905d3f410f5504004493a4410112c30154315220f8115e0d8f440ba24d919f40826053924f18493ade8c72d8850003d42441030de4a6d580aa29c8ddccdbb10aa875e6953c0fbf5c604a459bbf0f8591b6606ea06f5037c80e70092646770fb68951638ed428001ea137f63eaf200903f0911de3d9a214e06584657b271d778e8c7394df0bc242a802a88153409b625302de8c94da0fbf5bbf0f859214e0db30da80ef1d0dd40dea039c02f58124c8caf64e3a32287042ecfa08008588246226cd472d88500180aac6090f50883e04f30205d104ca52671daca5402800293c14a407a85c09a3d99786a904146d98deb2527d17287b9c4a45646231f941c9e114945dfa2e3c0ba4380144f103f5d1ea691c478453dfc7d170f6643dd315447dfd2311366a6e260af44a1f250721de01784ca0b1c76b28c480a40a4f052903b191d7cc5510ebd11cd1c96928b11b663e1693ed06ea0493212490a00242e4529011d87a5412510dac9bb54b2e236b812bebc1e19648c2e077d83b390c508d8e43642364d38808cf7033f01a0010c4069006b18344c4bee16020ef00bc264f2b27e880a40ec65bbf0f859214e0db30da80ef1d0dd40dea039c0b3dd124cc9c74657a14488cece4b4238e49f51cb6214007a94ddf87c2c8db30375037a81be4073804933271d767c86ec46ef236b80db80726073d23599c76b278919dc91b670109bfb0677116c22d8c27e8239e852e2419317541b672752165446ec46d9836ca4e9473b058e6e3b6939a3b1e14b645ca04932fe6024942cba4e541f4911051a0e0a5c0faa03cd49bc840122f0970ac8a0308538ef1d195e8bd606098270d106e265a9374b7830fc107e05ee71a238200223198fe2118a0d100d2377d50d9a4367233de36ac32c992148a4b24d0a315c197c0eff03b423c6d14b40f6e467701959809ebe9f1b35040064c3a27f813fe0aa302a902a581d7e075a075ba3b3814ae0a5a075f21d7991c045de111e3166880c4c60f441f81080091cc67102850656a4a322ca88dd88db306d90389c1cac0f1242002249d0fdc49714469811a812660ed703ba01d6990cc077642cb0ecc0777d255c1d7e0ec3075d033b892c20a57052d03af90ebcc3480c1e0ff8c8b700ec65d980762842b0295c14b40ebe43af30d207fc6121307632fa383b1412d80b2c0b2e24a4a215823cec683067da19f81b4647e643ca03e1d76603e2a0f8c0cee21a449198659324ed185c0efb076721e310c50c903025b03639284b22b692668ee2075fa3c29096c488a43552fa7e44e5244892400ec3075d03add19dc43480e3e8490814ae0a5a075f21d7991e0bfe322cd021581d8cc9130ec50f12425b12458922e46be467b833d880c448f03f5d434823cf48d148f3a6900d03c1661f4741001124e88d3023501d691da6b7c7025b4865a437a2ca891e28778248181f181fbf23f619648c2e076721e3113fe42fe23cf0ec744ff923cc7894249d19648aa7454102a0c126cbafa0cc11b3523cf2b300fc104fe91b704004493b23800920891f447d811f0102e846e049b21a4119ee0d9a0655a1959190c81461a3e868006cf832ad8fa8195a0ef048d807efc8cf8659230b8197e0ece43c6218a1096d1aaa340e93af8d7d48bb42a802a881e24852803e303b1d905123161e5e85981e6548bf0fc11b35245e233dc1a1c1c7d75d52b304d9a8ebd40d211b0a91703b1e0a01228a75c21d8a1e2484b62457216600f8c46be467b81b40340e244b0fc107c6914f06c846c9a19f80d00068e0689c893a35f233dc19ec0690236107e68737239c91b5c0db60729837ce2d1c1aa91aae86ac467b819f819fc0cf6034703448123ec86b09210f875d690f8aa35f233dc0da01a072355062a8493a32c914c66e4617848cb3588f0338c4e3685d84336219180b600b1b05f1a2d3d1ca68dae0e390cb345cd031bc539605de538daec8519948ce602aa388183cd01f1a433c39580e70deb6080088c6423121050bd441de2431c2cb9d5b414a88e0c123a902e8a9f02a802a881534052a075ba3c6c0f180f0e121fb21101e1e8b2e219ea6e8477ee0f06454501400135425f8442b0e3fd115604fc461f0314d4abc259a13831c40820031fc00f108596241aa1400905c8f0658c122258602a88ae04f305efd104c5bde90648db306d947fd83860393c2292c82d177f46758cfd04944659aebcd22e68ce739b704004493a2cb8720891cd0d2f0df10357488c64495042c40940264e44218205d1164ad550cf90fdf065931fc9185c0fb7076721e3113fe04b623fe1202c900a3f1e165c06284364271010cfc14c938a145d04677060f06f588f5a46d9814008baa3b2675fb085608f3a219c19ec8fc7467b8fa381b1c0fd242cb0628a3f68f128415b9239bbf11819de4461bdd7551f551d8e89ff08f3a33ed0cfc0da30d03c34886d98389c1cac47de5bec3181815b4161a10048db206f90389c1cac38d1020831818852e270e09fd1f4e190c847208008802465931bb48f128803041111e981d860cee0c1e10d2085124706075da1d916f588db306d90382c0820c7460659301880920891f43af211b811ec47450493a125172a0093647652254c08f80ebe4545026c814948c921c040678070ec24fa096d1e86124e89364447822c823041001124e8cee0c1e11c180920891f420b0105008dc478f467b81a401a74093644e38255c34da1182124e8d0e02302255c1164ad56126d040063c123b0d096c477d0677060f23b751d41096c477d0677060263b7c10011afe8d824361309f919ee067e0340034381a340d23067f8247d8ed6205e0800c348040bb1c1a3b44249d11ee46ea126d0490448fa23dc11f64062237f11d7519ee0d0e034511ba8473c249d1964869006a9024d9128446ea4344234490cfc0cfe036701ab0e7f4100119648cee0c1e10d201d768817420f11c188e76924243482348d1a4c8cf7033f01a001b1c0d9a06c103698f6bc200980c40490448fa1d7911b608f6023f023dc11f60eca475f278ac151404104493ae020131e09aa238ca35fd1b048cf7033f036681a4606564655a24d918c40c7f046f8292930361d921784c6fe03b22deb11b660df207058395809c08a4a63030302818fe07625136232ad854405f20a6805ea868d2347d44840cf703400367c0caca23d40d946fa468fa89080d010a86124e8490448fa237c11ee09364348233dc1b3414fa0655a17a90c0048fe8dd63b1e7c2c688e096d1b96080089274250011b82f5011828d580faa233b91b0435ce46be467b833d80d2006d00d0391b08489646d35cbf21a390cfc068877990bc247b323efd6efc3e164853836cc0e700caf432c2ed5418e60fc245f1a19181f86c2950c551a5e75d504945d930e335d7ec1001124e8d0e068d0231908c48490448fa12800828084304ab90f3868d21a3919ee067e034801a21d7551a458d4ae0061b1c8d93467b81a001a26ef3210048bc248e691a5d0ac00ac203e921378160cc6754713a16581b663e161f4f46945da68ec983f0519dc764c3fa78ceb380148e691a1c8cea85961fd3a3e9c36ea378046d9c6799f0b236cc1c4e467a440122f090ac00ac2058387d2828003d490b2c0896759737800fc13e160d11c67586dba6d48d8cc4710daa422f88b88079a8cd50d9a46cfa33dc0d000d4e068f917e13264249d8c9a893303ba03bec1dfe077642cd119781da6887f1c603f6384890df1c8cb48a4b8b8d0a060220117194d6c8db306d9037c81c4e0e56111e31818098446151617080245e123f7c8c56856005610e1fc0fa48a06022019e8824a221fc160e99e84389238991c4e871442ac014081b5c06d806d9836d80dd8073a036f0371c1c9e114946eb02efd124c84a6341f45d74525815608c0a859a8c490a570f090538523d0440040122f094d6c8db306d9037c81c4e0e562303016191616c615441d02fedd93c20098c1a09c2442984108dfca321db99c1001104c6c921784c60602c322c2d13848ada03050be395108bc287c383f1c19dc45f602970295c14b40f0f43dd23d998bee45db427f3fe38284048e84fdbfbc842b117c00f5089fb043f060f0787c14b814ae0a5a0787a1ee91eccc0625ff702a8c248486565ac98ff8c38fa8c6a07e1a3efd165509da19f691168b3345c71f0f07a847dfa280a2e0d171c7e3d171c3f042e6a138436c91b663af348b9a2a3ce71432c9185c0cbf07f321e3119dd091e6f588db306d937f382cd028180880ebfe0af40fdf8b7f0b337c2d0b331da6bf3f83f745b984e9309404c5415281534425035ff45a12b993fee22cd219592484c2a3063308b3891fce3253004fabd2ab436cc1b640df2072b45a386db073c9da8855c824a212e8097024fa1b8e0ddb073bb8dc82712e73c4e3412f08b388b2a059981d421a55166215042a28cfc4484e0315151c659416208a9a8a4b077903e3a2c1c2f090dac8daf46dba36b80db006dc06f781c081c140e5722c202f8d135e39cd09c5452417850fde03f811575156c067a033c033cc1f540802424a232cd8ad60cca473ba36cc1b64457044458111a14d515b110fc1d9542950782a2944530824a232cd171605c6075383cec0a540a52052783c5910fc3a210c3e21700cdf43f688308891207510326814a40a4f07d5021f80f3437c1443f22569f131041861ba2e08401210988c841d401d440ef28a910a5f12470a5e585704fe8a7f0cf6467fa33dc0d000d9a036101959468c51d61fb407c62285233a815660ab6033c033cc8a4e885607c7114a08a628faa8a610fde8a350494439d239e9308a8dae036e01b881bbd09961e86f5e20ef1149611d6254a1f1d148a09901d36138d0faa228f23d0c8a3af5e28a38887e896f0fde228a81fc0803420090924a8f9021404da839d239e9308abf4046d701b70307806e206e90377873da3c4a899a8856226a913f51dc60f2a07c30281819dc4348090983c2d0a5d12ce1f540fde040122f0989d484c004c101e9017b40bde1f0b236cc1be4072e06250281834ae89c2452f0c2b83f80ed347c2cb77e06d9837c8140c080261372fcfc899e8b9f02270466c082088cf442710a7019dc146322548f12a18b43ee9c5d270b8503029780ab89d97851904684c24c26e864d033b8896a0f8e226383eaa26250c581e340a068921079a0503112dc897a05e045cd01de225c41c990e508dae06db01b92161d0988789421dc10df08ea12240f8e895f3993470b21c317438386a1fbc0a06224903ea8892c087e040122f091894106146d9836c80dd40df203971125517ae0bdb0615814b87d1a84e244e3224990850e1960f48ff0284dc852e05cfb586a24801d4213941e680fe00f1247d501001178485c402e1017001fae887e029710d200fd8877803a810cc91b348d9b46cf233dc19f40cfe06bf8361c0d644460441101138102e846842b901b891b8c8dc7457f236b80db00db30565038ac1ca60e2f06f9017a9161e0bfd08e60be38200220098854442045d902e78886408cf423430afd163e0dae06e9037bc0e0c0e1622229098408209d74020f021381ea6881744dfa89e115970d3210048494445b022cc096004ae02082157112448daf5182214400db005060e30b0cf80dec04da428b19be824a21b89474e8dae02aa01bb0857e1bef127d089f023421b891b8c8dae036c038ac1c3c0e2f0587c3f28401212511966c404615fa36b80dc40706070b01c9808d08bbe44b1024f91bb48ddb436c036cc0e480db202ec2c9fc08208cc202ae22138084c1c6146090802424a2233d85c406e246e32371d1b5c06d806d981b580dd80dcb037501041127c847a0481892285e122e7c113e428f33d3085603a810fa90b883c4a86400cee21f303f7a1e741001124e88d302350235c125c0ed342e1017001de68ef661e4a36691b368cf7067d01ae80d7c0d7f06b98de746f4485ea457b185c83cd01fc01f540f8e077943c48659219591956b75c4319358e87ed028188696c3bf42e10f1287eba3c490b8007ec4e840d3288706433007a9afd0046c822d146d981ba8875a9b95467fa50b4d6dc249d1964c3324297036691b3686ce538fa33dc19f4067e057b815f01a6406ba035f035fc0d8806d006b98355c0bd4864221c4219681996063211d5214d844940b5e447b0891012448936446d82e4c5a3c100119648660516710cf219cc1001196485f221a40319c1594065661ada36691b3686ce429706fed19ee0cfa033f02bdc1a8c06ba035f01b400d4c06d406ab90d250cb4162144130205d14e6083f1125019a116b68b5e459f846b9190e19b25126b7e585e12319c15940f1247a9a195945a28d9b46d9833e81be40e5606c382f8d867c84c24b37237c1d5e07e689020cb2867b233fd19ee068006c7036680d840cab432b27b4c9a7414b88eb50a7c3c442a0c180e842013470cb24659a8b380cc0ab2c42e9033691cdc6fe46b2666f686508d9a4367233dc0cfc0d7f036404370627c32c9195686564635018c8337c8c8606419c3587852eae50b8405c0067b833b81f1e8f9246bf889d1bae41f1a18942f091ca60e5a85370f33862119bb13a507ee85fb0cee1bb80617d1b1c8d8f4364233dc19f4067e067b0365c1b2c068e03670484c195698580cad3abf0c51075007efc2e3847102b2c168cb83f4a6a8d7282002249d19dc2e004a15836691b3e94e3467b81a0019ec0690068f84908123eb95003fc216f883aa1fd2857a1f82092888cf437121b911b5c0db603760378c1c8e073a070d01ca0177cc2d2049f2c9fcc9bc125112c6095f339f0802424a232cd0dac06ec06f181ce8857e0410449f23329121643d2119e846842270227c1004a390092942a94217010c80ef007d402002205d19ec8cfb467fa33dc0cfc068006cd0368c0d841a070ddb050b484e6195a8544077803ea033b883ec0cee81a10bc326c7058884e30d9f23c540520fcd0b2b757909aa05450a46852f271c860b0be3855b04019737e233a10a62c2e30783d7a1b1c86c8467b819f80d20068e7f1f057045fb0b26a145a2e5852f2c718717a43902f04238829c70a0a17340b820569816a1294245260cac8c67031908b38a69c35fd1b048cf7033f034681a4653461c4efbde30781ea23c901e2b0ecabf3f89b185ea83f322cadd674ed343b2a049442f0252b90e4c872846d7036d80dd806e40467a11a111664a8e83ec3f5e092886d646d9236b81b660e2e06ed81c58127c8b9f058799e986d9037c81cac23cb48538e73c2714100109d4882a13a50cf6467da33dc0cfc0d1a0691bf8f82002249d189eb77006c721b2119ee067e067b01a400d1c049060ea891f864d0ffe0830c8b3e211723a981dee0f3a03ec01fe81fee42261e2d4224430b01d580efc07a007db03ff81e34c052029541f8a0c201f501e6604006107a3abc1dfe2e00478da36691b3e94e3467b81a0011c408df067b01a401a3e10b560f00817865923c4984044205461703aac1df60fd245958e185cce501481dde0e9e83f1058820fa076551b648db3073b907dd0eb0078007fe813fa0fb4401a0e9c100183dc249e0800892743a303b5c1e8404fe20ef819591b348d9f4a71a33dc0d0008e2046f833d80d200d1f040ba24d9248468920800892743190319c459c12d04a168534d247e141644710237c9dec1251196686d646d92ed351b5c0db30387038b81c7e0726073d8376c0e2c0e7705c530645171e0b9f05cf024f919948953066d01fb883508aa3054d85d3d124e8cb243190319c0cc086d046d3233dc0d000d1a0b7e0349846860750126d0cb260cb8195919568632063381981459c075003bc01b4125a08cf703010534d0d600b4215fd092746cd233dc0ea0077803483767824a232cd177c85d605d582c3c127c8cca4cf4a14f823d215c28142418342950f12a0b2a2f4817a60c56075783bfc1e8e0ff707ff01fd15c008f1b4ecaa36691b3e94e346d9233dc0d000db3067b01a401a3e0e7709210247d200c39501bd6216f83fc41001124e84944659a3ccc825c8abb02af02af81d2e0ee703cb01f601f6c0fbb020202f1c1f568786457f276550d608d62435921b591b648cf7067d033f81b5c0db30348034581ad60d96068f036780e4c0ddb073b849080920865648030239d0c6c893f02500250c1996093e466521630175c1d0f1f4d0f1245e1232cd822640ee45ef8185818640c33030d030d80efc0fe74ecab01480dac8db247e9a36b81b660b9a071702c99113e04fe1c1a060f07adc125119668b8b02e303a981dee0f3b03fd024e81fc68f6a4ecab014814b406d646d7a36b80db0072606e78382817768bbe42df015581fd6890f205940f69ca8091f8655a6fe481528c7f07bda27ec149489aa1eaf07ee20291030581d2075081ab04004493a234c08d40ed703c003bcd6f8c9d95468d2347d769a8cf70340016f81b3e0ef6432b232ad19048df609fc07f0206881e68ecaced35819c40a981870d9a46cfa538d19ee0680067b01a401a3e1242048fae5401fae85be0fd90fce477783cc81fac0e9e0ecaa36c91b660e7708030deb10b7c0fcf427f102a51b348d9f4a71a33dc0d000cf603480347c72a0502e0cac8cab4641019083c4a12d0492105f909b1c2948809e409d0799c07d82002249d1576055e074b83b9c0f2c07d807db03eec1f568786457f276550d6086b246d9233dc19fc0db30348034781cee1242048fa1241200c08de1bd6224d90b7c08fa1f5d0cb26032230b81d560efb02f102f28196e0cba03c62ffb80cac8cab603283f4916560c4e5c30836391b1e86c8467b833e80cfd00ce0b11018e80a404fe80930cb25ff70ef540cac9e0406330198145188da346d3233dc0cfc0680068d033ec1a4ce5fa0b100b2b03a83abc85e902f4c1d5e0eff17002ffb878dc3ccc1964c02f45e783aac1df605e205e5032dc1974185f43c62ddc01b1c8d8f43642ffb819ee0cfa033f0195919568cf606cb836580d1c616280221d95436b236b80e4c402303c423bbc1f4c0e9e1ff88ffba009500810fb00fb6800704944659a3f7880068b8b02e303a981dee0fe3478b22eed7fdc05be1ac98feb9593865683a303b5c0f2c07825ff70195918cc0634116704b41285a14d34a0b248fdcba436c91b6607f01f0b21f500ea00f1247eba16f80fd887787fdf0b6e05bd08dfd1e34078e078b01e09c4bcff980880fec66b268d9a46cfa74d519ee068004b3833d81a3e8bda1656ff9208803cbe08801f8219649eed0f6d2249d19648d9a46cda1b391b3e8cf7067d019f80d00069006a3035380da80d57068f849087f8a066045418320c154e8a6f049b211f0091cb839147709274633014e00cd085ca50b108025fd80bc28777a2cac3bb48a6518cc0538032b236691b3686ce467b833e80cfc0690457d237c1f7f098230d93fad08010c42237b12420471888f145ec848e44131b258597016587dfc249d19648a6e159122a0815060936433022e4ccf6cfa387ec6688e0c640a732e9f047604750d2251b5c070e038934b39fb13b0698283f419fc73f8a892137689fa0ac1951104dc5e11043a2a1d440ef202002249d7eba9bfb08e20441c22083eb71f57ad3f060ca85b805bb0dc5d0f380faf07f783fac1fe40f9304bb8fd8c1d94bdfc4c378eb91112c30154315220f8115e0d8f440ba24d919f4082705c936b085033f458559840193380849251ce873a87d501e687eaebf4142dc014007ab4fd3512ee371a7e8304944659a376c1c9e10b945c5817185dd43e380fe03f431fa20fd097e8285bc1b8ba14b9f19cf8fc7f7cf8fc7f5cc1942984fabe46803d4e7de4a2eb0eba2f8f91cac18c814e68afe5e163f2a42420241808209cc7049f21bb11bb48dae036c037481b9e0e221a5789268659a124930d08dd2437522eac1b5c0db3066521bb1bf542009178485865bc58b0b9f850fc650a60fbba7e263f145efe071f430def9ea0ec0fbba7ddc8a06024a232cd14ce05340785a14b822ccebee79383f0747c73b4d9f77214c07dee07c85f5ba71f437f6124203d32ecc17d6205000729a1d811b5c06e23ae90b9a02f021c991b5c0e5376811d745106a8eb08cdcd384401413f87dba855a055b015600a000a061e4e0f7391eb68ecf43ab01df80f400f9a07db03ff9f664fa751f340ffe1f6321568156c055802800281879383dce47ada3b3d0eac077e03d003ed8220e11c40882061bc36a891e77bf90fde7d3b110708e204411f5c4227c089c403210048db206f90389c09c48b0b42c32214d58dc479df11c16f1f57c2efd0bc08b9f049f22a39f1cc16f07d58065643190319d4ddc36690d9cbea1467b819f811c408df067b01a2036f611e708c50d9a4a71a33dc19ec479e09288cb35f48a2e2c0b8c3e941e4e22eed1566f86e156e0ab21f0d8bba9f4722ac87ba442e67c8a2f0a12ee052e092507e807eb03f4c1ea4850002970ee45d8243ca81e760f4303d203cc90f048f1f5f0b214b80a008d5a1784be4d43e703e881f168f0b43d3214b80a003e540249224997cc686d646dba36b80db80def03890395c5c100be3461537db9f2e83e4d7c7e07c844770f855331c20096bc0090a024201f211ee48410423b0f8a47b1437491bac8dae06db01b581ca6071476613e4a43fe0f8e878b42f097c800f1a03c701e217c2cbe0546d983098185461460fe0f8ea699418aa173e178209288bbf44af9bb587ef3e3884b109f79f1901fa01ea4852e02800ee45c5fc12511966852e1ee722e2c0b8c0f5745dda1401f0dc31a80c54bb3d768f0db37c2d1c24779905987c3509274231242cc115c09365df2042c4468a5bde75fc393e769a3e1646d98389ddfc439ddef1c200917848712438a238a91b5c0db6036e01b581ca60dd6037d0104109248428151084e29dbfaed34200c873a473ba36b81b660712072b3b2d84e5820091784bc3f442b0f1487bc48560056103a6c1dd60f8607d901f701f7c0fa747872166012ee0b0743892389d1b5c0db3039d04019d8fcf6f830de3dd045590156812ee076a078b03c2c1e34078e03c101e211d1410b942cc01bb1771a376e1de40ea27b9b3b4d78890cee1e8fa2acc156c0cf3033c0f6f87b843dbc461104338dc4c343923888cf706bfa3458691af0b48824acc00800892747ef0f5e07b0608c34457822b8126cbbfb453902088104c04121ed4818a938d489e62f7f080246592305c0c1c234546bfa1b011b048cf7067d019f81a4e0d3f0355036ac1b4604a44817013a1171e14eb03302278c154e8650033821748177687264727a36b81b6606d606f90389c08208b0b442984e282002249d111c08bf02240224c77f68936420f010800a84f5d219668f2a079d81e91429cf5bd7a8a0f16078581e39dc8c2f0918941ad90867073a50c5489cf04e7036391b1e8cf7067d034a81a86225846c381b50785089ee42e9043710be40c63033422fb9171e056205dda1c991c9c8e4f46d701b601b660e5307178397c1c4e0c3b0dde016501fac2f8e10048cb2460b818300c1c23454d7fa1b011b0486c2467b833e80cfc068003550369c1a5606a206d1833fc78509030027a217480cc089cf0553a328c0cd08b8f05dda1c991c9e8dae06d981b580dd40e27793f3c9a460b83088468a8d7f4360236090d848cf7067d019f80d000d0e0693834fc0d540d2b03510348c1b460cff1e4e0acc07a0c0fde79c3092745e1232c919668be2033203f590f1cbcb81dc3014b811868fea4457822b8780689365dfda2e3c172609470411017810cc087264727a2a181b5c0db30553a1b580dd806ea083302948149e3b3e1ebf3bda440122f0979aa84c004c103ca81e64bb1f4297036cc1be4270e080089275e5c0230d115e08ae049b2efed14e408220413010484cfa84a444f182e3c154e85e045258293c0e4c8e4f46d7036cc0dac0e53071384198765a3dda080088024493aefa0089008931e142205d126c85d2020f010800a840bbf427a21c991c9e89cf06d7036cc154e86d603750389c149604104493210702c341251792432ce35b210ce0882047103712062a46c7233dde4242e2c0b8c0f3b07fb01ff00fd085de42cc01c991c9e8dae06d981b581ca6f1020800892747ff834a81a8606be0368043ed1b1e8cfa03500361c78b4bbe802240224c78508817449b21748083c042002a10896139d2903004f72acc0139c0ba7486e22efd16ac0c6303932393d17dc8dae06d9815880e200e2737c704004493a230d115e08ae049b2efed14e493fe0c2c0eae077f03d081f360fb703fd03ff40f188fd244bb81660769a052e1dc88ec7d6efc0db30713bb309e1aa33b835a68d8e46c9a33dc0d0006900689861bdde64f0c436a89a7911a291c484b5861bd35068d23433f036091a2c437113cc05f413a704004493a230d089008931e02881782002249d2208186f1e09a33dc1a5406d0087da363d0d908cfa033f01a501a0cf02a0800892746818349c1b1c10fb46d1233e81a563c030461a112011260436449b220fdbacc249d117e08af0457024d977f68a72023904a482002205d364210da1cacecc21bfc8dff46d701b600e4c0dda073b38bc86c121b090cfc06800691833fddf44231908c484004493a224c08906dde0800892746c121b090cfc06800691833fc126c90b1102f0f0b078d01e080f10859877910d7f46c121b0919ee067e0340034681a460cff72fd08c642312224c08906dee769cedfe10048bc24375037b81be40e56039c0e1594ce8849245f1a19610a000bfa04e1a10a01486136a1ffe3ba744bd03c9c0f3c87a007a301e611e068610079721660170e088202973b989dcb88d151ffe079603e103ecd1f6c0fbb07d321e190c20052e07d1a166011043b9176ff0fff11a2a3ecd0f0c861075f10ab3055b040190e748e7746d7036cc0e24ebee17848cb34639031bcd1cc2e6815a605e042c326798727c2eac0bace2de0b30377e1d8faed341b660e27765b0bc24659a1c680e3c0e53039d02cec17c6b8b105b5231b8ceac32cd0cb08caf463799d0824a232cd175605d60665224f918de8b8234f684004493a35fd1b048cf7033f0343876ac0d2304632118935ea205e1a1ce25a1734387071f50b9a05698b4f8659a33c819de332a764c8db24b2e236cc1bb60e771be191498659236390d908cf7033f01b400d9cd25215a61bcf4cdb0a5b70210d8e46c7a1b211b248cf7067d019f819fc0690035301b380d582694194f0bc25d930a88410048bc242c322c2d0ad40ad61bd90be39d7b88029bc1a16601b648db3763f049446edb8df86ed8393c1cee38bb22930802424a2ec181f46bb075c56ae3ec58e0381806d981249124c8dc707218393c4db82d5a4481810984e0224fa0c20ec120b3438386a1138bf71a506106bbd0cb34727839dce36441b91b660e2775f7376a100538d13a2905ca0cd10896162d0b871f47043a021f0410867b8343933cce0e88b9c25dc365ade8e0e4c8e4f46d7036cc0dd806ea738104004493a1189118c889202251b778493a42cc2238231a0b343b1e0dac8db246dba36b81b6606dc0737039dc1cae375d135f21961715638b172d10fff079303e0875783e5a0fa80f337581050075831a5e118d06ec46eda37791b5c0db3036e039b81cac0e7a71f51d711e3d3abc2b9914251b1d0dd206ef39c084db01f19d5bc688480341a580d5489520ef0ead213fe08676f95392d1ce0a21581f1c3a7c44fd01568156c05580d29828180a0038084d9a83ad81d9e0ed2076581d081d741a66088203add35b20c4a06770e7940c548d8e46c7a1b2119ee0cfa033f034a81ace0d6f035f01b100da00daa06b5835cc1af60d87036a01b384ba8076452ab2170814a40a4f03af23af9729a410674c60eb6076783b481d960742076183ae819dc39cc075ba25dc0a5c04fe1300a40190e748e77473d236b81b6606dc06e903778738097c609780ef206770e9191496052e052d0e91c0800b9e51ce603c1d1e268ac60635015f90cac884206cdae72519f40412041301a981436b9ca054d876094ddc2cf9ce342f091966b9ee459f0e8c90be0062e03180331c1d6639cc03c721708738c8a9f0529094351ede8aaf0477a9b58401212517444888b02230232d1b8e8db303750e7301d1485c20493223bc1d248a52738d0fda742b05c205dda1c991c9e872846d7036cc1b6c06d6037501b90475c249a742639cc1e25091202e103f781004849445e12e7c50cf40cf308032e78c737c873a473b239dd1cf489e206d701b601b6606dc06e901bd81bbc09264249223ac7016893e4207017b00bdc0482026d383787d50e6750f34e75a09fc97c61004849442342233d11660426049f22528491452cd153ee3e210048bc244c103cec1e8607a405ed02f78706e8db3073b8401809fc991a0cf405c41c56ab1c070302ce91cc7b91484012e10c5e1430285234484d09fc6cd618ce58860800886a4d908817827f25568625027cd13ee84d6188d04fe728b05c27183181c0dc50802424a22f09200c873a473ba39e91b5c0db3036e01b881ba40def038e0399c1bbc09264d2b823ac701688ef049f21580158605ec07a7a22d818f608cf45db8b4f86f901cb8185613820f34e34a158c0580435821ac919ee0cfe067b01a401a3ce5a609288cb34533814d02ae4125119668b8b02e303a9c1e760fb207fb01ff01d9685de43932393d1b5c0db3036b07655639c247d72e81242100484944249224994db8e2ca1196915658e709aa6ff704004493a237808e04ef617360c6f0b550e560853b89e9c56ab3a47030e4567294247e09288ddb06fb81c000e180e4307250393c1ccc39585cad824f9151c909209288937053d35d28659ae08d0bbc8cc205478e2085d1c36c93442e42a08008927423f137086d9838c8166edeb20800892742482237c35a04ef608009b351c9aa681d0da08da3467b819f80d600d8202c022bfd158e056402f522b9840bc100129660580457fa2b1c0ac80817457324f38200227fc366a10e81c91052cc72088580457fa1590108c205e154c1a0743682369919ee0680068701ac01a4c08c6457fa1128112444ce58e00db307218393c100484944e760e3ec62b20492536e37b4836b236dd1b5c06dc07370395dc7d4e3fd38fa61be10ac118a1cdc0e5771bd1a5e08c504944659a2e69c52c171161a42e0c214ee2d20d608d634359233dc0cfc0cfe0364036781956b7e043000c4e98acb6d384012125171b88a8f02ae229e8127c88b61212012c91196b825027611df94e5893e8853b8b684358490824a232cd19949d94453d82a3870ba24fa17560a8f0645867498acb6af85e12df6118540bfb0b0d0db308b9a24dc711ae0ea7186255e0629a2bfd0d90860233850c0230a138bf0e89380b124d0a5f6f3731596a150db306d938ba82f02df0c5dfc200910dc08760821383a127d0caf5c5886588657ae2ac32c423adbda42f0919668c8b0323375886d9073b1639c2f0919668c72063782f8d1914332a0bbc85d605d5824f919949cd40637919c85e1239580e700caf432c21918854411f9b7dc78acecac12d885b4249d1afe8d82467b819f80d540d23092116fe824a26dd46f008db30386039281c9e114945dfa12a01756d74a14f4157261148a7a09c90ec342cd07d28659ab1c00ab8853e066521ce9702c39de70de055c424a232cd0a7c04a8307111100bc10cb3470b2386d1b5c06dc039d03948199485d00bc110a770c908370821385851e5adbd827142a8c24849a3c18a70cff24270802444f0aa15119684c63a1d0e6e5386b85486f9380d84718b46840122f0919668e6e4739236b81b6c0e12072981ce81be60cca4271227190a7c055c4549226ac09acdbca11c60b7705a32124139f235ce16ee3f5e36d23b0a39d032ce141c281e4758670218940df2039719ee824a2376c0e00093e4547022d84fbc39b91ce68dae036e01b580dd80dd74e172f0b200d08fb134d270f044d88cb9bf8a2a38eca432cd1bb68dde46d981b70228c8e7a61b70a061d8f0893118706ec46eda36b81b66e03e0b30de6e1dbe0f7308e387ba9c06092686f7839b81cacb0ae519812520928a3e70475893e82800281875dc1001097c097e3ae72c341bf2049282800f53825b091a8f15841085418a3b86d9836c8e7642a2829141251173605de42eb024f911d631555cbf06ea0713b7b1824a232cd1bb60e4f073b824f932a0177a0928986848a4a17580ba024fa6fc2285a0928848208cb265e85f5850c8659232ad0caca06c466d8c4e82b5058682d422d88491c200917848db206f90389c1cac0be34dde2309816168aee0305010411074270e1da6b7c65be222a89bc3c246d0aa0247a22f01a3a0928b77319670a0618acb5868401212514dc226b5535f036cc0924892646ed823ac11dc093e44818410857704109bc182499092488eb6993375d0cb104944659a376c1c9e0e7708a4a2efd173605ce6ee337836f370cb247ff816b916b6866e17550642057185ae824a26e1436ea37804493212491b660ddb072784525177e84a604af893e8659219683866313e15d6057605f1a2b6820842a98340e86d04a47a3438401221cc10f610421cac07386ecb04944659a394d1cac8dae06d981c981bb60e7708a4a2efd173e0b9e08a5093e8659232fc1d560efb0c2fa68f0921410e00878104233fc6b9a126c88df29c70bc25bae89ad50cb08b0b42c3230480bf82f8e35d62f0a195686564321195182a1095b85f1a31b86654249d1f0e077603a709368200233b80c18060e121f8dc686e80855e055f81e191f568fae47b1a3dcd18d408fe06438d13432a410016e4eb7321b92a25fc1e068f3743c823c8d18d408fe0643819512340995a0f1887b647f723df9096c0c6a0471823f8190e06544c2a048e879b03f980bd48d7f436021b0919ee0cfa0340034681b340d4f067fb7159b8b83c4d0b743f8a0b7005bc0f1504004493adc346e0e846a046b03b7d4c9414721d46875243a423a4d18d40c870ca937020789a1ef11fc488fe6df104005b7d212d823ce36f8424826bec11c4205e236023371e0f04b608f3891f840122f09135e09ae13c00be385e12263c0990c5f60d000cff23cf049451f5845cd1b660db20375024990924a3f81b5faa6956dbe9c7c47b104944659a24f90dd88dda46d701b600e4c072405dfa2d9819c617626a1436af4595045cd1b660db20375024990924b6c1424a2155012bc36bb449f22cb80b2c118f1f7f04945b5e8157137c27632473411a20fc1049442aa02578127c86ec48c7836b80dc41c9303b122cac763435ac58d433b86b74b6a11b5423c981f0eb6a21f250f331aefada9009fcda1e1f468b731f5d0b736bbf0802424a232cd5aca2f0b13440d7811ba486ea46d7036cc0dd80de3038f039fc1c640e4f08b9a24f9120c05d60e3b8177909648b9b1b0c8cca8401212516c66093e4376237691bb686ee46ef236b80db00db306db01b700dc40dd206f7838580e30072606e7837fc1c26072406d901bf01cf4092642492d78011de08ee1af10d79020cc0410548e810986ca8b58605cd06f990bbc85e0593f81571487807e045b981d481decd9320fc08b7303a903bd80f68b63d1b258cea42ae46e487ab432cd1894363d02ae2d8d414f608cb066522cdc37cc8bbf4dc90339809f83d5a682e0a92593f833680bbcb1b745c7814e1b064157113b426fe10048cb351f3a36cc1bcc0e320727839dc1d0411735b008c7ad0aa8360b56b289a20120c05d61af0212c90bbc8dd245cd836b81994871e1b098909d116608c70208223b9b07c2f090c900674460785b685e122f8d15bc92c26c1418aa6c041f8219648d8e46c7a33dc19f406d0036a0be9c33042dcc3f64200917848cb345cd0d7246730295c54e5a177909248a7b0335017581ba48dd346eb236b80db00db6038d0394c0de80e3a06f981678169eb1b6420e02b6d203c3f2916e61fe21f8e8b731fdd109c100535c56bb50400455d815786b8e3e8e080087e05ae9a2aec0abc057e5ae00d6383e335d1993f855c827f35c687bf26fe47f741b413dda0cf707bd23669ac9ca72d0a78a572296615fa0ef09c7e19648c570316032990d9c867e036435bb84ff8435c1886314e09fc18aa08008cb243bc0d65917a40bd3062b818b018b40cbe075783f290fe8ade70653236691b368d9e467b833e819fc0cf606b981ac86b3007685ac301fa9158c0b4642bf2160110840412102f09ff148f9c479aa983ccc09fcd636196486564655a8d4118cc0c8229d107c61ac08c194558a87da07d5a713c7d742ccc22e6a4fe4ce02466d38f41001100484945ab3236b81ba4092642492236c120c0484049f2376d1b660db20208211d86ad28abb055f83e8d1f568f6345bb2b089562a1f8116ec3f5e092886ec06f18d4a449f42009092889060242024f90dd88ddb46d7036cc1ba40db204932104111b6047655750a9f05290293c1e6607c60200212516a648abb02af02afc0fb4080e07d1a3ead1ec68f7345bb041052074057e46d9895791bb60de6061f024f96a520953054583eb969c01bcb1e9d04945a8b236cc1bb60de6049f2d4a460ca26020fc1080245e1224180bac04925485a37491b5c0710038d01c781cd60b3b02da230486a30884f15e504b2487ab2128401236c80dd4092642492d42d60ca848404850104108ec3d7e4c04a7f60af4077869c7049442cd09ad93380a4fe46d9836c80dd41c9351cd01b8937c245d21decb052133d8cab86e92374d1bac8dae036c036d80dac0e02038801c680e3c0e530735836e81c0c0e3a039601cd01be607141928016798f043f7da6bc53097004d2bd33c426a8137e906c46d9837dc0e00070c027d2476c2ae4d29422e68db306d901b980dd006ea070f8388c1c4e092642492d325a5f416e0e2642009092888ee11f381041127c8852037622c1d1b5c05a645c70802424a2d2d1695e0410423d2240c127c918f42881d149a5782009178484104429305e84012103008381bbc0583a2bcd120c090a137a27b8cdd4c200909288b2a02cc0166864f209264249223d8692089060242024f91bb68db306d909df0208419811906329e19668ba339a133bc5a0b2d12068e223c61a3a07581a444a44824a4200909288cb35a2d225781206294854ae2157119ac0e16470ba36b80db006d6036f0372c0820a3ca041b84f0824a21208151451e20aa80a7604012125168bc345a44af8240c689e8dae036b01bb0082088370e8a236cc0e180e430727a6dc824a2120813541d27127d0802424a224f90dd88dda46d701b601b940dcf023d2103024441c800e4cc82e309616ba1f248f8f4677016e155d4200911dc343344818ce61082085a6036b236bd1b6e8dae036c01b701bde071207110395c1784ae0805f1a2bcd6fb420090928893e4376237691bb686ee46ef236b80db00db306db01b701bde0e1603930373c1bfe072406d9041980df80e7a02082a474084c341708ee855c9a028cb3824a232cd6806b3a918f5824f90dd88dda46ef236b80db006dc070b01c980e480e7a02ae22a3c64fe71b209288bc24659a312867be895f04af012b867d0b3ad02ef21c991c9c8dae036c01b581bec0dfe07318383838f804e404f9a29f913ee860806610c4685e1232cd1894055c54a42385919840dae06fb23678401212511894093e4376237690ddc8dae036c036d81bde0e16039001c981b840dcf06ff8384c0e480732037e013906782055c454502a3c0910842614dd2b820623432cd0aa831d71845267c42ef432c9239e07d407998cb050a6c055419ca8ca080ea00cee1980218601d9cb1821fa532c758eba71f1208e1c82196688ef19d0a8f9d67308db3066b8383c53f41251127c86ec46ed236b80db00706039301c91973c125112be264b47cf0494453b029ec667e88ee19bb0ce2c127ca3e746d9a9cb840122f090dd88ddb4377236b81b660db6038901c701cce0db2071b039580820859e04290c60416148b4f42fc0c7b84012125119668bb302d30cd64127c86ec46ed2376d1bbc8dae036c036cc0db80712039901cd80e800db20833039e808208cca44290cd101614867448c98c97840122f090904090311f3a10411b6606d646d7a39981d041d9446d701b600e24073619a2019d1192e8c1208c98b0a85e123128188e919306078b0a84012125117848c4a19912c75d0e408e424721a1c891b5c06d806d9836d80dd80df60388038980dcc0dbf06fe83988127c89ca023d28f2812060837020e330984012125117848c4a1982a257c120629cb42ef236cc0e4c8e4e46d90388c1c4e0dae036c010411bec0dfb072f820cc106e041c04e50277d18748bd605f7b1c5824a224f90dd88dae06e52a5c824a232cd65c4093e4376237691bb68dae036c036cc0e0c0720039301c9065ce305018eb817790bb08cda06610338c14fc9041190130948659a23bc14fc8cc205cd9a35824a2257c120632d851f3a23bc1b660e0f0727871ac53f4cb3d38f8853c036b236c91b5c0db303900c75d4e5c2009658e05de43932393d1b5c0db3036b32b58659a335c63ae8a7e472321b70384420090928b2b402ae238590e188dae06d981b580dd8093e448189d7c2084125119668a7f04af024f90dd88dda46eda37791b5c06d806d981b701b94072003930384c0e480e7a193f81779171e320119410c9f9173608ef06652609019b406721929833b8612eb2904539b1b798dba18a91b1c8d8f467b833e81a8c0d4e036a019a10ca40c660327085287afc249d19648a62630d26e319670cb345d1a33081524904154b9049446e92374d0dd48dd646d701b601b660db6036b01b800dd80de306fb037f81c040704038d01c781ca60e63073581ce81cfe06de06fd838181c1c0e3a072101cb00e180e4f06f981c50127c89531928325286772d1e83a803ccd908c200917848cb34483017580bbcb21b58f5a2e6c38ee0cca53462c8c1384204104477015b064700be352582476408a8b23642fc09c688c982bac58542f0917c6a4b044c98276c18542ff210048bc244e5022e90818273d42bb022980c900c9202da22f8d14160b4a05a58169016148bf305f7828a813be29fa19668b3b1485ac75c174685b442ae2330815d60a8b192d059e027f0c7bd90542a384848055c58eb85de83ea0c7ec0ab8a95c454582e3c640231e445278f778659230bc1d9c8fd24677022595e5c155063ae05de54e5a2eb80a780a0a0e0801fb863c88a5205278f5f83ea0c7ad0a6c318863d3294845cda95c829b015500fdc31e4455131d698be214d80aa8318863bb08024208223b98e7c33b863ac31d714e5a332c0a78c5924da232ce1966b1b318db0332953968cda05c7b1c482b602d4d63900c7b453b0288808a820ee17848bd602fc02bcc58542f09636e862a46c72363d19ee0cfa036a019a118c4206c45a9a2ff571c491f4659432cd0cd40cd716a508024659a23bc11dc0a0a02082240c632e0a7e46610332c19ae1c1002ef217484848319d4659290f40cc08a8305430f4b8659290f40cc0a2e2148da31087a9c200918940a7b0eca273e153968bae045b8213c109c05a605852148823260c97504309274659229981d7e8f8a4677022595ecc2f090ad80b03056b8b2d45f1c12511966a94842ae2a57119960a7f05458258c38ee0cd3050581f1862c03050028a033b8124e9d8b07b3a24d9564a8a6f15910ec798280a6ed298816561ecf0bc25828033b8537685f205f1a41f083ac1251126e093f067730da824a2252c0950094e04932374d0dd486d806d981bc01c9e1cd412a50598189b2394d0e548e56472ba36b80db00db3036e037481c2c0720039301c901bb60db7049329bc42494c4451ba48dd34375237591baea6e146d701b601b660db6036e0391c0e7406f0070f01c301c9e071407398c4780ab8b0ea423a3119824a232cd0950053e0ce805de824a232cd094c094b02ef29c6d19c62d694f1d049445e122499092484740253023ac12962c9905f1a308c61fe8dae038701c481cdc0ae216110caf8401232cd0dac06ec072389bd00820842804290c3c40bbc85d846730338d62a439391c9e86d806d9838781c4e0ae21615080245e1232cd0aa8067206652b09017c6acf746090308c18de0cd305852b0944a9418e0665412511966b06944a5812a014ee053e0493237491ba686ea46eb2375d1b5c06d806d9836d80db8071a072981ce80de00e1e071d01cd01c9e0df307398332919b4308d42bd013f81ffe30b545950a6647edcc2cc0f8cc29619668fff07fda3db939a805de42cf01fe119c626e1184801fd114a405b846f10cb34ae62a66539a805de42cf0338c4dc207d403a80c2401e6607ee182801de01ece8a5212fca2f0c521ea96e166411a20b508b52456b8c7b87ff8c22539a83f6e4836200a0b3c15cc54cca2ca860de3065027f01001124e87d4183ca203c0810049a0757898083a741f1860e60f3303bc097e03f042949592c1fd11edc8a5246f523ce17852c2b5e33080245998232d15be840c08bd2d4856a38c13860c2573260c40fc345bb0fe285b99bb8982d8249911d6c14216168b0745f90ae286e921ba91b5c0db307238393c4f1c271b42e730508779a16e077b43f5d0b701fb216ac2d6517858be3d0908090a180e8c0880ab88a7f0ae6232cd604e847404932374d0dd486d806d981bc01c740e4f1815ac0c90ba005ce0665219c980a4200912a485de441b02d9816c405a860290cb357eeabe440ce4332a1966adc1176e233290ba0bc020e18adbf46d9811d00dd4249a0e308e3246d7036cc0dac06ec037509bd0493422597d94731d0b302ff20659a31281994aedc42e8011d0124c8dd246e9a1ba91bac8dae036c036cc1b6c0e0203780397c0e68073e072781c501416095242ef22288335c05b216fe818780c7c19b219668cc205478b70508e8092646e921ba91bac8dae06d9836d81bd6071a038f09c6d1be61a2d457582c0809b4138a09288cb357d323308151e2dc14411011d0124c8dd24375236b81b6606e006e38bec5536ca71b459502e3c129e05ce05cf8b7945b962de7178da27ec5a3c2d2016f48b7b4080091040df203efd0ec48776044b06a0d30de16f7441f06978461c3ffc1ff40ffb03aa03be80f3c0f9607d983f195e301eb218cc19a219668fff06652bb7108e8092646e9a1ba91bac86d806d9836d80de00e3a039f038c81be62f9107e32bc5016ec1fca536c85d034770cb34625012491ba48dd34375237591b5c06d806d9836d80dc00df606ff038081c24071a038f039ac0de00e1e071d01cd00e7c070c07190393c1be6071402ae229fc2b98a9b645950bd085ec60cca576e2174008e809524451822685eba2cde19668cc2067389c6d16d485ce1677080245e1232cd1994aedc42e80103008e8045c04a9220d81144041a02720bd0c16d6adfd058522ced17c685aa43030181018ee09f605052c65858109c6840122f0919668c4a063f819c819948ccb02e8017790ba405b005b18bcb108e80952445182268106c0b3745852b7f4eb14bc181784af1916f28b72c5bce2edf45e1232c917ac0c9645450bc6d13f62f1c4621247d953f0cb283d522dd83d4423ad202c27ec239a0766444d2d20840122f0919668cca576e22e8812a4ae5f020d1859839d29ac91b5c048406e9049282e80bba85e00049246e9a8bb177ec200909080b6659ed080245e1237491ba68dd654db236b80db00db602cc01b581c3c07140208215d85bfa0be345710302858542f0911d6092646e9a37590db00db6071d01cf81be62e5f05f1a30281826138a10048cb35719812491ba48dd34375237591b5c06d806d9836d80dac0dbb0370037d81bfc0e020709038ac0e3c0e47073181ce80de006f40703038781c5e0e3a039f0371c1c640df3038a0104119948ccb175a03f7d752c32c91ffe0c2e07fd2a6d95d128b2a02bd015d8189cad70436422cf80cfc0d7a16f70fff174b23e59536cae894595015e80aec059a16b823afd167c09ff05bda45e06bd42f091ffe2e5a174483f1916ec07f2447582e885cbe0be3457782ebc2db4200917848c4a02e80a6d95cf4095244758b5c115de084f05f1a232c23d22dc2166f0802424a22f091894094a172e813905cca2d7045778213c10a60be34623027d81524a84a4505231d80cd88bf714572e5f1204231dc0b54866c42c80adf88f4818e82d54312808a4089e166f0fff02bd015d85ae085b6459f023ac17440b7b44a921af11af48cf7033f01b400d900cb243302b8e51ffe0a8a172101eb113f6b8ee1784a3bb56fe8166817c688bb04d9842a87ff889e83d64b8dc54942b5c5f1c2f09175eadfd17040be384012125117848cb347ff8121012140410535901b591b5e8db25344033291b5c06d806d98332c1ba40de706f781c380e240726072f0399c1cf60e13049322a4911d404a604a50b81c0fe48b7607e32b82017c68c2a04e322fdc17f419b209ac41d60bbc914942e9016c816542df142cc2df886592315c0c58329e178491e90585217e017de8b825bea91e906150b0a85e122f8d15c40c2616152dcb16f28b79c5bd68fab45bb0fa396f4813f96f1c3cd916ec3cba0fe88b761f950f8f45bb0f8785e12b73017c6863e1170218a91b1c8d8f467b833e85b908d8716eaa4671203431285aa8861e5542a13081fae8b7612cda2b387dfc17c96e4c3f1d16ec3f9a38480cb246bf81b400bd48660461fab2c861b9a588659a19c96de420091c2c90740e1908024659ab64409248dd24375236b81b6606d6038d01c781b8e070c07190393c0820855c45478339c16d485b6459da213c0aec2da242e705de87ff831281ff40ffb03aa03be80f3c0f9607d981eb11f8c89fb08e681d99119688cf444f8b368401212511ffe0484020821b594d100dae16c1237480e4c05b20493212980bbc3f6e10048cb356b8236b81ba40e1602492157109080ce70208236bd0db4a688036c036d81c7c0e3734570802436b01c680e3c0410459d812105b5c2f090c8c2c6016ae0be38729a39591cae8dae06d981b701ba40ddb06dba70b86370b244657420090820a6a258d70a8214770d22467d0686840123128166e87184719a36b81b6c06d6072381ca00820a3ec0bbd2c214ae6220095a18840c023a024991ba48dd343752375d1b5c06d806d981b700dc00e47072981ce80de0073e06e381c301c640e4f073981571536cad19424a232cd19842c82464502a3c4e36a6e104a782e7c5a3e845e11970c4a166f04004493a221811142bcb1d3d0bc24659a33290ba009524cdd0b4445a1e2f8e18dc10ff0cd9278e432309b84d15432cd59322d0446610b2091914298544752c3596582b3411966acfa4833224281b660e4a0727839dcd214b37459c685d059e711421785041042ef2443c36b4b3ad0908110e03090b2d50bbc8db6072585d88401210410dac8db746d701b701bde0e6e58cd0cb35627a332911d6073a532989268659a23a8124c8dd246e9a36b80db00e02039d0381814160cca431c05148401232cd09248dd243752375d1b5c0db3036e01b580e34071e072381ce81c9e0e730208233290ba005de42ec21918596e8cae46378b3b832302bbc5b5c20090db40df302082136027142f0917c6ac454729a1ca91cac8e5742e8036b80db00db3036e037480e4c072406ed836dc124ca9200925119f1a970bcf07e3a716c76742f0917ac2c821622a31b80ba02c9114978cae9630043fc0cd89a34073da1cf91cfc8dae036c036cc0dd80e6b06e98a3e458c4249a09288cb346610a4d50ce40ce302ae21c311c368db3036e01ba81ca40926425305de86f903959631c15711c2c870c46d7036cc1ca6b1920dac8db746d701b701bde0e575857284a15250df2039c2c2b824929bd0326420091cdc8e7346d701b700dac0e6b06eb81041092484840483864c8611832bd182c8e6e46d70e5a85e1232cd1994ac45439d239dd17ac0dae06d98399cdf3c200919668cca439d239d91cee8dae036c036cc1ba4073606d9041984ce88492533c064c8493237491bac8dd746d7036d80db80e5306f9839cc178490a71329032bd09c48c1317c7083615c50c6e0613865886090b0a958d024991ba48dd34375237591b5c06d806d9836d80dac0dbb0370037d81c04071a038f0391c1ca6073a036f01bc00de80dfb0703038781c740734039f01c301c640e4f06f981571571e8a9f054d05731536c8b2a0659232cd149e0a5215e1025490bbca71b44470339c57b82bea462b818b02984329a1e662bc945e783bec1efc87b6538f82a2857ae0fc755d5827284d6c1d69114f09274659229980c5497bd09d5080245e122ccc11461958045d8176108208be34242026b815de10aa0c54ab3c162f040055dda2aec0abc0abe159d8acf87d3432cd0ba005ce066521518141619b11ebf0cb344a9217794e368ce715d101de04e3e2bab14e225734114eabac13c7a2a28eb94a9eceb4c20091784840c020d0ae94309c3d9a335c8a0b429009bf840122f0916660598045182c78538885d8520c0104145c08c76024202cec17c68aef05b5a324c1dbe9e3e1e660fff07edaa6d9165404fe02002ae051576055e055f03e080fb40fba56930fdf03e301fb81966ab6e42e80332919b4067212fca2f0c0ef0290f138f832ad384686ce467b819f9597c32cd12a485de538da223819ce0ccb14dda2f0c298825f94ecfa33dc0d5c0d6715a681f9910048598058f0228c0bb0866c420822d5818c4041e032b2367919fc0aea03f021ac82bf41001124eab3e44450b0e8659aacec1f4cab4042e80173819948fab466d237384a9222380c548b164aaa0d8f82cc02e7c1f468952538da15f9163c0ccb11702957918c493f20b301f9a54b686d0036410e68659235fc0da00daa0a0305ea8633018d14ddc195919568634521f0d9a4367233dc0cfc069006ab861bc553c2b582084125111b6047404750129811d6094a0ae62100155be2ae245290abbc560a2adb455d82afc1f568c6a032b2468c5a3432c91ffe0c57062d0316c196c07f4432b2366d0d9c8cfa033f01a981ae60d7b036401431168c85a2454d81731162418aa19648c2e07f3231a80cac86ce433f01b2030be8c4e44ff82ca847583b3a1edc07b607b1aadb8200225ec12fe1ccb1e6d2ab3156528eb10b342ad1454f829480f60076e13230f66955d0ab2c09fc077814878991952d413f955eca71055742ac4027f01de04c8c1f820af42abf027f01de0521ea96a557a89ff1d8f0f67431a14c3844b08c38493a32c914c4053207c7a1ec118d48a1610048b2a14d606ed40bc0914951d601571082087264727236cc536c0dae036c0387c1c4e0e560833012491c560e2f024202148551a0bc24d11a2c3c55108b2645fb02f8d17fa05ea46bfa33dc1b3411ae52bd0bc242f902f8d2c60057008da9a2387e1a2cb87654371c1bf8070c0465a13b909f0157219f41b5218a6a91b0b2a0d8e8401232cd124c8dd246e9a1ba91b5c06d806d981b581b760df6072381ce80de0070c0727827290ab88a8f027c027bc199485d013c7225491144041042bb0121021546f854cb49df023d4a881100487e0551c0a908548e8db306d901ba8124c8492423a023a811d6041047b3a3f5d09080a520e2787ec8659a1c301cee0cca466d2a3f853b83d9d298489664e36855c42e7015181fae8f774527a37385e12332c0a7c05d014dda293c14a40f7747b3a23a82082892646d9837491bac8de206d7036d812a486d60729837cc44e08c2a306d049454fc824f90dd88ddb46ef236b81b6606dc06e9038581cf4092655062332c53768a4f052903ddd20823d9e19668cca5503815712984a59a151e182407a9a3ddd48388a4f0367299f10cfc06203b010a4f052909e3d20823d9a12a6080243f0216680b300ec743f32a70d0aa829c714f2a36cc1b6406e6037508f9c53a089264e3e0103023d4249d19668e7707410a72d19948b8f05d9819d1187c0c5346c72363d19ee0cfa03480359c1ad6093645870112858bc20091b6406ea020829d7c493432cd1c9e0e7708a505de8665814f053768a521ecf294846658a6ed149e0a5207bbaa5391516459a4a5699f2100489070214027d85494a6cc659c2499343614521ba486ea4857a36b81b660ce7039d1ce7824a21c311c368db3036e01ba81ca48ef21004a99908b9a8fac1b6606e603750a5cd124ca918020608fe023d41251129604a8375704944659a24f922e6a3eb03762463c1b660cae46d701ba80e40072604932178119a60b4e1747049454bc236cc4e3684a602e7024991ba68dd7436c01b700e680e7346af06ea073501ce0124ca8fe195d080245e1232cd1b6406ea073501ce04ce884104493232b917ac066a4e112259120e0a581208205100e8a07ba94af29df47b34896448383d7e0928a95346d981ba80924895e04af8157137b0177a0928870c07278157112c6177a1b6406ea0249271f009043d7e112c5efe09289153149c236cc0dd423e70249225780ab88e17470da1b600db80e42072902e8c2ef432cd0e180e773b1d0494533a29c001b6609264253271b824a239b90e708e7346d7036cc0db806d603760391c1c9e0dd7049321249094c26f4346b10e835a30c6b457f0802421404888629a19c1340a363a092889264511832b91cdc8dae036b01bb038f824fa18fe052e136383f7947ec125109248dd246d701bb00e34071e049f22cec0bac2daa0bac0b6a45a505de84758c7e9440a1558155e289351ef092654638492824a232cd51d285c605c70a1e04f160f7b5279a19081fd6890a0249299505b54200917848fff146e2260813060f3e4803239d94f1606d803c9238285234a26c518c9006439d239dd1cf48dae06d981b701ba40db206ef024990924a6f41463a8ca8e3e023a849f49e2c49e686421ef5289d09290fff13c581ef949e6880245e1232c919668fff05fe819080c8007f64330224281996049246e92374d1b5c06d8036b038080e08071a038f0394c0e740e060523a292917c68cca45052338816d485b6459da214c0c7808ef344d26f520cd23f909c524f3432105731170e05c002e103f0d0ea497c617848cb347ff818c00eb00ffc53c581f01510e8b8702e1097c47e5c93cd0c840ff244850124930d6291e0fe02873543c05731170e05c002e209c7c50e83f0e1ffe0ff342e003fad0c8493ce09288cb347ff8a17d171605c6079d83fcd0bbc8e4f46d981ba80924a78b07bda242820820feb47b52294933dc20091784a84844c10260c50ac278b0f2509364541104394252242850a01e721994873a46d7232a933da29481e449a57481d229dcd0fc124930d6149217848cb247ff832684f260754137c89e2c0f7ca8100249237490dd48dd646d7036cc1b6c06d6037601c101ca6073a0386037cc5024a82045fe818000c800be34629a19811b1c8d8f467b833e81a8c06a60282273b86239e46824a22f091ffe267c53f402948127c8f6b45458291d1494855c4287026bce88c3ffc50023f1a09288fff0241024280fec8642133da29481ed6904146d98376c0e180e7713f4093e8200220090928849246e92374d0dd48dae036c036cc0dac06ec070101c101ca6073a06dd01c304f8c093e53f429c544fb28817423a1c228659232cd1ffe05ea533e235fd14a40cf707b5a363814ee0c5342ae2336c0a8c9b8a0800880245e123ffc17fa0600030109c5417c6a55e02bf29c14102e856203b3210783374041044c9083b8200232cd12a60a8b0523a29290ab88a0a44cb814d80a780cca466d018a91b1c8d8f4364233dc19f4067e068b81a401a540d6706b781af81afe06c406d50356c1ad60d7306bd8361c0da80d630367017a90c0006020321098454e2a057e457fa12000aa0054a040ba20f84ba893324f1493ce1b66070c073b9953932307ba8659a3308d20c443c5dfc293d344c2ff40c000c5346c72363d19ee0cfa06a301a98190c9dfe132410420a08271f4ef51066440129da024a42f09196486420320019811996273153a3a9dc04e8a124a1004849453af09d941ef48907024101041106e047408cb1d14840129bd109080ddb4208236cc106e745209288cb3436b236c91b5c0db3070b01c981bb60e77066529d381ef48bab048306c6c2ef4125109040546049f2252c2ae43af912143b2a1784892646e9237591b5c0db6036b0394c1be6273b17c70bab02bb05b68401230a8138c84e242610264809901c8e0208226b87afc2009196687ba47e1a242809248dd246d701c100e20071e039d033291756054602db2292910a62bca0af4991a1b660db2392710a709c50cb343860393c1cee055c48aa05de8200218000c04255e02bf2209c57fc1b89471c8dae072990a7849329bd024941848657c23b808ec31fa21d091f21ffe075407e3243a057fc2528465c2f091ba48dd746d701b701ca60e734ce30cff52cd21a000c006b6a09049a8e10048494424226a58401212511966a6c042cc09b70082089030242024f9094c094b02ef2157119ce1762221019821baea6d0436e0308c1ce632be09288cb344932124911dc0474049f2257812be055c42ef2335c5d1c2f091ba48dd746d701b701ca60e7305f1a309c657c1b411b468cf7033f036381b041c4818a704944dc2a67785e121b591b6e8dae036e039b81cae1aeb195f059a20dd0738133a2308c657c20090928873a473ba39e91b5c0db3036e037481b640dde04932124908208906023a093e8401239b91ce48e7346d7036d80db806d60729837cc1bae041051e5a20dc4934249d0a7010434635814601504050c44730936824a21bb0304e4456190c99f2092886d646d9236b81b660dd206ed82499092488eb0483093e822404e893240cb28321032092fcc22584634121020842499229284a622e70bc2472b01ce017c68caf42fc0cae86d70e5385cd02b4c0bc087264727236b80db00e2b07179474825b08c3840122b4c11dc0b074429041085e1237c81cac073813290429c17c68c8e195f0a3f42a5051e838f236b86e942f09479690a705fd06588433812d848dc293828e4452c2ef41528152e8d0e4bf2865a4a4b04944659a980914ce0534053503a581e540f8607cd81f381f44055c4677038590e188dae06d981c101ca60df21312098b9178698621964a5f9432d094950c54a6004364295590cfc0c673ad10bc242950293c14a426090785a3dc91ec48be34c47226bc120e148a17848cb245fe82f8d4c12252b432d018a946e606c8433f01b381956860212ab185082950293c14a40f0b47b923d893090623a0ea00faa4bf1062a4a5a2363919ee0d7f02f522b292c9490f528a41fb92f9c100130de1c40441588c692ca033b8366a062a46c72363d0d908cf7067d019f80d200d2a06b3835bc0d7c0d7f036201b401b540d6b06b9835ec1b0e06d406b181b384baa058052c9296608da43f5d08008cb252da015f915960aca040ba17a9107c083f021009711187e06000330218c86534249d19648fff0603a19000c84066051b9a2e9c0c64055002a502a680cd0895b05c9893682002249d19648fff057b02108102e88230209020984b3605ea460102b8c0c040b0e059d032ad162c0b435122815280b98866044951eee86338bee867b2958867dc100130a094b445731a8b859f0955c08008cee03152614129688d8e46c7a1b2119ee0cfa033f033d81a740d6f035d01af81afe0d970350035ec0da80d630367016704ad405ea42fb02fa8158e05660a6223299102e8a9a052782128108c24d5112c0271ca2d4100115cc0602040ba32ad1056082f054d09d6867b819f81b1c0da34ab106b046b1a33dc0cfc06d003640681c629c943419dc252a45e1850b4372a252b4ec10708d19ee0690069d0350c4a8e86000a610cab82002249d18a68d8f4364233e80cfc069803500356c1ac606ce0655a19590c040c060633015f9104e0ad2440ba2628107c252c481728dc9112e5cb213dc8dca275c8dee1964a43d128a219684a4405ea5167075906bfc53100800862a46c721b2119ee067e03570358c0d9c057e4655a210819042baa196486604e11a33dc40d8065648de10a08551015281534052a0200218a91b1e86c8467d019f80d400d6312782208c104c275a20c2919409250cb2435821ac919ee0cfe0368036780cc08cdb194d05ea4e120d7f835009d6820022948149e0a530e11a33dc19ec0d3a06a1835bc0d740d7f06cb81b40102e859c0421020f80840057e525e8314d13dc0d8f44e3833e80d3092fe124e8cb247ff819680cd0864445cb2421d12542eaa124e8cb247ff817a915a48c07464f019000c84066043342172821c224da4978098a2ea124bb1e2505f62ea105c2124f22f0c0c4009c703152363d19f406980350026284e9420091784892646e92374d0dd48dae036c036cc0dac0e5306dd038380e18041045f1a157123b220ee09288cb247ff817a9158e0bea03152363d0d908cfa033f035ec0da806ce06532336c0cc0864443342421d171e0b9642e9024fc0bbc87264727a36b81b6606ec06f9024f934ae8f9e487a198208008580523ba20ac347c35fe08008580457fa422c105605ea4463230081a2695de18a7244044310708d19ee06900c37832c91afe245802c02358d0d64867e067f01b201b3c0c534655a195919b6060040d904004a62020ac0bd488c643442344d0cfc068006b18364c15fe8c0218a704b60433891012992058043582358d19ee067e0d4e21a20858c7100315414a8149e1e1238481b4210048bc24659a312808209ca4421401098186609f34272229ec19948ce6484b0802478f833b820cc041047a5a121121343129212c70487ab490742ef4125117848c4a05d7025883b2804e43aff0b9a166f0a4f195709f7427d2213822e432cd1894240542cf22eac39a81a2a066522549166e845202c7016a90c740c770d2b82f0917c6899623ad080245e122d490b5085fc11fe02549106c058e15bf0cb34335029dc63dc10a02084125147ce093e4376237791b5c06dc0393039e80bc08bbf51d90cb3824205d8824a239b947c245d2135e2f8e10048db2037501249124c890321330494439c239cd1b6606dc07278375c177e895f0925080248b9a36cc0dcc06ea06f903958124c847a441ba3cb8657232bd0bf031fa214e271a10048833023d22e68453412511bf48dfb46d701b600dd80dd3070b824f937a2124a20ec249a0928894a04a7824990bc0914b0dd50cb3466101740cf542e6c169c0cca46718cae8e4984928257093e824a2252913b432cd4680115546db04944659a1b890dc88dae06db01bb00e740e1a0ec7093e86d701b88e49c61a45df412513380849244a58724d196686e448b2236d819ae465e0dac06ec2019080245e121b891b8e8dae06d981b581ca60df2027122719131c04c605f1a136020842de816e61e2a0c8481b216561f9a459c314e46f007ee46e70cb2462b818b019548cee29850cee393504004493a275913a48886138f1d0d02ae26b351c34845a06db22798272037f81cc675fe0e4c904745d7072451afa1b606d7c391d0e488dae036c01b881bb472660bc09b86177f0c7e195d0db306f91a578787a2e08789c3ead17043e8e468a06564655a18d08ddc8d087e1c320c08f8065442472284851dc78110c1c060c0bd521ae1da71e4805c10fe2839d239dd1cf48dae06d981b700dc40db206ef1c99863506548493a32c9154ea32e033022a0c150e05043b210c660e47219510a3014121bde695e1964a2bb1180219680a700c66032b236691b3686ce467b833e80cfc0d3a068501a800da806c8118a81d41188c18a92e9e8b1303a8230c84e3813a913a489870896844c84e384ea840122f090ac00ac203e921f59170467a208a0089f14fd067e06919242878921de00ea022f1467b88a310d9c867e036408b7c627c100129c6891f4e9aa11c0cffc36381b340656431a08b38627c1b6039f41c990e508dae06db01bb00dc8726615a60b9a164507260bc10c8206418f7a829f1da3865928b390c68065646cd21b3919ee067e034801b401aae124203302337cef9c371c3962889f08d10cb25162019810da08da3467b819f81b340d820e240cab8659230fc19b605ea512b8cab82e4066886a301a981aae8a920ea08ad219648d4303680198118840a8609ed229b429c031980cac8d9a46cda1b3919ee0cfa033f01a401a8c06a606ab88a241e248927492102a9d0a8005420282024d911bc1432131c2f8e0ef00f125141853ac452a123e45190cb246cd21b3919ee067e034801b401aae1242402f0cb246bf81b40f7241001124e88d3046b050c832b27298286432c90c68065646cd21b3919ee067e036801b2090243108627c1b90467c35fc237689aa094c1c7f08d106ce433f034b81aae8952100489c642712106880ec2f091894897617848c4a06bf81b100bd490dc05fe82b8c180e899704dfa138917e60be34615a394d1b5c396e14a432ae343232ca234235fe0b8005c2337b0927465923ffc14c60496024c025b8dc8c249d196485320a09092747ff82ea912ac095a154f0632168d0927425513d0868fa49150d00060006cf8cab899c8cb28200232c915541f9850f0a3a5c1dce07da040701798443c8aa3092121a411a448d26467b833e80d000d9a0699836980cac8cab510fa320c0cc08c66052d0f638c1a84d4910e0295c7b9c87b8441c065646cd21b3919ee067e06990355c136c09a6452d015003be63d8e136c881e3ae88dc648cda1b60173e089f39b50a5a07b1a319843ea854010fe832ad0d9c867e06ab9df386592320c146e06604368233dc1a3406aa3f850cb244d327f001a668cab467d0320c930432c913f609fe04d327f001a668a5a032b232ad19f40f63464183688a3ac85140cac8d9a46cda1b391b3e8cf7067d019f80d000cf60348034c81a8c06be06bf81b401b540694035001a981b0e0d5706b701b201a3e21bf475583bec1794185f4921027ec13fc7f02434421aa10d70141043721ee5436f09fb04ff1faa8200286bc3f5c9faa4e54211c02fc88420102f20e341ef04004493a234c08d4123a0a9c21a54ff903b7d14ac1dba0a081242450ba0db82002249d429221674601830181344218710cc21538fec41001124ea18e040ba85c50824048e4519811f028f22a9e19649f7450c481981150677ce20868a2e395909ff055182a581536075002002249d19648fff040ba85c5082412130247211f0126c9ed850b9019810b940b2f189d216d0ce109274a71a247d08dc519e08008fff02090123908f808fe0ba905ea50b1227ec13fc0aa33f81040044db0856424841fc044cf85c352fc8882717dd04004493a32c9110e0444040507dd1134c92a102a0060f10cc09043429c0123050dc281c51dc1001124e88d3046b1f8382002249d196484fe102f2842511a6046a046b024c81df6211603b7229581dbe84cc026708470091c8a9702a70847d19ee0d3f06c70366819568c831091019813da68d82433f034ec138e274a1b448cfa03631d0986a7081b1190628ee1a348d1f467b81a0040d88d9f3b450cb2463307e80142c854e0247234691a3e8cf70340035fc0da00d9f3dc90400505d8840930bea069436421080c2dc100141b220db1071883dd24848d234db4219f80840086334350400507921080108e1ac3137504005074a33dc0d341045443186e58102e9b3709a90400467b034c8102e84d444319803820023018285a099e0655a205d1b3c8863365d0e93452b07488200231980c681f8c0822a108010c620cf4a1681d4040bc1001124e8cb242f521b011b0486c2467d019f80d000d3306d1833fc09a88660440ba53ac150c08870222129f84cd8133840d220b5463307e80ff841001124ea09c454b8153812d409671053233dc0d3410454431843cd110c0444413b0d4606a7081b1140e0c830655a28ed1b3c8917365d0d3f09d104004493a32c941088886022201008125620870655a28dc1906051a1036233dc1a3406aa024722a9d29f40cce386b0d9b467d01a804e9c100140f60cab46cd2367919ee0cfe067b034dd0304100119648a3706418146840d88cf7068d01aa8123e8aa7443183338102e9a400cc10cb246bf81b40f0f410011d56185f46c721b2119ee067e067b034d8102e8863208b20280fba07eb93f042058452d07b69028249090d208cf706cd032ad180c0c833c4b0400501da3018146e0c831022a491c133e18034b86a10482474100119649fb846318198126828da24210033e81a66269a19568d9a4367233dc0cfc069006a3035381aae06c80503880b10a801fc046018c4f8493a2a9d1476847c28f30cb24633018d03faa1fa00ff808034402a8c060655a36690d9c9faa467b819f80da00d57033022a18ef9c10010bd486c0467d034cc09a489a742101771820022a5c0a9c1ff20ffda33dc1b340cab4603017a90d808d82467d019f81a660d2304d3a202892141001124e8690069904909110e044404050539c4d1c10013fb8249e08008927465927bb40cc08a830641832ad1b348d9b4367233dc19f4067e034801a801aae0a6e0553a7f6911a608d6142d04004493a4909110c044409d10eab077d8617d14ae0d8e4364236491efc8cf7033f033f80d20068e036701ab024840cab428d028dc154e8a13091d040046cd2367d19ee068006990347c3f44269a08008c06051b817a91afe86c0467b833e81a340d333f590a57052d0f5f84d32108048fc10011b348d9f467b81a001a640d1f04d1a1080108e247e19648d4b4353233dc19f40d7f03680366cf7241001124e9f814205023581df61f840fc12295c1dbe9df20f7690a3865921a691a6e8cf7067f035fc0da00d9e3dc91cac3f051ca8052d076e82002249d3da288120443022281d5604020405024ac125e1ee54fb9829683a4432c93dc21ee20f7687c8d0cb41cac4633014e00cac8d9a46cda1b391b3c8d9f467b833e80cfc0cfe0340035380d5c0d7f06c5834580d4c0d5b06b5835ec0da80d5703640341c0d640d1f050da238c3e6889fb054b07d21190c1f3a0bd50a3e447f012283e7405ea4a77a7cf90c4c0b2b057394b2862722c5918040aff0ad10bc30b10a5d3d29de8b1206218c4e8f97a42812c42974f458914ef82f5232183e4a0aa745178247d0c5494ef459581658435c2a5c122628fa19648fff03302320c15060cab46cd2366d0d9c8d9e467b833e80cfc0cfe06a701ab80d7c0d7f06d501a981ab60d6b06bd8355c0d640a3e447f07c110a9c09130f788a1b8f7907bcd17861df347ff82a6c143688e3024502e5c3de886260b10a2c5c15d40aff159f0fff3ddd0fff3de10fff031a017a9187e05d40ce106d046d1a33dc0cfc0d9a06c1019593b5a32ae14ae3a4e3c081982221e1bb213fc26de1964869a469ba33dc19fc06d006cf019593c6032ae3c5010020cac8cab4f69876703304318c3890313e196489b6052b829683c5287ee0f5d03d7d1ec60a0746a321a911a948cf7033f033f81b340da306c18195919568c8606419e1e8493a78f424841ea945078283814de0656449b236691b3e8cf70340035181a3e0504423e048e8f4e27a9119060a830f178cab87b9814111a8c8d4a467b833f81b340d833c090cb24f49014111a8c86a4467b819f81b340da30a3a865682002249d19649e43467b833d81a540d4e06bf81b400cc08ccb0633019591b3686ce46cf2367d19f4067e067f01a001a2c06a606bd81b501aae06c8068381ac81a3e0a1b446f011c011c609364541011f020868a3e448fa27fc18fe0c870643079791576055e0407021ad0afc8b2b29df0400440ba484c0bd4883e0b10a256d2e9e94ef42e902e3c16240c4e461f079191b5c072605df217793c900fc342cd0eca82df02dfc7e1432cd0e740e7f39f70d1a06cd0195919568a120519048e865921a411a468d26467b819f80d000d9a0352036980cac8cab428223198e6ac1b390cfc0d57027f0aa78dd021758b2e413f8f0ec11b80948882309210cb24691a34990cfc068006c10369823e617aa124e8cb24ef7877910cb41df207b983d7d3c008cf70348035fc24841e0446cda1b3919f4067e03530355c14dc0a164553a2378150e24da0cac8cab431a019002f5432c90d540d9a032b232ad0c680cde0320017a91b04867e06918490814dc2a9e15060c83083f1cd98c2fa3df90f6c8d8e46c7a33dc19f41d9b4353029bc11bc285a19649dde467b81b400cc09cac1ecf0cb246a581aa81b1c0d9a032b232ad3b8a8c630e56033381ebe8f6309dd8313d0bd486c046c1233e80cfc06c6069184908154e8540188709274659219811b448da346d3233e80cfc068006a781b180d480d26092107690126c9daf07afa769914de08de08050aa78b8321500ed5c18d0190c17aa124e9da4049b27699190c74263a608a6f1ebf1b6b1eef05d00cd90c8319571c8b0921173b8659236381b344cce19b6313e124e869006a706dac49b43859208e112810050cb34386039dc39da1572142c88de126d0cca42a4055c88ba0e16865921a411a4c8cf70340036381b340da609a28c53865923338a61c1b20629c27dd13e68608188d0a7f054507364791c1251231e093e45470460cded4759c401475ac65942728eb4c32c92ea08a7303152363919ee0d4303681c848e880bc2836706568467a11a108b460f629c8314e17e60c0a17c7183c1e3d049445e1232cd14ec098b0ea322a38151e0a8a049f21bb11bb68dde46d7036cc0db80def03810380c1cac0e7a08eb0282c19948be3463b0a2785e1215712e880e164386236b81b660e020729837c8137e91d604e3226a817c68a0b02fc0a278493a366929c68cf7046f1b1f8659219810da08da2467b833e80d540d5302a20aa785e121bb11bb48ddb46d701b601b660def06ff838281c060e5604dfa2828131c09d7052322f8d181c13ea17848df2072b184e8c2609c684c59bd685cd0bbe822d04108547022d80ab89bd3119f0c43189f0cb243482349919ee068006cd036980cac8cab43191cfa8553a32ad19bc15120ce8332a1904198219f4346e19668dd24375236b81b660de3039d01c300964855c45d7029ec6654200910f408720821054239050e770ca811498493a29fc39041c7d126d0494436b236c91b5c0db3070b04525095015720de0254a19648d4e0368028e91906198209288cb34254014f833aa177a139629fa14a40790453b9cba846d823a80f208a52395308024659a170037400410423a0249937568dd24857a17401b5c0bab34410a4f0791a2a280ab8870c46d981ba820828b873943049446e38376ccf8415710a78332a18cc1c8e4e53065686350195914348d9b467d06a68401210a0084c13f214a40a4f03c823c8d11d4188e448389228e19862a840121251119e8468422d022d8cdb42009119e84684213020cc2084294818cc0538142f0cb246912349919f406800351036980cc08c4221f908af027a270906a1c1b913094178238481a421004849244932240c81dc14d8e35412511966895e02a4012491ba486ea46d7036cc0e740e4f066522e6c2ef4249d1b1c8d8f467b833e80d2006a0049b2224c803c37481bde0e160491226fd0a20157219648cbf075583bec30be8fe64364271010cfc086205658358c2c047130315431a814dc14320d909c33433f03208ce0c18002f5410011b3486ce46cf233dc0cfc0cfe3809040046c721b211b268cf7033f01a0019ec069006b18344ce0041981222e17aa19648d8e4364233dc0cfc06d00367046e8330436390d908cf7033f033d81ac6704e19ec8cf706c7062a820f04108481822dc25946fdc1956865643210319c0bd48d7f4361233dc0d0006b0067f843a0d604702cdfcc2e4c33442f0909040a4742912304c325436690d9c8cf7033f035fc0da006c8359d0cf6034801a200d6408174874061bc15fe884608c50d9a48f786ce85278321c655c36691b3c8cf7067f033d81afe06b208741a7f84012233d0dc48dae036b0378c0820890309650c7e228d076245b98eca85bb1a6a8583a6ef0579c125122e68db303750124912be095e05dfa15711ca486dc1c3711d604e326f304ef438691b6c1b9212bc1572190e16ba178485864dde02fbc5f1c3ffc0afc86b046b1a33dc0cfc0d17035d01af80d90109f05d502d6d16b48c8711ff0bc24583a302c2c3422bc49b43f090b703f0e285a4842092886d646d9236b81b660dd203930376c124c9b1b0bc1092648ca1149840122e1c124c849245dfa1070091085b2160f0b2e351504944659a36c92cb88db305d58376c1cee11494ca8093e8cf20400820022198d934281c51d418408e3c249d19648a6206770aa7847f0321c123e9854195704004216010c040bc429ccea437490dd48dd746d7036cc0db80e53039d0393c1ce66bc208008927467b01a4034d6205e112c13aa0e248e27438a236b81b660db6072981ce81c9e0e7235e1047c0541051c85970fa383482348d19ee067e034d0360835c626ea36a88d0e4687a344d19ee0cfa034006bfd0d400d93022406b4d153c13aa118c8893351106dc072b90a786f7a37c91be68dae06d9836d80e740e4f08a4a39c8d8d432c917ce0c52462101981161c0ccf0b150bff134d0d0e4689233dc19fc06d003560681c553c19f119f434ce19ec8cfb467b819f81b1c0da334450c2e0c5111a713750bc246dba6c650db80c2706118395c5f1c217840bc20fc40bc1001102e886b467b233dc681c1a4049b432c90c580c5b147504a6127d19d4177f06d646d9259711b5c0db30737039dc33a84526080088fb023e0205d21e68cf644b51af784cf8817820021b011b0686c2467d033f80d000d4f06a5033fcd7f46ba42004205d140e08fb0a39047e047d8f7a86bfa6b8919ee08df309f0456044989368200225ec12fc69be17848b8602f022efd33a88c2306138be3867b0619c40bc2cb83f04247d092088fa33f50c1b344f092746bfa360919ee067e068d0348cd6341a000d8417aa1afe8d82467b819f81b1c0da3223b0cb246170c5285658580847102b2ccfec69ecd11415711c2c8e1a46d7036d8337406e408d109364921023e848fc34dd33f6247e0a001ea208008580457fa69fd15960572210304004493a12d835388cf7068701a281a3406b006c7046cd118c8580457fa2118105608174879a33fd12ae0680048da247d0d8408e74551069fc15940c53460110fa8493a33d80d2009364d2f01001124e91b344632115812ae08174415810500b0091e41237047e102f0acb102f074407699a4f823122319216608ae022410f38493a4410126c9a5e21670580457fa2b2815c617aa183c0c1a0bd5040046bfa1b0919ee06800687033fc08c488c6445711da844b0231913a69a3f1a1f0456126d0ef3075181ea9238e1d9210ce0432021701d701d84075a074185bdc75dc34391a268cf7034001b401b26688a161e2c9e10048bc24260026084dfc28180a000ec347a7a471d183c0c1a02f5235fd1b0486c2467b819f80d000d0e0691833fc86bc33290ba068d621e2368e19f41a8219ee0d0e118d14e40d210952444d1a2a866522f8d1cee8db31cad05d80bbd0cb3436b236c91b5c0db3073d839dcb9e4173817660b3b16cf0c4a04a92228c59bc307c2f541041099428ae11ee247e30e01f9a340e18aa1b6639de0e74332a0f0488ea04932684d21c6374e19f6205e1a8606d00818066086e701c10121e148a10048bc242600260c513412511966893e44b102eb808cc8cca45cf08aa8659233ac86ec33dc6d5413891b5c37be196486e206f799f7847b8817846f849082c024790248433f868f411f811c443ce135427ce119e84684271227191156088e338d0ce60bb1093e445b08cf861584e28659219810c645d3e0bb02efa113e2c8e20dc8b0746d98e278c9d88cf84318216c2e1a942d102f0cb34376237791b5c06dc070b01c981cf4055c45dfa14f01756332a196686584657a334c19c6332a196688cf425921b91175c0db60665238680a781572098409970818040b8330419f80d9c32ae124c919420dd0fda07bba33b8cda433dc69fc2009092886d6037601041113424fa0a5807f007c719a8851321451099031ea10048daf07030104108340833144d19564483866641fbc0f674503026b808d0996446e3a22cc1b6619744375023a849143f78100484944cc4a2ad8200c873a46d701b881ba408cf4491221381166094a0cba0f67824a23d9d140c09ae0cb2222cc32e8894a04a78253812448dd24375236b81b660e4703860393c0ab88bbe42a305d8824a22f09127c86ec46ed236b80db00dd206f783828124489bf42712287c20388c0a0a490bc24467a1b891b8e8dae06d9836ec0e200df2021521389181615e218ec0c370cd907e043080653c7b3c15710a8c332a18ce17aa0ba0332a140c188e46d98370c1b8e0ddb03860390c1c9e0730073b839f8119e84684455822381fbc10060c9b03d4d092888b60545024f914ee157213c409fb082b83ccc1fbe07d403e303f5d196498c50c912186030be8d8e46c7a33dc19f414e7435002a4c2754125119648cb347ff863b118c406320a75863fc19948cda02a3019810ab88da246d1a29dc19f4067e049f21a301aec0d7e06c50360812a60baa02f521de00fd8864205718301d16bc84d011ff0802424a22f091894053c02ae22a2c127c889f044d0253c0820866c436b218791b5c04c805f7837bc4e3463a10a78055c4545845e84012125119668cca42a30157114ee093e4241025880fd88bbe45d1a1138082086d646d7a36b80db00dd2070502489143c05224523a265c18fe0ca646cd233dc1afe06c402f52437015c6301e1004849445e1217880be40c670565062a4127c8a8b0241025880ab88bbe429e02e8d089c0410436b236dd1b5c06dc06e9037bc1cae092245f1a14408eb4200917848cb24659a226814ee041042ae21b591b6e854606d701b7019948def072b8332c17c691d6426102fb91b0c8d87467b833e80da00d8f2409080245e1231281b6406ea06f90381c0e5c041044c7811d8138c91d604dfa248918568a4202fc0a2a824a232cd171605c607d903ded1ed48bbb42960452c820c2e1c0b843f0a0b2c3b1e124e896b025a09368297114086e9236b838242e78665442bc2494100119648d4306bf817a921b806180a4204f68659230b8627c2d082b44319c5a3426e90cfc34da23ac2f8e0800891f424825280c234367d0d00347e0b9c24fa1cac2f8e22f618aa1a341242138c91d606150be388440d9a86db072885cf919b84d7013204dfc521840bc20090e748e7746d7036cc0dc40db202342113820846025096c180e03a8183582f024440665430985f1c49090d208d234693233dc0cfc068006c7036681b040da6032b260990bc44aaa0bac24fa189e87d421b904944659a2a2c0a8c093e4665237790db839ea1b5c1cea0e088e0a4705a36b80db00db30381039d822928a2b480301738155c45ce080084be04bf03a2c080c518a080098034403810180bc80bce2e8d0cb24bf485fc42fc88c2e030c0178817940c4f4bd3a36390d908cf7033f01a38123e84904237178382002249d110e04440201020282dea144b2e8d0400420202038178e05e62e4d092749238247d092097ce423702378094009420b7a85e9d0c4013bb4627a33dc1b1e86c8467d019f80d3011d304c517c18200232c92f4c97bc0b998520c0cc0977c463185cad082804160bc4035fc21b809d64627a420c35041001124e8a930539851cc276e134e049b2597c12ae047c047d0205d09cc082e0b29853ac0bd48c4f4a720d7f842188178bb8970d82002249d2f1e9473049b223dc12ae047c047d04a842f2a8cf7067b05e0d102e8bc30417164f86592366827760cab432b23338b1ac32c92e661483033025df118c61783467b81aa827760aa742a115af8493a1a401a860d7f049b243700a844e260cac8d9a46cda1b3919ee0cfa033f01a400da80d570a2c8aa78200232c9080c080e0bb0230b819740c4f46c721b2119ee067e06cb81a380d9c091f4a500cab8200217a9248e0d7f43602247d19ee0cfa0423811f811f6084306cd01a880d981030293f17450c550cb2432b236691b368cf7067d01b400da806680cc10f332e4d14641b1f07024703236b80db006ec039d0385c217251960cd8332a19649733033022a1818840aa744f524a703554249d0da08da6467b81a000d540d262dfd0542126d0cb243190333818cc170511cf04004493a32c92e1c88120443811101d56092b02f52491c25420d7f46c12124119ee067e0345036681b4606564330218c818cc239e0fa8040046592205d19ec9210467b830b891ec29c8553c249d0d148d16467b833e80d200d56049b21508553c34680d940490446f8237831b41001220e205e178605e205e302f1c0bc814dd090104840123e8490447b05a0c2dcc15cb0af116d082002249d1014047e047d8597d128416d4032b236691b3686ce467b833e80cfc06d0036a0355c91e4318c2c4e14830b1a8cab82002249d1ffe08174ae5858bd110c08870222022281d0c0746074b03a980ea8875603ac024ac125e074e445f012f0254216b2431a0319c254c88e74368233dc345432c91ffe065646cd2366d0d9c8cf7067d019f81a2e06ae06b781ae80d7c06d0068b035ac1aae0d6e0364043810cc085740597a2ea80b188b8f02e40333c0b3808e74751a2a9d0a0c0b82053f81500229289024749a36cc16b48a5707018382c18fe0a0a148f04004493a32c91ffe0bea0a62219591b348d9b4367233dc19f4067e0368034581af606d403440355c1adc06c8091e0313d188406604b2f8205d110c0887023005988165e8aca29df0ace0589053b0473c1001101408f72b5f06d646d9236b81b660726073b90a9831a01310b10c4ebc330458b918c616270b200cab8493a58b918c60beb090104d052c4e04904655a11b82b5e854204ab811f011f4163546210313d1b1c86c8467b819f81a640d43069b026e8956432c90cc0864446d1233e836643098585c57c8b14410010cac962146cfa10580d0055562c3a3b1e1b3486ce467b819f80da006c82555065645f72366d19f4361e080089274659212d82c108a62053182a9d0d548d5646aba33dc19f4067e067b01a800d1c08174248210580828275a08008927490104840123e8490440ba105008dc15af44ab811811a1c86884689a33dc0cfc0680036801b381b2612aa0cad04004493a2218110e0444024d03a0d096c0460468721a2119ee067e036801b38254c195a165415ce0aeea5304741c1a006c9c57310fc08598020021f180fcc8ec7492f84840248408174315222481b2691d7118d15cc42cd07e087ff8fdb8493a56a02b8e849a2a5915a74ad6856c408008817467b219f119ee0cfa034501ac01b340d5e057f232ad0cac8aea431a0319c190e08e744b5148e823701f18124e925f126d0927424c0497c2420120225350b2b296904004493a5588102e959f424c0259c24041242124e8cb24ac4236691b3c8d9f467b833f80d000d0b06990350c0d5c06b2068f816010920891e45970153812d415594533131b86592195918c60beb0a5a22cb816561572468d21a3919ee067e036801b20189e8c4203302249d19648a62053182998aa9c1241123c8a9702a7025a8124e8cb24ab42299824be4a6a19649563467b84c6d1976554e1a7e525619ec867c467b833e81a3406b006cd0357829fc247a1b3e953c434002a5c1a3e124219f435ae08008cf60685834c81a8606ae06cb8205d2a780cab432b22fac2a869542048f2519068dc116027a428dc0c8889a742d6026e922b02bfa1b3c8d9f467f01a001a6e06b2068f82bf9123c84580575240c5293a08fe04d3a26188d5c1001124e8cb247ff8484024be1202094d22218110e0444020102028125612a10a7e01241123c854e0a8284a980cc0865646cd2366d1b3c8cf7067d033f80d5c0d7306bd81b500d640668457f22e5915d48b57168d06d046d1233dc19f406b006cd0357815fc91ea195714f7467b81a281b3412a80cad0cb2436804a980cc0865646cda33e80d404ab61ffe08e745cb014e0334432c9188410dc488b866086a1835fc21b813da19ee363a1b348d9f467b81a000d200d1f29a304004493a204c11a6046a049983bec1dfe505e19ee06902485123f092284908248436690d9c8cf7033f01a400d9013cf189f04004417020ac092091ac118d0bea032b246f031541001124e8887022201268224c92a106872344d19ee068003680364c8734160122f0358e19568c0746cd233dc3624200922928db306d901041089c0468437121b911b5c0db6039d01ca08a3c36cc71dc23eca4f41910655c11f832241001190e05ac048fa2479152e041608bb103182002274d13a4841402a7049086bfa33dc68d41a301a360d6206cd8247d15fc8cab42d609028471011c031b410884f542a1818840c4f46c72364919ee0cfe034801ab024842a9e14e424da127c855c48a606ec8633066085878b22865921a411a4c8cf70340036381b340da60627a195918840cce0cc1047c126d0db31b6510060ab90cfa28b50f3328a90a9704b3849091a448cfa034301a8808b040c60d40274a124e85420549824d9128619a20800892749d285115110e04440747a3abc2560862008de832ad180c09eb4a160d4382002249d2848842e0a1584e21285a12134469811a8125c0edb492381880091c8a9708de832ad180c13bb467b8342c1a86045813dd0cf6467b93bb86592315c1dfe06564909a366919ee33da1964940a0a0e84e2118ae0eff0a09865682002249d17961416446983b6d248e247a281a86000655a36691b3e8cf7034001a401a3e502e247e12450921091f82002249d08d4140427d90660432006708200232c918ae0bc605e5819591b348d9b46cf2367d19ee0cfa067f01a0019ec069003570356c0d640d1f092101241249a1252216b0927465924e21178613b749dda33dc19ec0690092104f3c189e924506c7a1b211b248490467d019f819fc0d5b06b181b380d58124d032b224d9199c04ac154f04004493a30080c000cab46cda36791b3e8cfa067f01a001ab606b2068f82bf90920882e09268205d11ee24da1b1c0d9a0627a1800655c32c9275c0c4f4300030fc1956866046cd233dc368432c91b1c86c8467b819f80da006ce033021900655c249d19648c2e030c03aac1df605e207ad2313d1b1c8d8f4364233dc19f4067e067b01a401a860d5b03470358c24261242048fa1241249a093642560255c27b44ac01d1e0edb096824d8c0cac8d9a43672367d19ee067e0340033d80d200d8b06ab81b201a3e121309210247d09208c4f49b68c43840ba23e808dc24da0800892746592337c154e8942049b223dc102e882e25d5040046592318c17d40beb09a70484c26829343040ba109015fc86b046b1a1ac919ee067e067f01b400d900d9e268d0cb2467b233ed19ee067e06c7036681b460c4f4655a336c3304100110064c9619649331467b81a400da0124203302247d0d1c8d1f433f01a000d900d9f0627a336c655c32c91a340d8e06cd0247d189e8cab49212336c1a4c866043400da6865924c082620131b467b81ac01b1c0d9a057f24bc4627c249d0d2006ae0921024d9095808fa0553a355d0cfc0d63249d0cb244b5011b809208d1a4347233dc0cfc06d006ab81b200cc08aa7466f8c4f8493a153825f2894202510124108308d1b467d0d02865924b74189e92ea467b81ac01b340afe4655a16b019b60aea43302357919f4368a124e8cb2434801ab81b1609364621a23e819b60aea0655a2bf923c6367a08008d8e46c7a1b2119ee0cfa033f034e80d40068e04e3812410828274e080089274659217a91afe8d824361233dc0cfc0680068d01aa81ab406b00365036681a460cff032b249082426091f424824934126c84ac047b82a9d102e8cce05098238831b4497c248e121025530a7309d5102f464189a789028cb283a8129b8633818d0473c32c918c612a10cc1089f127d0c820ce10a8606210313d09ec8d8e467b8d4383bc01001124e924209098247d09209275467b81ab81afe06d002f524a111b3686ce46cf233e80cfc0cfe036a0355c0d64495208008cb24655a195917d40c6303302310819040c4f4364219f81ac60afe42120aea8200232c90d5406b006c7036682468865642a1023e811ee0aa7440ba3338105c0afe45752313d1abc8c42067d03688330432c90d208d234693233dc0cfc068006c7036681b040da623ef123c049b223e811ee0817441702ba857f4100108dc08df040ba2b4808482bfa240486200347219f80d90313e124e896a04b389368348233dc1b1c313e124e8cb244a10250c154e8a8603302318c334410011a3406aa06ad01ac01b340cab432b248950cfc0d5f06c1017a917d411eb15fd04004493a32c91a460da3049b225a80920894202370237c154e88174543010900cc08afe46318ad28200210b80864205e19648cf6467da33fd19ee067e0340036381b340da3036111f786318313d1884198219648d1a43472347d19ee067e0340035fc0da006c806cf817a9189e865646210318c33042a9d0d1c867e1aaf0cf7033f01b400d9043ee084805ac15d50bc245fb11e082002215c10be205e1a3c8cfe0d6505ea4633865682fe066c8208210a04f9c26fd13e689d709c90448102f04ca04c98a7e83400d1385e1227190c0c26fe08008cfb069b0439440bc27ec13fe3aee165c471e1784856e04c90164917de271a218610ce086ba34391a268cf7034001b401b2643ee19ee35fe189e91750d9d06420bd506320cad04b60433846cd23581242161e2c8e159417aa096c08670597046283c22321c3c543ddd190e1fb223481a3a16f404340655a46984dd433f869bc34dd19fc367a0cfc1a22233c366e165c3b1e19ee366a1b348cf71a9d0cfa1ae70c131387061c0cd906e448b2236d8173c07280bc10db306ed893e86d986ea85e1230280c0819d21096233e196686ec46ef236b80db80e160393039e80ab885e045dfa2e788aa4125112c6115342ae22e781c3685e0436e0e52857fa1b210cfc358e0cfc06c80c5509ba134f067e0d911082127d04944659a376c0e180e4f073b84525127c8bbf44b182eb80ab88cd719950db30386055c824a232cd0dc486e446d7036d80dd8073a0394024f919948bae177f0d664340069c86d98dc785478cca86738cca824a232cd175c09630665215710e748dae1c2d0db31c9f0bae19950e4f073b840182f042f091cac073805f1a32b91814196210048bc2426003a381db40f2a079d81e09140c087e0837226fd1b6637ca08008927440ba24d9108c04b408c5092742510251833441500149c28ee10de0877082104004493a2218110e230a080088c64231211081e66446e217832ca089424da1fbe1104088381de086bc36090cfc368e09288cb343760378c0e7443de0e748dae0e4d08024393242611b5c0872043d10e286658cca8659233d92202433a196486904861a33dc185c411a17848bef02fd0658854309ea884f90e082f522ba9213a1b02127c8cca44830152025941001200a249e0cfc33ee1a1c8d13467b81a000da00d93084f83f7c8704100110b442261d5e4382133413720db0393a0db0381a0dac1042174e256e19648628461710bb833b06608659230b885d41001097c097e09e904004493a431c102e88ae042d011892166096b126d0cb2467b233ed19ee067e06c70368c85e4249d10c410b108598936865921a411a4c8cf70340036381b4c109f08500660831005ea824a225c812ec24fa0890231a124e90a4196504b40457846284b58223c463437490dd48dae06d981ce81c9e1006177f0c7217c70bc2430a018485f1c32f849b4249d196489330cc106760c550ceb06210c53867d0d5e824922499090808ee08210bc243932393d1b5c0db3036b0394c0dd40df205f1a24990c24107c09c5086202b3058084310817867b86ba8200215c816b6883f15ff0cfa1b1f0dae0dd90817436121a0067fc33dc1b3432ae10048bc2426c0181808208837138d04a60bc10c2609c50dae06d981b580dd4041042420492873b84018830c20090dd40df2083322499106e26fe10048db2037501041120e124a1b8e0ddb0727811a1119e849445dfa178112c4094f127d0494453b0262c205a8db306ed837dc1bf8070c073b82728200c04ee42ae22278151624fa1b5c1b5a1b1c18a214a60c221375053802930aa78401236c80dd4049244932241c08ec104209288def46f9a36b81b6c06ec06eb024f90904124a13f613d2150c0c4213dd0a7313ad080245e1236c81be40e03070383958137e89c6430302f8d0bf00a2b4513a11d8141689ae08210802424a22f09131e04c805f1a394d1cac8e5746d7036cc0db806e206ed836dc119e893e4459841082a0015280a08285a09fc13a2200232ce102e8936467da19f8691c19e019e6332a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21918 26013 == neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21918 26013 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [45, 65, 78, 90, 99, 108, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b45 b49 b54 b56 b60 b84 b96 b103
