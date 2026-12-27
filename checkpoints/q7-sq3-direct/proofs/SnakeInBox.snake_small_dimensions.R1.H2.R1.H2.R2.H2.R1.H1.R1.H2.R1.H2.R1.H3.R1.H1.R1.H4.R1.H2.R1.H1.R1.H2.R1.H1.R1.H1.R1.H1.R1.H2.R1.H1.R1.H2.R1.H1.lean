import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 1275158531))) (.fork (leaf 4496384003) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 95118293049477)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 1187857)) (.fork (leaf 18143082815497) (.fork (leaf 26939175837705) (leaf 44532435656713)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999399)) (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 31339638464533)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 31339772698647)))) (.fork (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745223))) (.fork (leaf 57730333745221) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 119311039013001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 52232104534087) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (.fork (leaf 44535523155985) (leaf 44535388905489))) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 64327672078421) (leaf 51133264076821))) (.fork (leaf 48933972254741) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206597))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 135804250415255) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 1777753) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364353055))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150))) (.fork (leaf 123710025113761) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 108807751488355205487820840)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442033838) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107217) (.fork (leaf 141303419363537) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 70926621139033)) (.fork (leaf 66528440295513) (.fork (leaf 66528440164409) (leaf 70926621122649)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 70926621024345) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 70926889607261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 70927023824991)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4227457) (.fork (leaf 4325761) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4555191) (.fork (leaf 4407743) (leaf 4489663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4473319) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4489711) (.fork (leaf 4424177) (leaf 4456945)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 113261777895476)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 113261912113206) (leaf 123157516910646)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 116562057658446) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14227824724))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971)))))) (.fork (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))))) (.fork (.fork (.fork (leaf 37984780302) (.fork (leaf 38253281302) (leaf 38521847846))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39058980934)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39998783592))) (.fork (leaf 4964915) (.fork (leaf 5046837) (leaf 5046879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41478251061) (leaf 5128759)) (.fork (leaf 42149421623) (.fork (leaf 5145195) (leaf 5210739)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5292603) (leaf 43491762747))) (.fork (leaf 5309055) (.fork (leaf 43625996859) (leaf 5374599))))) (.fork (.fork (.fork (leaf 5390985) (.fork (leaf 5407371) (leaf 5456529))) (.fork (leaf 5472915) (.fork (leaf 44968337983) (leaf 5489301)))) (.fork (.fork (leaf 45505274433) (.fork (leaf 5554845) (leaf 45639508545))) (.fork (leaf 45773742657) (.fork (leaf 46310679107) (leaf 5653161)))))) (.fork (.fork (.fork (.fork (leaf 46444913219) (.fork (leaf 5669547) (leaf 46579147331))) (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 5767863)))) (.fork (.fork (leaf 5817021) (.fork (leaf 47787254343) (leaf 5833407))) (.fork (leaf 5849793) (.fork (leaf 5898951) (leaf 5915337))))) (.fork (.fork (.fork (leaf 5931723) (.fork (leaf 49129595467) (leaf 49263829579))) (.fork (leaf 5939787) (.fork (leaf 49935000141) (leaf 6095583)))) (.fork (.fork (leaf 6177513) (.fork (leaf 6259443) (leaf 6341373))) (.fork (leaf 6349397) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x324d014b91ffc0fff3264993541f4e07d40394039481d16074603b603b681e8e0f6303d901f181f1c0f9f03e803e690eace4c2424d0141814d40a5f327e22148ca08a0ee5e78a2848142c0e0f470923ca91e3686b406b70361c0d6c0b2a1cb8397687ff19324c9aa0b2a2807a3dd90ae80aaf7f0d052e45b323ff8c99264d5326ba150814ec09d6027601e1972bc8b2a050902858a01e8f2a478da3dd90ae83bb910098219cb67608cb0fd2842cd08e08d6e06c3a1b200d68205f036e013291416895a81a164c93252dc24829723ff8c9925ebe44e7829a8c3c20728074581db01ec607c6c8fd0ffe07ff81e791e8ce1e17250a273ef5f43ff81ffe649a07d381f500e8c0eda07a381ec81f1c0f9f03e803e690eac849a32588289e1bec14b910a40a2732531927914dc04420443881847eee16249a4d05421e78a38491adc059a20af61e1432e0273ef64c3ff812fc649a07cfe49984ede1e187ff03e9c0fa80f4707c701f400eace49030f55e30829723ff815d6200f465d2331919760cc70334034fc76ce077a42761709109d00786722da56cb0f4414b91ffc0fff049717af9139e04e804e90274c14de05300533187840f0c877a47d381f501ca40746076d03d1c0f640f8e07cf81f401f34e45b722c03c6d0a22437d4ee4235b81c243cf1c59d0ffe10771881c7d559159c3c58b3a08028ffe21bea29fc0a800a7a050f03ca9c740883a045f02c9c2a6a8aea252b81f01c85e1396040f29348c828e419444d990cd11ac8d8e43642336d0d680d6e065d8367c1bd60688069de2e3823921230c7ae88b6120f047246b3a1ad90d680d6e06f101b20c83a6414720ca226c091808d64483a336d16960cbb244f0b5f823921210120e8b57c65f08e3720a211e9113624c819c508e3462d254d515d463d7023d2338919c686724673a32ec197c06600663819a00d0c0d5f0689032fc1a7c0d5e103c221c8c7728b5731f1a359d1ad486b646b921ad01ad60d6e06b9836ac1bc40df3070901bd816bee21502d082d2825d60c7a53f0230e815540bef0bb9040149cb0207912ac0a9e020e21ae91aec86b406b581bd00da18b56091863b9443905f850cd08cd2465d832f819740ce2067581a201a760cea0687188dcc77e8d8e436421ad01adc0d9f035b04e5b16ac100508e48907711ca21dc3d34378a0802847271d58241d902086ca46cba1ad01adc0d6706bb84e58103c89564deb040146c721b210d680d6e035d01ad8272c081e44ab02a7820e411c90c588ffe0593854d515d44a5703e038dd111360450317da41550918045e065d21979197e8cc6465d832f80cc00cc703340336c1aa40d5f033b033cc1a240d5b069f85f859456891e7059821c816a40b5311ba0319d120ebae2719c8d8eb1ad85ef4c6a48d8e436421ad01adc0d9f037301ad81bd6139631b2841553c5432ea0802881f040f212e81556099371742158909420a923fe90400422f0235919b68cde465d8198019740cd33d2b0ffe0bde98bdc0f8084004200a11c995e2857410810403d0908090745ab98cbc272c63381264a32ec19740d3b04072207c103c843ec65905a149f50401445d0119811ac881e466da207c19760cba20ab0d67435a0378a007c100508e48b66462d38c14c5ec630b040f2359d1ad486b6435a035ac1adc0d9f0373037581bc40d9a07090264d415609760483a2e2d1696054e05afa158916ac0b0a063d218482c0c12e81556099342142367d0d681af208028dea437b235ac1ae60d7a06b90207909740aab085108e3422802278269a415616345f5e08008b6642508255cc41c8b8b43432343d0ba40cbb0331032e83d880ccb27430993710723439197c0cd240f10401466da19b919760cbe065d03438c5aa88be082aa207c08a0081e710717c2820021005c43ae21502280264d517c203a10a4088604298215ca49a8cba432f232fd198c8cbb065f01980198e0cdb033a01a181aa40d5f033b033cc1a24067206ad834fc164e04014471a3ff881b68a7f029d029e8143c0511079523c6dbe5007c06578a5499c450e02d711b989d11b1c86c8435a035b81b3e06e606eb037880d6c628804c9a12e8c42a881e422f0234c09f80a9e023d218990ac4c4d94605016840b028b0a16bf05b245b3218b112ae620e45c5a11a808d0089e04f3017489760900f45bba1858123c8b8e0633a2d484892322a08028b66431623169c4728de246f1a1bc90d680d6b06b70359c0d980daf06f90383c1b44625042420403d08bc091e70599885497608b5304c9a30a818ce895604ab831ec103c8b8b463d22fbccd34238d08e48b66431623169120e848c05ab811e9113c2cd031071887518ce8993445d0324c12ec0494463d22e2d09c00bde339d08e3711784728471a11c90de88deb435a035b81bc406c831158241d09180b57be4b04842f91a1178807ce55511a6046a310d988750de88deb435a035b81bc406c8c40b620e310a899386cfa36890d680d6e06c701bcb102c16c916cc895e04bb0140117168c2e49f105b245b32128412ae09ef45c5a182103ec14501667058e08e48ffe2926a32e90cbc8cbf4663232ec197c066006638336c0ce80d52033b019c81ab60d3f2f940e5550f8088d32f918241d09180b572f92100f85138166a0b1c3ff8bef60756424d0289c165505aa0a80fefa0a5c8fff2f8517c5d125c5ebe42740274813a60a6f02980299814d4601e07cb81f301f3607ce0392039280e82074203b403b480f3c0f3e07ad81eb81f0c0f8703c221de15c4c0fff22b403e790802847245b323ffc4d408a7f029d029e8143c0511135803c9d0f18e02807b922ba8c26c4a5713e701ef9c054e166158938618c32086b406c718591120e880f04ab02498c32e8dff70a9235ac12ec04e0b7db605742f7017f1138e09c604c9b1370ce742d991af60d9f06d5837f8c2bc895604c9a25d846eaa00a08028472456501bd11bd686f6435a035b81ae60d7b06cf836ac1bac06ee06ff01c080d900d720483a10f8103c8956054f0264d09c0280248b7026bd17b60b4f020c01850583c4e5949db85260802847246b383638103c843e120f0b664565011041af60dab06ff010f04b048bdb05c5a25d815549d3608028dfe438021ad01adc0d6706d10207912ac264e1594044109cb22198131c098f055f0359d1ad486b6435a035ac1adc0d7b06d5837cc1c24043c12c004da87ff82148110c0853042b949351974865e465fa331919760cbe03300331c19b60674034301a380d2806a406a90357c0cec0cf3068901a400d2c06a603390356c1a7e5f2803df382c111a6046a3059984310d6806f4306ca498f073c18b118b48ffe06cf83858c1ce8dea46f5a35ac1adc0e1b0709183d018968c2a0617018580aa80c6745f5031ec15ce8c7a45a916228316231691ffc0c0a03040303815360c6742f60324c0adc8c7a42d09fc485b3383840a00895e04b7a916c4c9c2d9949ee0c2e04f7a7c09094205c60f818993831623ff80de80e0f3066230b80c2c05540633a2fa818f60ae745a9605785b3218b118b48ffe0625a14011814060806070257812de8a9b0633a17b00ba40c9302b722e2d18f485a105ed8255c19248993626e0e1782d921888768214020b648b665caab80a9c05ae0563043a13f00c4c8c0a030402ddd0ba405d405d302b9d16a46092435a01bd01c1e605745c5b81290bdc095702a701c3117468d6e0df10b6646f703858c0948e1246b7037ac17168bdb04ab815385d1c238d0b648b6643162316908d8cbb0444d8227813cc0c2a05d38185808f49f024633a24790b8c0b8e063d8322916a405a1302ba1ad01b3e0dd6038101850160e8abb302f82e2d1bd48deb46b5835b81c360e120b110c7a82fb025d80bb885fc44c9a1be913560d6e778906f48bf10dfe46ffa1ad01ad60daf037a037c81c1e0e17302512ec1185580ee11c6862c462d2117808d004fc023d2189989b2acd006050168418ce8c930fe20c7a8471a16c916cc846c65d822278174e047a4f81212300b8c480f45c5a17d8cd34eed53bba04683e7f277548ebca8387ff98085a49a8cba465d8336cbe50b4d61ffe0f72652bad35832e1804d08680e1e071301c681c740722039301ca8bdaa1c5a16cc8c5a6ff0a2e1c0b88060206030181018e6063a072b83a3c1d24076e07a503d9c0f900f0f477bb7fb80fac85140629a1c111c148e0b438321ad01ad60d6e035c0359c0dac070006d1815d8a26817fa0aec48bb078f22c9cbfd05c20954908522926a32e919760cdb2aadb7ca2aa84100508e4dfd1440d8103811fe0480024083a281024040a047b823ec1cce87324220c99cafd517f250ec00ecf076b83b890a280b273f7f4bf70200a2d99bda25fbd4547815201e660f5a077521e01b7e520babf605fb9077f175503c4411c918b4dfaf4519028d811f40f4f4773a14512ed515a87cb57eb4baa81df2be5405760593c929af6897e89126c0ebe03b081d980ed45ed50eb5040145b337e11127c093f072f83afc0ec00762076703b3c1dac0ed7076f03acd1d6c85760f8ea35b81b4411bc44c9a144410a4075c4763a2ba88e28ca5705970ecaafb483c180efc0e66077f03c1c0f000f0b077fdf798575810ba4de415d8164e5c282ccc21e05941e0511050f02ba80f048efa477db7ca5a49a8cba49aa5f28af8f12fdc0aec5f624737039cc1cfd7382beba5f5a42ce03cec0f59738214560798079d5ce0afab215101e640f57b9c1040145b322c9cbe5288522926a32e90cbc8cbf465d832f80cc00cdb033a019d80ce45f414547815201e660f5a90355bf12dfba238d08e48c5a4519028d811f40ee752ed229fc0a220a1e03c521e45be50079c64fe02d8d16c485a105a911364b78429fd33651b5655242c682f9488a3be3f047a62fa0b5f8471a121016961fb708f5045e08d9057405750ce1c1ea45bf1059383cda4e7414b91ffe0eaa075303a581d3c0e5b038803ab80ea88750032e17bfedf64233c0a5c8fff2f8217bf9be021d0a0a5c8fff03e721970bd9284e8bdc70fff2f79a15000cb807cc072503b481e7c07ae07c38165ab42c14b9bde084e8bddf5ec9b2f3052e47ff97b940f980ed203d7165e50f088a2704e94652829737b2513a45ede0733838b8ba683a6abda25ed4039703abc1d560e97075103a9c1d3e0576b9c1049a051397b36e99c100508e4840c040d48148200a206c1d140e92870509db2f61239181cfe0ea6424d0e470fdf576e11c6c0e6f2e9a0e9e8471a14b91ffc0fff0467824b8bc5a885204298215cbd5e8478047901c91bc0c1ca2080088e3431623ff81ffe5e7842ce02ce81676059e059f039180e7c0e7f076583b381e760f5603d603e190f880f8a03e323e3c0f9008ea0477020390cb8057608032276c0cbc8cc6465d832f8198e0698034b034fcbd0a4fd50f950f6f45751737c0b648f066e8203ded15cc8b1a2f3d02f985bbc2a5c181e2bde1ffc0fff2f3201f301f3487ce072501d040e840ed2079f01eb81f0e101944ed832e9b2f28cbb033408052ac8c3ff8bcc08f2f2f030f63af1ba1970bbf85df7439b0100111c6862c4407232e9197606680343177dd145605160517838d81cde0ebf03cc03ce80f400f4a02bb0276cbc860f4e4bd54e608297228680f348aea2e6f974101e6ebb670d7503b991e2685119ceb0ffe074581db01e8c0f9f0593903f2b41c3ff81eec8aea7c4f052e47ff03ffcbc300728074581db01e8c0f6303e303e69bc3c854010772286a1bec14b9bb708a7e21bea28682fcb0fce080088e347ff97831080c0478047901c911c960e53032e0276eea5c18b11ffe5e054319031981f2e865cbbef0fff2eff03e6c0e82076803cf03d6dc5bc1970bbed77ee0ebd77de11c6ddf84477ddf790500276eedc4238d0c58859c059d02cf81c8c073e073f83b2c1d9c0f3b07ab01eb01f140f8f03e4023a811dc0c5e06310276c97140b272ede815d81ede8aea0ab982369bb72966e42d923ff80cd08cd24669a32ec197c0660065d034ac1a9e0d2a06a501aa871180ad7456b221cc10ec05ec45c98401916ce0b8e0627222f830c415d8bb728b1a25788f7ba73007ca8297216c90c588ffe2ec1a16e016e405e405e581798179c0e4b072703a180e880ed603d081ec01f160f9f47d1018c0bb0c892e2ecf175503e9414b914345d9a45750f73aec49762c1efc85910962a32ec0d000d2b034e03ffc0aec5bf407b9a3c29bb08eeea111ccb5b19a7085202bb02c9edfdc3aa9257574ce28f414ba0b648ffe2eba22dcc0b740e53072b03a380e900fa76ebb974d075742c9cad068aea1eef04004297216c91ffc5d4b42a202a2c0a8c0b76038e038ec1ce4073a03b103cc81eae0f5f07b1a3d9c16dc5d532eaaa24b8bab68aea0f5105762813226d80f50c68144295cdfa5f95d4f82bb4fd5858b1754089ce3daeba9c5b600ea10b1a07a9a15da578c10010b648ffe2e6da24d80938093a049d812780e240e27072f01cc01d7c076103b301da80ed8876e040382dac16de0576ba65049a05951fbe8297374b4ba4cdd25450d5d1f858b1749d9cc00770458d12bc43b2537a074b5748c1d2c8b2a9bd1052e449702abcba3c4fd50ee10ec6457517378b9c0075a6e81210e810ec0eb26e8201d91ba1e4e7544290eee5de1414b90a220a1e075ba3ae9182408a30293027b9137491b60d0d0b2e2e144a0f8471a14b90c588ffe02232ebdc75fa066846692334d0cd4958a065d832f80cc00662067101a0019d40d1e06950351c1a3609ba42f1029780a500a520314211e918ce97560acd01900a62531ec164f6fde10b61341042d935082002238d1ffc5c414405810d010d40436070f038980e340e3a039101c980e50872a04030101011ce08eb02bb171c4b9868aea1c7d052e42d922c9c1c7cdc98103c219a119a48cd3465d832f80cc00d2b069d834a819ec15370388224b8971c5c9b03963194577861a201cd1a38a98f648510051317040152422b90719238bd0ac08b775caa22a88174c15cab90c8b1a25788720829722148b8ea071044970111919a4dc28065f034a88f648a920563b24241b9e8b6345b1235ba954c81e10cd08cd3465d819800cd80d1f0356033782b145c77428312e389a70849a0e215c74038821268fda414b9125c4d1c11b50aeb2e3201cb1b8d28b16059b17161085c1c421c7cdc440388212681454e68eb8be8b16058d81c410934e4be164e5c5b103c270d471f410b80e20849a723f052e503c2ef0c8ca2866846692334d19760cbe0330034ec0cf00cf60349058481574855c6e1a21528142659a20a5c892e021724d387ff1709108900e1f072f839b81ce60e7e074383a2d1d1e0b2702bb5c2f82d9215711574acd3115c8b77ae1693980749d315db8528b1a25788e7aae12dbfb853f859ad3003669a10a53256b7d8dc1f459395a0d15d41ef21ffc0b272b41a15d015d44c552e0483dd91c7e0ec707a901cf01ef48f3603dc4e6083732373d0d680d6e037a0383c0e005fd61ffc0f764763838fc1ea4073c03dc03cd895e20f6e458d16ff110a56fee9a485bf72cd3366cd14fe75768f1698010edc5b718c00876e258f42ccc3db50e211dde8a7f23d71f2191ba99ce87ff16d7cb78607d4072901d181db40f4703d903e380fa0075643c3212681654052e47ff1403d1eec8574051382abc7f0c3fbd21bea1de914d608760b37219a119a4866a5d7b832ec197c06620671019f019d40cff068dc193859396f0176536d92b6d05bbc4575038fedc64100508e4852e6db196e25102e081a0241024180810047c0388a38b9724a049a24eba15d810ce08762dcf8ed9d14ce179c46712339919760662067f019fa99cc18b10cd08cd2465d832f80cf806ac067f8266c3ef40c67464996ad8202089964250825d8134c9317264d162425fe137a0751c1005b6ee849a051387ef9081c0e675afca219c1b0e8d8a46c5a1ad01adc06b8037a01c000dd082660e5c0ea2075383a7c1d348576a577166b05b134aa51adc0dcf06f5882651bfc86b487750e57074903abd0aed37a20e296d7a1c9e0e8a0755a1268fdf426dadae439889bd03a5e1ffc097e2d9901f501ca40746076d03d1c0f640f8e03e801d59144e049a07bb214b91ffc0aea059502abc10ce10575fc3035b886fabbb9100981b2014be43f3450903ca9776085b245b322578097809be45f302ddd0b8c1fa517170401423936729102e040c040d021b80904090607278395c0810047c0388ae49409340b2a05b336c6c8ce88e5a4429015d9a3842abc0aec08672d8b22ba871fc38fd0a5cdab604cb22578b5ca8873021d021d81c56cc236607a15e0142c59d8020025628b5fa8d3e5009a198008844c4d441d819cad3256be97772da87b53f0fff2d75a338919c68ce6465d832f80cc40d3306af819f8163c5acc6ce8b6a1dde0c238d0a5c979c023d214a0b4b0a5360a5cbaf7101085628b588179c0223219a119a4866a465d832f80cc4067c0340033a80cf00cff068f034a80d600d1b2d662297c7812ed820a5c862c44df226e9b5588be704cd228f8633c14b919c48ce34673232ec197c066203340357c0d02067e02232298814cf6ab21b448da34369235b80d700d7303790362c1ba43aeb16c505b24316226f913748be205f382f981334900b4633a2ddd17ac05a1515d0400429723ffc10e6043a043b01108989a8e2b6611a107810764c0f42bc16760142c158a2d322338919c68cbb065f034cc163d67460800852e6d1421008083c083b2d27a10e810ec04422cec038ad9846958a2607a15e0142c5a6446712338d0ce48ce6465d832f80cc00662066b01a041a14067e04550567514bc052604ef3bb58471a14b90c58847a4294169610d008d06465d819880d180cee7bf7052e431636781137c867c45f3832ec18ce868c7599052e5d7b85628b46c179c0223219a119a4866a465d832f80cc4067c0340033a80cf00cff068f034a80d600d1b26cf2297c0a644e237e9b052e46712338d19cc8cbb065f019880cd00681033f011192b7c0a621dd2918a8200214b90b64cc4d44398104408203af7269f05628b40a8ce24671a339919760cbe0331019a00d0c0681069d019f8088c95be05310299c14d63ba50715a2668981e89ba6afd027bd171e2dde0a5c85b2431625e70088c86684669219a919760cbe0331033c80cf80680068f833a80cf00cff068f034a80d600d1b2cf2130119b3c899a5873a137017543ba5451f015503ef6319e0a5c8a5f02990ef59fa6c100111c6852e4439810e8989a847a420f51fd8471a14b91abcbcbb4663814a019ce11ea0b64862c43408354c0c50860806074c53ace323a5d16543b29724f59c425fbd9c0874903abd09340b2a3f6959820593966280e5c0ea20753815d8b34c8a7f0eae235b80d6c13960200a2d990d6c0d9e06d10373c1bd60ac6455502aac1716881e44ad937085b3366612cd68d8e43642d3a10d680d6e06cf837f80d6c0bfb49cb02ed84cb4100515944d081d6d235b80d6c0da206e58373c272c0ac64563a265d273e5b2e08028472424d07ef9112c08970433815da81dc1ce01e660e9f45138126820de86e246b702ca882bc3ff81ffe0f9703e603e691f3607ce0392039280e82074203b403b480f3c0f3e07ad81eb81f0c0f872c40226d8b2b832be4bce233891976066807ff88052b61c14b91ffe08522ca281d51125c08532926a216c1974865e465fa32ec197c06600334033cc0d020cfb0ab2a2ba8ab401f08ad070fff0467825f8144e0f72429723ffc15d4592b4495024ac08843b351010960590b2c10574fd9835b80da80dae037101bf00dfc07000709580782002238d0a5c8aaf26ed8238d0a5c862c47ff963a10b2c58f203bc221d876cebaf7269f019a119a4866a4ac5032ec197c06620671033ac0d000d1f06b1033a80cf00cff068f034a80d600d1b2c820f024af5229ca080088e34297216c914be05321deb13135107c041e041d8c760137c8b7758d88d77809a8bf0f08f554152614235b80d9006d406d701bf00dfc07001553d7cd87ff83e790800852e42d9218b11ffe15312c5f221d876ced8b85d7b934f80cd08cd2429b0297c0a640cbb065f033880d000cea067f81ac077ac4c4d420f0c760137c8b7745f38c6c4692c0c67426a21e313ccc04a11928887043df43ffc0ef0cc2846b701b20554e83d2080088e34297216c90c5888761db3a80e875ee4d3e03342334919a6866a465d832f80cc006620671033ac0cf80680068f834bc1ac40cd70675019e019fe0d1e0695034c81a6e06b0034d0346c1acc3c091e08029c977ac30b42626a26f96060083b18ec02f9c6362047a45bba319d09a8891e42e6015c0f3243ffc0f088f72457503ffcb0c2887603bc2b8a108844bf007ff81d51a6c008532926b45651974865e450f014440a280506065d832f81e4e878c47cf21a300cec158a7c01052e47ff96165144e07544497112a9407549361ffe4652429723ffcb080892a04970299c2f38875446712339919760662067f019f8133604d242508833510ce101046b701b200b2c817e1ffe44aa5010960dc0ea8d24d465d232ec0cd1456a119e20cd6c19235b80d90aa9e12fc062c47ff8818475ee4d3e101d011190cd08cd24335232ec197c06620671033ac19e4067c068381a201ac40cff068d8266c3ef40c676c08960501f3c953141e9052e47ff8562abf0410010a5c862c452f0327c193c04d24573a1044107d31361ffe570c225535f340f08a4f11039a1de110ec052e4316231691ffe3b675d7b934f8407406684669219a92b140cbb065f0198819c40ceb0679019f01a0e068806b1033fc1a36099b0fbd0319d19260c7a6bea95f690a640a12050b03c9d64b81e320a5c8a7260a78147009dcbe0608e4852e47ff8292c149e0a874793a2929cd7414b91ffe09b604cf15e980ef088761db3aebdc9a7c203a0334233490cd4958a065d832f80cc40ce2067581a001a3e0d620675019e019fe0d1e069501ac01a3657ad452fbc098471a14b90c58d6a4428f028f8785211ea133e579a46ad21ab975ee8cbe0331021cc0d02067e2626a266abbcc5628aeb2099a2b9e95dd0088ca03a0334233490cd48cbb065f0198819c40680067f81a840d600d1b2bbd0a2f512bc099646cfa368d0d6806b806b38362c3e78d7221e4856b9a602852e8200220e8083c39776b9109ba8200214b90c588fff0439021cc77784c4d43c6220e8083c0a161cbbb5c88137486804340a1a0919760cbe03300232c0d180d5203420344c72983c9e080088e34297218b11ffe067c467d219f919760cbe0331019a00d18067606730111910e40873021d0eef0989a847a43c6220ec0a50091e450b02d4d6a4c10010a5c862c47ff95c6910e408731dde131350f18883a020f020ec142c39776b91026e90d008682465d819801196068c068983c9d14e4bbc50a010472429723ffc149605260543a3c9d148ee6ba0a5c84464334233490cd48cbb065f0198819c40cf20340034a80d600d1b980d04004297216c90c588fff0495814e014c40a67053585e7119c48ce343392339919ce8cbb065f019800cc40cc70334033f80d0c06a006af81a04197e067e06af15b0d088456c26b64a26d8773e56a444cd026e909bc895e020f02ea817ce09965d952203916ee8c6746cfa1b411b46889b020882e3c171c06b406b581ae013de1e6606b3836cc1b6e0d8b03c6278603df43ffc0f08899b127881de1ad74800a735eb8a21ffe04422b5c81e11133624f103bc213490942818e080085b24316226d8ad48899f04cd026e909bc841e05f102f9817ce080e42fe22ddd18ce8411020902f4c18162e6a080085b2431623ffc0ef0d693040721044636604d445bba2f4c17ae05d202fe2319d19262fce080085b2431622b28083c31d804df22ddd17c40be702e3017f118ce8c7b0be10a860acdb2528200a11c90a5c8ffe07ff824b8a3308a1a2ae4210301034086e0437810e00904090607252393c1ca48e56072b81970aa4c057603ee225f813b60e3f429734d80a6c4158a2af8838b90fb0d64b44290214ca49a865e465fa80e9197c0660043b05ef519e60681067d826681c5685281db134928981e85110e3104005009859b977723b501daf0e4e80cd08cd24669a19a919760cbe03300198819d60cf2033e0341c1a3e0d2f034e0353c1ac40cd70675019e019fe0d17068f01ac019bc0d4703550346c83360aee04cd01f69517aa89304ef1078c83de0fbb47d7a1ff81f7c8ffb03f123fe80fc887fc03f323fdc0fd08ff303f523fbc1fb68feb07efa3f980fe48fe203fa23fa80fdc0fee47eb83fc91fa40ff607e703ee9abf404b8441f810841f648b0b1f6f052e42d923ffc17cc05d8026f22b9d0a500a520b55062c44db11b6d10ec55cb2926859b976bc06684669219a919760cbe0331033c80cf80d0703440358819fe0d1b04cd9053c3ef40c676965838cd12e6052a0272250f51b5e86d8435a035ac1bfc0dea038417f7865d232ec0cd0ed9e1ffc0fff2ac681f301f348f9b03e701d081da40f3e03d703e1c89548852042d8214ca49a8cba432f232fd13b60cbb065f019800cd0068c033b033cc0d020cfb06ad85628ab2215656ad034569143c05110793b4b543c6414b91ffe0784501d2ed9c10e417bd44cd01de10a503b62692501e310a224c0a98510fff17130a86c76ce1de21ffc557f42a0019701f4e07d403a303b681e8e07b207c701f4086fad526a2f10b66462d23ff8aa9e8b8702e202ff80c040c060302031c818e6063a074902dfc18dc07d442bb01ef1a6c0158a04ed955449f2acafc44290214ca49a8cba432f232ec197c06680346019d8aab20796450f55559db383bdd917652d51e3d097302950265937a0141216344af10f850ffe2aa62d7e83e8411c918b48ffe2a9722cfc0b400740076783d681f1c8c6f02bb02d791bc486f246f321ad01adc06b806b381bd01bf40dcf038082d9913b6486149cb08264a0542fee1ffc550107d381d181db40f4703d9154951637406a11c6852e47ff03dd97f0c536029b1059b9976c432a43342334919a6866a450f0144419760cbe0330019881e548f1b4344033a819bc0d1b2a82011e908bc0a4e046b2cb3513c6ef220a5c862c421d3e05823923169a81e8a32051981468146c073803b003ccc1e9608fa023f018e013b6548b44db015d80fb887fa03fc03cd90fec536007f385628a6c4097e031622b280882549b43342334919a6866a465d832f80cc00662065d033c80cf80d070344034ac1ac40cea067f833781a36524d04cd92bcc0fb4879c64fe152a44bb40ee7443b1053c3ef40c67696581e4513bc097307db23ecd1fc607ee07eb01fa00fcc07e407e3152b01f5ca06943ef235b80fc00d7e043d8faf89cb22188997635aa11c6852e453f828780a220b6245b1a1e450f148b5202d09136408f48a4e8bf3166e4429949351974865e465d832f80d1806762a46a28780a2207915f03078a92ed0ed9c773c14b91dfcd37004bf151b0111c88532926a1979197e8576065f0198019e60681067d83cd976ce04464773a266810e417bd42940ed8909bcd24a05f101e2917f692947779044103342334919a6866a465d832f80cc00662065d033ac19e4067c03400341c1a3e0d2b069d81ab01ac40cd70675019e019fe0d0e068f034a80d600cde03490351c1a36524d0ac512bbca150c19b02bb03b9d133407dc545eaa24c0fb4895e03c8a2778143c0fb660f183eed0ffc0ffb07fd01ff01fee0ff307f783fac1fcc07f007ed81fa80fd007e603f215080272c0fae661421f791adc0fbf436081f8808801f6216cc8d6746b521ad01ad60dfe06dd037ec17f6850445d98bf3837021b890d680d6e06b384e5a6144100508e4d305440d81038112c08970226022680e9008f7047d84e200800844104bf14da41cced37029cb219a119a48cd34335232ec197c06600331032e819d60cf2033e01a001a0e0d1f0695834bc1a7606ac06b10335c19d40678067f834381a3c0d2a0358033780d240d47068d9493415dc158a257783ee9a150857620cd81f7113340732545eaa24c12bc09de0735a3ed983c60a1e07dda1ff81ff60ffa03fe03fd81fe40fee03fa01fc81fbc0fda03f501fa0a74253a8025c220fc1f648fca47e583f3d1f8e0fd343f081fb00fb087da4220226790d808d6b1b4f05d205f3051e509bc86b4052581b70503c29dc14f60a0746dda1b791adc0d731dac2376c16ac061e1627052e44472214ca49a8cba432f232fd198c8576039e232ec197c0660066394d800d180d5f067981a0419f60d3f0ac50ed9c088c899a039925ef5517a852804af0ed8909bcd24a05f1039a917f685110931a51b8671219c9197606600334032fca49a223a136c0576039e276e0a67e536029aca3389a6bc19ca0d588d5b465d819800cd00cbf2926966e831625628a6648a7f21c127cf810ec0e6b5db3a19a119a4866a465d832f80cc40cf2033e0341c0d100d2b06b1033fc1a36099b20a794b2d80841b711b7486b406b5837f81bd49676133604d24f0f2128417a63def496b05fe85b122d8da656166e698b3493524b21a3216cc8c5a4565019a119a68cbb0330032e819bc524d2579839ed16ac0b4a063d2383d0d680dd606fb037f84eeb32662cdc88520429949350cbc8cbe033b14c201cd6bb6721c1214444074be001cd5052a050f025cc930c276ca55089b6296922148a49a8cba465d819a00d30040145b334bcd151e05480b191206476ce3baaa5e28576292752ed453f859ad221681a60aec18010edc1276116c48b636954a14440b420d6e06e7837ac158ea0994549037f90d680e0f22b38ed9c937e077643b922c6a96a4f80101d4228c182415faa150c7140b372334d0cc00cde2579d2c682972bb41149e04ee428e32cd8200a2d990aec52bb4547815200f54d19e42b0229fca49e373e16cc98010edc131ec8f16966b05b134aa51adc0da206e7837ac8fb28ac64563a12e80aac34eb1327070075a304004297216c90c58d25f5cbc810b81636394b2806a25f817fe06000300816d00b6c062e0787222390cd08cd24669a32ec197c0660065d0338819e4067c0344019e019fe0cde035512bcc11b688da43132298c0a680f776934221d8a4e6840202a9022ec48e0a04f455b222780acc095209a904004471a2039152c044e233aa6ff508f48adf022f012e09a2c100111c6899a14a6a77f4101c84b842271462423d4100516ccd20428ffa29fc12fc520a42bb148c9151e054828382158116340dcf43d5235b80de476da080088570429880e8471a14b90c588cba432f232fd19760cbe033001a300cec06810339033ec1ab632cd451d028ec0a38047a4633a266808bc159f09bd040042bb0524c9a105070458d03db9a44288570429820390cbca03a465f021d80d2c4b480eed20130b372ed78976c393a0334233490cd48cbb065f0198819c40d1f03560358819d40678067f834780d600d1b25a41066c3bb43ad80f000576268401e09163541c21dbc07b402bb141c116353e5aa3460576a3f905282b3b5070458d0524c0800d1d644290215c10a6080e465d21979197e8cc6465d832f80cc00cc7033401a301abe06810339033ec1ab60d3f0ac51475da3be4af11edd3b6704cd0a2f512bc099668d9036891adceb6a9dbc1e0a402650a844bf059b977723b5e25db019a119a4866a465d832f80cc40ce2033e0347c0d580d620675019e019fe0d1e069501ac01a3651bb25788782a0cd82668517a895e28d90eb691adc06b606d12c1085b3259ad1b1c86c846c9a1ad01adc0d7306ff037ac0e14140942ff22fed173ce6ae08028b664547815202c64056043732373d0d680d6e06c74d1787ff03ffc41dc518645ff039580e900ede07a581ed01f240fa307d3a3e6d89d03eae0a5c8a4e022f09ff87ff03ffca2ee07d4072901d181db40f4703d903e380fa00f9a61f9a10b87f0c3dda1ffe514303e601f381c940742076903cf80f5c0f8707cf312a910a4085704298406513b60514065d21979197e8cbb065f019800cd00681067d945580f08bb6707ff81de14cd8937a0a5c8fff101d2ed9c2f7a877844cd014a0985089ba46b7025781c24099646cfa368d0d6806b8037a510f85b323169a2668b8702e201808180c0c72072b83a4816fe0c6e03eb2276c95d6d7de0a292ad60800d0a6285c2216c10ae08530407232e90cbc8cbf4330a331919760cbe033001988198e0668034601a501a660cf30340834480d2006960354033ec1ab60d0b069f9430913b64bf7238a015da88741c18facc100516ccd0f0287994409151e0548073b03ccc1eb407b65b111a5c9db3942aca1f2d0fb477f23b9d0a289ab29cc0851487050f4f03c421d280ef898010b35c9298200a206876cf275e080284724297216c90c588fff04db080e976ce08720bdea26680a503b6244dd213790a10045e025a1227517ce057005bba155016a40c674617817a813fe84ee5d5fa31fc15ac8a9702c7141c1103404380241024181cb48e2b428a0731c33448a7b16c5162407638276c97ee0f52039e01ee01e6c0e3f27300f7a9de1942bda16450b325fbd0a884ed0eeb84ed92fdc8e294162250e4bf7238a025fa328c3bbd1e0ec7ae2c171624079b4ba59cbc810b872963bc3284984a1ca12e509b076391945971ce50a2cdccaae2328b2e39b8d414b90f74966e6838cab0829722239727406684669219a919760cbe0331032e819e4067c03400341c0d580d0e068d835981334507b43dd341d08a38850a8891504743b003b3c1dc48eb344ed01450f43414b9142e161224470a176e350401423923ff8a04c881b020702258112e089a0240012040e740e8a03a321d201d240812047b8399da082074a459984e200a2913120a5ca01304472e4e88ce8bbc31ddc819a10cd48a17065d8198819c4067c03560346c13352d420a5cb979021704d048ce88a17727f0b27281481cb913b6049a043382d9918b488de46c3a36291b1686b406b701ae01bf406f2038001ba016c48bfb4563232980bb42fce0a5c892e278a073c87ff1402c1f4e07d4076d03d1c1ec607b207c701f400f0c8b27a031052e4497501082973403d125c501121f9a10b87f0c54d69e2854d672f340361ffc4de80ead052e42174d5a8297339c5125c4eb227f381ef01d8e0f5203dc03ddc1e6c078143dd02c9c9fd28a1a04ed810010a5c85b2431623ff897588852042d8215c10a6080e676f032e90cbc8cbf4663335607b743de913b739820b64862c67caa2ff817fe0600076f03d2c0f680f9207d1816d00b6c0f0e44bf0276c9fa80fab4599ce60829722868164e052e67d2210b87772166e505a819a119a48cd36579832ec197c066003e0a19f019fe06aa03132298c0a684fa9443b13ed9143c05110795b28ac3c753ec12cd68d8e435a0367c1bfccc8a3b6cb4ea46f3235b80d700da20380b32284cd03bd909bccd0645f111b4820023ff89f32885704298203919748cbb06a3035480bc4313a2cdca0b5257992bc43e0d3dcc670e0f0f03c003ad81dfc0f0704ed82c9c0a5cce6003c4228689f02166e66920334d9dbc066025ad078282002214810ae0853276f020391974865e465d832f80cd0069627700ed9c771c10010a5c8b664316231699e284f2f44290216c10ae08530407232e90cbc8cbf4330a80e919760cbe03300198810ec17bd466d81a3019e60681068901aa019f60d5b06858276c0918052804cd08f8009bcbb6245f102f9817ce0508244ea117818ce8b52023622c9c185e089b04ffa13b911460a3b238a13ce1170e0c738f9d4f302347a3ccc1e9e8ee7428a02fed25ad30a21eb4ccc20a5ca0131ddc859b972743bc30334219a9197606620671019f00d580d1b04cd13c79142f2d4213b64f194bf20d64098ab18ce963a4c552319a1d801d9ed51a0800852e42d9228689dba201309a08eee47296166e5da80ed78854a393a270392ed80cd08cd24669a19a919760cbe03300198819c40ceb0679019f01a0e0d1f03560358819ae0cea033c033fc1a3c06b0066f0351c0d540d1b046d3066c133428bd5449820fc13bc04b860f182ebc627d39d514ff2d229c742d9a0800852e42d9218b110b608570429820391974865e465fa331940748cbb065f01980198e08760bdea1a300d280d52067981a0419f60d5b069f814a0659a899a0ac50137976c48be605f39227572aa8b774633a15c00b900b8e03220ad68200214b90b648b6642a202a2815160546054701d881e640f5707af83d981ece0b6a05b703bfd0f508b27273b22148085c085b04ed939801ed68a1a271d03d4d9d0804465db3810e80ee8ce75450f014440f24c7c1478b21178182408a3057d24da4236418b11ffc06684669a32ec0cc00d2b03560351c0d5405724ac50178817cee54213b71b5698508d6e0364059ae620c276c9ab8ce6c43a832fca6f442c9c9bd00eaf075583a5c1d440ea7074f83a691d5c4e5f03ac2145225742abc16ccce02100984d0477723b5e1c9d12ed89c0e4e110447334c00cd08cd24669a19a919760cbe03300198819c40ceb033e0347c1a5e06ac06b1033a80cf00cff068f034c80d6006aa068d938b59a108a7f0b35a36390d90b4e8648b21ad01adc05bc054f0367c543e265a0a5c87524577138890a0c0a5f02991389110ecd3e613352fbe10ecdd2611c685b2431632ef19b3c8baa05bba172088ee0c0f057ba18990b440b460633a11e90c98f09e0a5c892a04958299c14d64d0803a932f9997ba8876773f052e4aa0814302446bad865ed052e4429137b575a015410a4b210a80a183981065d21979197ea03a4bdea32ec197c0660021d021d808840528775f4d7d26f3b342114fe179a2cd7049a764d04004471a14b91d5e0eab075103a9c1d3e0e9a43a9337309b84869e469f28085197c06600439810e810ec06810339033ec989a847a44cd01078a4c414b90a0c0a160bcd03a6d2cd634ea46b7036886492f7be080085b266cca19a119a48cd34335232ec197c06600331032e819c4067c0340034bc0d580cea033c033fc1a3c0d2a069901ac00d540d1b0577056282b24cd9e420f02ea8207c8b774f6201041bd9ca2f513348876110b0f0244df410010a5c85b243162111976ce087325fc33135987e841e050f014440e9c8e9b4293030489890bcbb0617018582b140b774633a17a814761e665c8f0a728297216c90c58892a0495814e014c40a67053585e7108843b2606712338d19cca0211d7b83abc1d560ea2075383a7c1d348cbb065f019881abe0681033f134200ea4cbe65dcfcc51876392ec65acce52c1435032619760cbe03300331c0cd00d52033b033cc0d0206a6067d8356c1a7e158a0ac9280e976ce17bd44cd014a009bccbe445d3017d10c9c16ef09710d2b434b232ec197c06680671a01b87ff838780e340e3a039221c980e20b91b75ab139646b3a1ad90d680d6e06ff01b201c240bfb4b35cd0b824d01669d90c14b9125c0a1a26689327013b64d16438d4d0082d921185409ec9b942ea05548b35b4ea89cb2359d0d6c86b406b7037f80d900e1205fda59ac164e0c5a4a3ca4e4a683c2cba507c2fac63d436381c1e166b0edb237990d712d060a5c8c5a431b018e01dfc84e8020022d991594097e09cb2359d1ad486b406b5837d81bfc0dfb02ff22fed17c40f3645750eee4976c166e45f9ae4e80cd08cd34335217480b780cbb0330019880be08cf2033e01ab019bc0d1b04cf8266811b489bb5449b1528239214b918b489d7264e131ed14640a33028d028d80e3408fa023f018d8997489d20773a2188272ca5da46b5226381ad651f616cc8aca043104e591ace8d6a46b921ad01ad60d7306db037d81bfc06f602ff299c01e6c947d42f8259b9098c097304c702e6c19a689f203c8a19800f148cde945725e946f121ad0c17417f90be0854e05cd8b0682002238d0a5c8fff04490224c08940e1f0737039cc1cfc0741474383a3c0cb84c6244eb9315d3002092e046ba59ac0cdc8cbe0699076e2638c4e591ace86b646b921ad01adc0d7306ff038480dec5fe208e48c5a459382d8916c69db605ab02d5c0b420e7a4483a15f10b4c0a9224ad8c7a82972399909d0052e662ba24b811ae8cde43300334c2cdc39de1cb6cbf196b10ffe25fa87d08633adc905bbc266809bc89ba42eb4bc782002203910bc8cba465d8cce9e5d856280c4c8d52465d819f00d00567618b48aca986b0c5a45650cb1c1d440ea7074f85e682cd64c2846b701b881bbe06f203800384817f685fe42f7031e9194c0ca702d8285b4543c36887bde899644ab8255950fc100508e489060204011f00e22b9250715a12680b344c0f44f11304d1adc07000df5cc1086c30362808b8238a1594e3f6870c871846d7212a81adcf7be1adc06d406d702679dde5301114befd360800852e42d9252b1517a8526020f02ea825c411c911fe072e424d4bf49963874c87ff922a43e641970bc2c16680e78ec8616541d420b34396e144e9ab20b64862c54a6a13790bac0be705bba319d0bd4799a0a5c85389787052e42d923ff8137689ba45d3029482fa414b90b64862c44958298814ce179c46712339919ce8cbb03310331c0cd00d5f033f0357840f0899a0bdea137963b00be705bba319d171c799a2f388ce24673a32ec198e0d5206af159283342334d19760660035601aa8ac9414b90a70158a4b37255d035642ca8751c16c90c4c850043043544829723ffc974a892e07b923b1c971f2e561ffe0f7707b921ee00802852e65c9a13a013a44b941c9392e5510340e2e4715ae49535641cf25acc233e56d4e52c40260f52071fcb8b89d00711829722868142f19460e792e1e0a5c8a1a050bc633876392d5c96b2897e2333b2bbc96ec966b46c726004922c86b403c0a2a481bfc088e49932b3a829732d8093a28781443b11e2d93b0888f42d0828780a220cd249a5a3c991e2e8cbe028e116e91a3c1ee302280228c54dc26d8111cca0f0669a3db90cc00cde95e70ea3424d3b21829721418895c0f7a450d03a8d0934e67e0b649223559825278174c14ac45bba172223bd266c967c8de246f321ad00d700e0f038082fed965417fa16cc8b6345b1276d816a40b5605ab840d12afab98546b7035ac0d680dcb06e7837fc28f28bfb42de02f8a587431690bdc0bdb063d22fac16cc8b8b486b037ad16c48d6e05ab90348b359db685b323169170e05c405ff01808180c06040639031cc0c740e9207d102dfc18dd2c2208028aca0573a2a880ac0927e158d052e657e214181434050a1de181f591e3c8ef74629a14840954603a95dc857603de259b919a68660066f12bc40f848b1a0ba29753a3df059ae52fc2c6e064cef0c0fac8ef7428a018a90e088e0a4705a1c190d680d6b06b701ae01ace0dfa036b01c001b464ab705f9c603829722d9918b484e804e90274c14de05300533029a895484aaa2558217100c040c06072b83a480fac8f0f477ba14500c54870447052382d0e0c86b406b5835b80d700d67036b01c001b46057602ff24e584340899644d7026accb2d22a48ce88760076783b890a287efe16cc8b8a038f03ccc1ec40f6a86fd040142d922d990c58c9cc42f312759904404014239231698e2849d7253d228c8146c073803d101e981dce8efe42bb12a0d0d680dab0373037f826f42670437b321fd1ae60aab3ee30d67037a04e584ce0870046b70373c8fb28aab158d040145b32316994848bfe03010181018e60e920787a3bdd0aec48bb078f3295c0f84ca5f453f859ad1b1c86c8648b21ad01adc0a9e06cf81ad8c365244108028de26484b21850d680a9e05559e9982d922c682f82157f44518304819b6866e4338232ec197c0cc7069d81ab00cf00d0e06ab85fa413de959245c904a8a454928c10e800f0742bb0582d1bc486f246f33242590c286b406b701ae00abc06f406e781c0504cc100508e4844124d1015da5124100111b488db445f0117808a01f31101d49eb0771b28552cd68d8e43642364d0d680d6e06b9837f81bd6070a02ff325b85fdd283c0f048b1a0be0927c9159c5f860802c9fc05b122d8d169411a122b3a383d1c24c95b435a035b8153c06e60a3ca1ad8103c939602ab0ac68200a37899212c861435a02a780a9c0d67040f2155886b521ad1bccc861435c02aa80e02160c21ad180123c5a59ac0b42492924ec214440ee4c9d9454902b389212495b05b13159c0eec8b1a0be097e1a426847297101ea9a40a04728bc3a349d19760668105647048a9303d480f028ec70c00c968a4df217901c9c0744076b01e840f600f8b07d103bc91e14a6ac453f815da494d2345152526ca1636482d237f855c83342334d19760660069d81ab00d54e55608028b6664108100508e4c9ab420648148200a11c908824993440d8120009020e8a074902048081408f7047d81cc91cce85768fdb478b53baa37f90e0286b4035c0379887742d8a155e057619c3926391dbe524e16cc8c5a64848582c922c495b24bda2ff80c040c060603818100c740f0f477ba1ef19176492164818f1ea4b43259115440560643f8373d1adc070002ff22fed92dc0ee3477397ee85b3231694ce005ee05ed83bf9cd6c1e051e6c0eeb4cea4929a4ac83b8d1dce166b23c5a2d8916a44567249707768707b2450709411c918b4c93e4519828d808fc0efe53563252910c40aab0563b21fc1b9e92d64ce1044123eca35b80d820db20380021f809c8a67044c701bd1270c2b1e16cc966b05b1a2d8916a44929249701e098ace8e0f435a01b981bfc147942b0217685fdc10011634054c239e91d00407410059084c73153562212c10c404ba029d279985b3231690c040604031d03bdd9176166b078f32440921c1f0a1b1c86c8435a035b80dcc06b62cdf0b63645c0b62820022c682afe854c239e9f0686f121bc90d680d6e06b38373cb37c2a8890c205604373237391b9e8dd2435a035ac1adc0d7306b3836380dd806c2036b0375c0e0006d209cb059ac0bfc8bfb45b1b23980f84c8d9453d026b84cbc10010b648b1a054b89bcd2afe8bae066da16293e728cbb045d01085255c1005160c8b4b045ba2558083009af4270899385b32316990508aa22418922ad0b8806020302031cc0c740e57074903bdd0aec4861245d83c7990e40b6345b12168645d4148645a455ec0f848b4b023922d5c8f7c241e0a2204aa04f9236d91b6e86b406b58359c0da06b12915248a8913f05762f0b0472462d22cfc0b400e4703a003b3c0aec486116bd0576912b0b528bf30400443985ef5101c845e048f21979197c19da08028b666444224f8127e04a0038a039880ec00ede040b016f80b80518a90f28e37039c03b9d1dfcc87f1338237f990be1c020de886f6435a035cc0dcc0d7226b546db242b8399c1dc6c85c6430921ad2cd68d8e436421ad01adc06e6035b135a85b1a2d890b420b570abd840d11df48d6e0288812a8d63437890de486b406b70359cf62c1e098f7c166b0eb32770cedb411c930024842039911e2d2cd605a10f64a14440ee4957b03bb22d2c120e9d664e3e212e810c4043e035a01af13e8411c9088227754f8ea37f91adc06b4035b0373c1afe0ac649cb2219810c408f7047d821fa3c2c100516cc8a8f9041163290330400458d892c5819e042011b5040145b331c118ed88b1a240ba2a3c0a900f3307ad03d881ed4163203c023ba90ac0934c3e3b0472638a120350904090607278395e36dc2d2c48bc11041afe99b60aec338723e0220e88e6c8cbb03340336c0d282078421d11f05091808bb046b2226c8fee874007c98582d0de48d6e8fb304014239211048fd2848007490204811ee07324733b1e154eea887e56228dfea3e711f651adc06f2038002fed0bfc8be205e9815c915ac8d2e42d08198816bc8cee4959040145b321ad81b9e0deb09cb02079158e8ac6454f82aa85c5c11c916cc8c5a43010301c0c7407c263df059ac120e8b4b05b1aeda02c148114471d1df88f525f8608028d8e436421ad01adc06e6035b04e58158e8ac6454f02aac40f42b5d0ad885a105e9919286f1237990d6806b8037a44cf8200216c90c588873021d05ef5101cc747065d21979197e8cbb065f0198019ac0cdb06a9019d80d2c06a606ad82359123c85726351a22b916a60ba602db02eaddb8460042cd6100b45b1a2fb80bec6f3a1594044103992399d4eeac68752d68dff8200216c91ffc06684669232ec197c0cba0665034a81a94080e4439815b13cc81bfd42f621138eb84100111c685b2639e91d2919760cba0671034ac1a9606ac0407221cc8eae047a4bf0b1a8d19a485b6065f034a881dc16c91ffc044e046da19b9197c0cca0675034a81a94082a566805f882b6419a019b608da42002238d40f088730bdea20391236065e4571a32f834b51cd919760668066d82369117620064155066606958352c409ea0438d470401535629dd53e3a853a053d037f91bfe870146b701ad01ad606b8035b0373c1c1e06d606ef03798272c081e45b1a2d89158e8ac6441982a7812ac12858b89040145b3224f8127e04a0038a039880ec00ecf076b83b781dbe081602df017000aec518a2a4c338707a903b1c0f791bce11c6869143492349941fe8cbb03300198819c40cd3066f882a446d454980f700f36236d81e0576d4873c0775a60044eea8a7f0288837f90e028f17435a01ae01c1e0de605b1a2d890b4245670abd8f6e8200a11c910dc086f071731a1c715c10010a5c85b242a202a2815160546071d81ce80ec40f3207ab83d781ebe0f6705b502db88d048a1a234ca13a013a409d3053783bfd0ee8c69e235ba32ec8d4a1ea21ffc0cdb034881a501a6c0d4603520354811b68ab602f1018a176de8511078b255fc113c0c0e8d010d2b06a5818b11ffc0ae342b9219385f542c681ea685760c00859ae26ac15d80f50bb5f444722d480cd08cbb0695815c917c40bfb46ff21c050d6806b806c7037982cd62d8a0aec27755356214e814f48b0212fd19d28cfa223a1ffc0fff02f61e878334232ec1a560d4b07ff0ed7d409ea0440ae51a6f156d05b247ff9199d0a880b76079903d5c1eb68f6b44ed8145076de059489f5052e47ff8276c8ca20f970392039280e82074203b401e781e7c07ae07c303e1c1f3c85142256a13a013a40784535607788200a11c98c80881a0241024181c4e0e4e072d214508c8a059489cb052e4274027481c5ca6ac1c574633470f01c681c7407220396214508c6e20f60e21052e44970688016671022164e459003a503d3c1f2c07b603b801f281f560e9303e903d3887c0459223002267c8c0426ac230f01d610935164616cc8c5a62f9a29ec1266166b46c721b211b248d93435a035b80d700d7306bd836ac1bfc0deb06d501c28133c19bf42f702f6c18f48b8b45f5815d85fdc29fc8bfb16460a5cb9b044e9077c84cf83de98be685768bc716f211c70b66462d2383c1c348dea0b4313660a5cc5e442740e4e8111cbbb90334219a919760662033e01ab01a360d6604cd45a1926f0788862d214180a740a7a050f03cb98b5e07884c0087c751adc06b606e7837ac4ce08dfe46ffa1c050d680d6b035c0383c1bbc0de605b1a2d898ace13960563317110c68eb8e08028472462d22b2818f485a842d609afd0914084b458108e343342334919a68cbb065f0198019c40cea066f11364d1d414b909d0393a04472eee40cd0866a465d819880cf806ac068d835981335117a0aec34ea46b701ad81b440dcf07bd311ec88bc0f2e49cb02659158c8ac749cfa93f85750f7a8fdf07588297315f88aee892a0497029b88b0a8e7303b081e600f590f828aa84580473f01d981e750f8289da87308a3b052e475f03ccc0a284516427402749d64c68808ae085740575069346886073c6bd1052e62af9156509d009d222b0a3bbd1e0e85144d410472462d22d2816960c7a42d60907828a10e0a2044100516cc8a8f02a4039d81eb469728aa845561a21c4fa872f01d7a2a9416701d9713ea080088e34297216c9688644fa424e024e812760730076983b6c0a280ec65ddc914758a520eb2443b0223d0cd08cd2465d832f819c40cff026927de8146e0a5e028f011e9768089ba045d011780eb48eba44b9814a80c384a620a5cc51e44dda26e917ce05261de0a3ae97694c454044f0eb79225875a8fdf0e9682d9311c416ee854a223b9130d4a6c11c918b48fff0515828c814660a36038d038dc1cdc0f32079d83cf90f420f4b047d10f8013b63bc3028a03b9d342a106f4370a1b891ad60d6e117519ce829723ffc89da8e3b039d03d6d13b605142277224a8125c1fbe0ea11a2088110fff2272a39380e880f9744ed814500aed12ba1ffe09db226d210d01c3e0e3607230392987c1136e1ad61b420aecd1da0a29133a0a5c843a044f028e848747c753b6c8d6e06f3237ac0d7007014ce10401423923ffc896e8896044b822680e848812047b815d8f5ac100188bc445904ef1105188de040202a9020fc156eb8eb421d14ac87ff912d188f81c92894c0f6f073b81e68895ac3e08957362273470fff07cdc47da25403ffc1f36cafa88f01526734704004471a14b91ffe0aea224122248112608ef03a0a3a3810143ac75de1911e041e80e5b4497112484d58399a0a5c85b24447219a119a68cbb0330033c80cf80680066f0266811ac8a5f02840e5344dd43ffc88f80f9b03cf03e187786b8a288f110220a5c850a0284444a849523128297218b177828a52021d07a74633cdc8417cc26ee0800852e42d9218b1529a84de620a2dc8417ce042105bba319d0c14054a051d827ad17242ade0a5c8526147daa53512ce92c20b180a930ce0a83411546829e2c5c8704470521c190d680d6b035c036980dac0da38873052e452fc43c85b323169179e0bd207d183c69778609db0779a7eb50954052132d1443347d5a276e204412a834dc052122092265d133c4dd60c588c5a5de18276c880e8aea1ddc859b90cd08cbb033e01ab0133444081cd823cb91e3ea4c603c42a53509bc895e05f385f7d18ce8a57063d831e91c1e86b406cfa51b94a6adc8425c410052c5c8704438321ad00d700d6706d18207912ee946e0aece68e18b48f17479323de91dd685210255069b82c7a962e452b81c111c1486b406b5836981c1e06d604cf045b863d43ff81f4e07d4072901d181db40f4703d903e381f3e07d007d53035582560756428a10df50a0c04ec7e01052e47ff024a8125c0a620535829b82f388ce34673232f80cc40681033f10f3886fa8faa45150756a1e5239380e881fbe1d5543b9075701d611d5e0e9f075583a880e220ea7074b81cb87786057603a6227680a28e68e16aceb8e144e1eb821d9a395c1d240576764343b104edc3aa82392120009020e8a03a52d7e50aecd60687508e4f3f7d0401423927ac43f7c881a0437021bc08700482072b0102008f80e5a5de1815d813340e2b4cd1229cc871a0e2e426f22f8810ce24fe05fda62b1a3648c712fec8d6e02fb0382cc7cc3c1d4d583bbe08028472421c0eef038c41005081c073253500e679ba107b687ff03ffc1f4e07d4072901d181db40f4607a383d8c0f6407c607c703e7c0fa00f9a4593814b91ffc41326195232ac0a78054205430f3c51c1e870847092384d0d680d6b06b701ae01b3e06d8035b037ac1b54435342740274a1a8c3ff8869e3dda0f0cbfbe0ef5052e45750eee476bc20131ca590cb1125c42a50b37219a119a4866a465d832f80cc40ce2033e0347c0d580d620675019e019fe0d1e069501ac01a360ffe215901de9133442b407ff0fef83c343ff820ae1d5a0a5c8ffe2182224a8125c0a62053705e710eac8ce246732ec991eec8cbb0331015d076a03bb90334019f8860e0ffe04338415d1adc06d406d70e6bc0ef4899a1fde81e19133c414c5dbe09ba87ff013b0735e1dea82c641c86173215048548153545750ed782cdca0130334233490cd48cbb065f0198819c40d1f03560358819d40678067f834781a5406b0068d856288346954175d50ffe2150a29dc2cd68d8e46c7a1b211b2486b406b5835b80d700d9f036c01ad81bd60daa207e03ff84026394b07bb23ff877723b5e0b37219a119a4866a465d832f80cc40ce2033e0347c0d580d620675019e019fe0d1e069501ac01a36158a215290ac80ef4899a20ae24e58776ca2f608028b6647ff0267c10ec424d026710568272c078644cb2265d339881922b6505ce15d639790ad94172831623ff8155e424c03bd221d81eec8aea1daf059b94026066846692334d0cd48cbb065f019800cc40ce20679019f01a0e0688068f81ab01ac40cea033c033fc1a3c0d2a035801aa81a36158a212690568829e078644cd87de818ce8c93212d0b9d01e54852a04b99099c132c899249cb212841ace84d2435a028ddcb8c11c918b48d9f46d121ad01adc0d8e070781b88766e8c7a4543a2d5d030414b90b64af3905bba1750174c1f7b0807a51b90a3c372d426921138d20c550503e43ff8133e40fc07ff0804c1eec93411ddc8ed782cdc866846692334d0cd48cbb065f019800cc40cba0671033c80cf8069c0356034a80d600cde068d826682b14422c597b41908297216c90c588ffe07ff90571136c28bd5449825781e54c219025c22f980bb00ae7426f2327c0a5016aa080085b245b323ff81074096a041f82ddd11b485c6058d01f01840e0b8b437b2a4c51ae60d72272d0c5a4555030f883ee8d6746b521ad90d680d6b06b701b801be60dfb208221771194e2fca08029396040f22659153c06d242b1235cc6e94100111c685b2421d04e2908f4bbc118ec020fc123c8b7745a9bb7182002238d0a5c85b2431623ff8175405e2425c22e3c172405c805c701008107e08da446b22c688396843a0457211e977823dfa13d714ac42b725669de0c3ff80eac849a1d9323dd90ae83bb91daf059b9155e20130334233490cd48cbb065f0198819c4067c068f81ab01ac40cea033c033fc1a3c0d2a03580346c2b1441a24aa09068c83240ffe03bd221da0cac3ffa0cfc3ff88334baea0276027580ef48786443b415a87ff106480ef48876103e105680f0c899b7f73099f04cd418f9ffd07868200a11c91ffc415c482ba219c517a8d6e0fd98a24c12bc0d9707952265976548d9f46d1a1ad00d700d6706c587cf12d3408c602320241d103c891276c90b1b41a1052e47ff105a5139e04e804e901e190ef4c0c81eed0ffe1cbc8e52c72b48b1b1ddb8f76829723ff8139e04e804e9029b80ef48ffe206d87868471a14b90c58b5df5e0481478147c047a4633aed0116a6d7820c58899b1723b010829723ff812560a620bce233890ce48ce64673a32ec0cc006620663819a01a14067e06af081e1133408720bdea26e977780967078da2779d6343ff841dc0faa606aa267c82520756424d013b1d5ac14b91ffc092e206e81e1909d004ec0316231691ffc40ef2080a35b80dc40e121d6d215d02a4ca20944472eee40cd0961e065d819f00d58099a20822292c137484de44b382f9c1e548c67452b831ec63d43ff8150ebfcf72b70ffe070583159185440fb45750f76829723ff84412888e4334232ec0d10061c07952259c0a4c08be0a010b66462d22b2814f609330b35a36391b2486b4035c035ec1b560df60382036a818ae899e206899bf84db013a83b908d6e0364059ac8190152675af052e47ff0e57913a41dea1736f00e187c2e2e19b68cdf465d819881a760d260ad9395a8575014b91ffc0aaf1ffd2274c14de05300533029a83b908d6e03640365c1b5c06e203790384879e23fbd03ab3029110ae0853082aa32e90cbc8cbf465d832f80cc00674033b019c81ab63fd97fd50400431623ff8803a8ce24671a19c919ce8cbb065f01980198e0cdb033a033bc0d0c0694069b035481abe0cf3068901a581a740d630685034f81abc401f203903c6d09dc05210543a814114b4052a109c031ec3f308f2a47d52319d16a42ed0430b0194113fe8be3041f896f8239216c90c588ffe07ff90144150ea0504296029680a540c7b0483a7e611e548c6742d302d4842700faa4abf818580b48065045f182ddd0c100c4b45c702e480b90056e5ffd89ef8239218b118b48ffe052381490120e8c7a42460324c0b580c6745afa1684806c09de201e23028181c0faa50960c5782002322913d684f642f502098254416c91ffe402c46070eb89191485aa02f502ddd174cbbfa0b648ffe07d5285d9117c212c062b2315d18540c0a1267a322912d6eb6e0908043a7bdd08e34239231691ffc400e4523814900a420907463d23c6d091805ac023d29124d20411c91ffc0a875028214b00a543fd94483a3ca919d6848402d3032ec201e8668066d8117840f088d64439317f87ff0fe182cdc86684669232ec197c0ce2067581ab019d43fbd03ab2fef87fca8a4b0239277211adc06c803713fdf8239277211adc06c803710ff64150ebd2205238f7b8120e848c201f047247ff014b014b4052a0483a7e611e54848405a921398471a11c918b486c8037103848150e8a371e910291c0a480907463d212301926047a5d991a409350bcf184338415d1adc06c879c7062c47ff0e5790ef4958a043b07de818ce8c9304338238d0a5c8ffe1fcda292c14bc0a53052787c5908f48f2a42e90fe0d12e60d6e036a036c80dfc04ce02fc09ca829723ff87f20851c078dafe151adc06c803710384879e2f3f20a5c8ffe053921349142404a10795225cc09909fb340bf08527eef10b3446539768200a3ff80d6c0d8a0859a238908c8089b040f2243911660b460f81052e47ff025f87db085060535814d814be05321f828fd8d13ac04ec03c321de910ec3f31501d0215c10a641560a5c8ffe1f8001d590934105746b701b200da80dae07090f3c47e18078644cf0fcc40ef4bf4d44390eef01e368a167805040042d9218b175ee04465010819a119a48cbb065f0338819d60cf2033e01a0019fe0d2a035082668137484de420f02f9c17cc1ec40633a2ddd0bd4b31e080085b2443b0ed9d75ee202103342334919a68cbb065f0198019c40ceb0340034ac19d40cff068f034a80d600ccf1deb02179107c041e041d8c760137c8b7745eb0d77809a8900f42e6024790ae040ee1ffc09b61e7181de910ec20211d7bbef4829723ff80b3417a5450d0756829723ff81434050a0284083b81f548f1b4795258b9433084ac4341040042d9218b1088ca03a03342334919760cbe0671019f01a560cea033c033fc13361f7a0f0f2134918ce8bd6020882ddd12a4905545f18279c107cc8560800852e42d9218b11ffc3e274495024b80a700a62053385e710884075646712338d0ce48ce65d7b880e840420a2702cd032ec197c06600331033f80d0c069406af833cc0d020d12034b034280cfc3e64082ba35b80d900dbf037101bc81c243cf11f4e226d813363ce303bd27de84004a00c4633a104417ac105545bba20f9029c10010b64862c47ff01e197d00077a44cd0137913748be705f30107818ce8b77425c241550bd409f60209010440820056e42d08190416be89ef1512395c8200216c916cc862c47ff0f90020aa883a020f020ec63b009be45bba2f9c0b8c0bd61a4b0319d3ccc0f1b427701f0109fc3966022d03ca9171684bc7655040042d922d990c588ffe04eb013b00f0c877a5f20041551074041e041d8c760137c8b7745f38171817ac34960633a799809a88f1b427701f01094204fe1cb3011681e548b8b4471212f07c52362e080085b245b323ff80822041018d982ddd0ba40be604df27e9412bc35d805c5a3ca913bc08cb04f5011c11e368d8b44ad01ae01b46132a1ffc3da803ab2215c10a61055465d21979197e8cc6465d832f80cc00cc7033401a300cec06810339033ec1ab60d3f1f070f7e109d8ef261ffc0514050f014441f548f2a478da56287c00111a1474089e1966ab340149e319e0a5c862c4bdea293808bc0a72448f228ec81acf7217be48d6e0364059ac164ef7c21ffc1dc877933ddc088d0da2132f04724316231691ffc1dc846b701b200dc40e120483af3c40a580a8742920148418f48f1b4649ad73862d23ff810ec17bd43bd212303b908d6e036401b881c243d221e7884181150e86340525814a83f30a4ca1e55052e42d9218b11ffc0786501d2ed9c10e417bd43bd226680a5004de44dd22f9c0bac095e0633a2ddd18f605c61ed8235b81b44265a159406c8036a036b80df83d2204cf02f7c4d9c11c90a5c8c5a47ff01104119e049a05138166878a2105746b701b040d900d9b03710377c0de40e121e788f47114960a5e0543af4a47af48873043b0f4890ef48ce24523814907a7a0cbb0483a31e90f0c8cce02d60149810bc8f2a441d0231810fe1252080088e34239214b90c588c5a47ff011047aae89b602940149814a4044647952319d0cd08cd24669a31ec19760cbe0330031e919c40cea0667811e909082cd04483a10400b5808c61dbd085e8200218b11ffc07865e9e81de9088c866846692334d19760cbe0330019f01a560cff06678266c3ef404d24633a1044193e0c9e042f220f8573c11c918b48aca052381490120e8c7a42d602d7d0b50bd30421f0118824a410054906b96f06cfa23890d6808b33d3306ac46af232ec198e066806738111908e48ffe021d021d8201e9e9b0ef50400423923ff879c407865e7e0f3f50d588d5a46af232ec197c0cc70667019a00cec0ce70223221cc08740876042f2403d0ef4883b024602479120e906045a9016985afcf359e77414b91ffc0a370543a14b014b4205f124181de96ebc051c1e370c5a46590196863d414b91ffc0a7243462346d197606620335080a510ec077a502fa483829723ff878dc077a5e640f354088cbaf70335219881a360a724655bcc98200214b910e63c96465d833380d18085e45392107819563cbb0ac53ab582002f24110e40873021d0f25919760cce042f220e8083c083b1e5aa35690d5c8cbe033101a040cfc56760a5c862c47ff0f2890d028d06465f0198819c60cee0807a247916a60c67451d87ecc1e36a05f025510108297218b11ffc09ba44df2133017ce0c67451d83c6d7778bbbd72ed0400465d019f00d001055420f159d8200216c90c58844650108ebdc0cd08cd24669a19a919760cbe0330019880cf80680069501a84199e0d1b04cd026e909bc94ac020f02f9c0bac085e4f620319d16ee841102f5019085cd414b90c5888761db3a808475ee066846692334d0cd48cbb065f019800cc40ce2067581a001a3e0d2b06b1033a80cf00cff068f034a80d600ccf068d83599e17414b90c588ffe04eb013b00f0c877a443b0ed9d40423af703342334919a6866a465d832f80cc006620671033ac0d000d1f06958358819d40678067f834781a5406b006678346c1acc3c091e12a14d00a3c0a3e0807a319d17ce0b5317b1091e8200214b90b64862c45392ef5810bc883e020f020ec63b02cd61818026f916ee8c674807a2f5818fe091e42b80ada8297218b10a68051e028e028f870d0319e11c6852e452f0298c0a50301e08f50c8b17bf052e45358297c0a643ab54200216c91ffc09d6027601e190ef488761db3a808475ee066846692334d19760cbe0330033880d000d070344034ac1a9e0cea067f8333c0d143bd6042f21078107631d804df22ddd17ce349602770286d185e1406080085b2431621044082031b3026a22ddd17ae0be60633a26f90bb0c85676ce1dea0a5c862c56a509ff830b12d586d909ca84cfb93084dd2238d0a5c8a620294244a86b70dae8255014844d7c16a857341a0176b81a0672f2ec9e12bc265a19de068604f5213d90c1012a240be265a1a2c068c06af81a040d500672067d8356c1334158a76f108e342972ee7d14ce051e096cbb678471a14b940423af70ac50ee1808f4979c1db3a19a119a4866a465d832f80cc406800675019e019fe0d1e069501ac01a363749452fb01e82972338919c68cbb065f019a019fc06811db3a2989ba4c226c12bcecaa0928883a10ff05b25a180a2f509bc8b7744af82f9c4096b75a26ce319e0a5c84e804e903bfd4d581dd20f02a6ac1dd7133b1baf052e44e9021d8223422bc10ee245e2b3ab71b09bd099a517b0ae34695a1a5919760cbe03340338dc9a431691afc06d406d703848133c0c7a42f719bf83432343919760cbe067103349d95c18b10874207843342334919760cbe0356033a96b942ea84b7c14b90c58892b0bf0aebdc0cd08c67465d82d4cbd341bc821b62d7e401e88560bdea03a8471a18b175ee20784633a19a1168e49b22f3859ba4050265a1ffc05761db515b275633b21476b83b7c1d8e8aea29270ffe1d8f242903ea43ff8763690a41e8f0ffe085201ec81f1c07d005138219c76243b0b16c704014379242c91adc0dcf0859a21385634316975e20b6246f121bc9216e06b406b704ce4730a8d8a06e7842cd0c68ebc21aa486aa465d8198019c40cd3403706ac46af232ec198e06680673a01b85ab3aef886408e29d71a1ad01b0e06e60885047087ff04d041314a07c026221de975ac8a2216aee6160a5c85b24607028ec18968c8a4617017a85bbc11c97354316a092c58a20d90e53e12c4e6ce25108d6e1a7522769ad8c3849d65c34fd40268cc706631496851d8a72862d2693c81a43bf94d583b9e7260398e0a5c862c44472299c726684f645f3a4d48297218b109d005260539280e9147617bd4633a2f9cfbdc3ff80f640faa4513a0f48200214b90b64862c5cbc8e52c41a0b9311cdf232ec1974066603360338819d60d07069581a701a9e06ac06b105e702b14166e46692334d0cd48cbe03300198819940cd70675034381a540d370350835380d6006aa068d8e94914be0532050b02848188c06241d37a10080aa40456055ba152816eeba745021ae73c1596056606450c678471a11e93ede843a0565890e82002238d0b64862c44072118010e60a96055ba2a8c3d1e0b77423d2e97010548b9a4485817a874aa2b5e080085b24316220980b942cd002b62319d15bc0adf0ca104004471a14b90b64862c47ff8e7d47440047a44558e8dc101ca476443982a5810548aa305bba1728172e056e4625a16910c880c5b05392293830c4238d0a5c85b2431621548156e854a05bbae73c18ceba250625a190814e48528048d01238392292ae11c685b245d582ebc6faa2b9e080085b24316210e87428080e422b07f0c59a00b77460d0ba1c633c238d0a5c85b2431622a58156e8aa305bbae80c1054890b0485015b914e485ea05c984374633c100111c6852e42d9218b1104c05ca05cb8b3400adc8c4b4633a1218193629ca080088e34297216c973b8047a421d028e873cc080e454b0114810548ab744a79aef82d9215483f861f6f455ba2ddd159605661b9ba3038645414b90b64862c5ce721548156e854a05bba810d159605661ce784b88633c2f8cfbdc10010a5c85b24407291d910e60a96055187f5816ee89de02300253c0c101e8f452f09eb8297219a0111c892b0bce2338d197c0696069d0826c2f7a222e727404b00948b93b9c98077c843b207884630907863d22fac5c5caa645c5c1b200de40e1205b122d8d3c2089273c3334ea46b7037ac1c16e67a13b6786a16cc8c57462b2e62873260b6245b1acbf91c1e86b406ff1812862d237891bcc86b4035c0383c0e020c7a464585fe862d2328c19440b6248040bfb8239231691b1c0e0f20370d5246ab232ec0cc40cba069d833dc292ccbda1a7ea0174027396f08e10401435b03628103c88b211c506e0150f04643e79040146c3a362d0d6806b806b38368c103c895620210401437a21bd90d680d7306c3835c84190e4aa1ffc39300ef50a8742908f1b82d921571418e8aba455311bf96d30c4f82d921311131484b2219d203e0c5106f2070920f0984904b8973a2d498471a1a450d248cbb03300338819a6179c0997926a8af6a21cc087458522c2404c450bd012c0451210020d288d2a465d832f819c40cd20bce088e82972298826f42c5caf7421d9c8d4289c13b639294837a7d7837144c8c47145e147248e47e2cd48a271d2f0a270e23160b4753a1bc913b6049a3ebd09db3c370d1a465f06b082cd0ea682cd07108471a14b90c58a0ee1ba5214580a640a67029a029780a3c051c051f0e2e971ca8574057502c9c1ffc38f31c8003b681e8e07b203e80e3c47d541ee8349a0f3671f70ddf0379133a9c7a21c501cc40ecf077121d71144cd50e71de3dea1ffc35410fa90ffe07bb21ee01c7e073c1b1135e886692334d197c0660066b833797fbc223d0cd08cd24669a19a919760cbe0330019881974066603360338819d6067c03400341c0d100d1f0693834ac1a5e0d3b03560358819940cd70675033fc1a3c0d2a0699034dc0d420d4e066f01a480d340d47068d8e058707a8b27716d0fff039201d041f0ccafa080088e342d9218b11ffc385002770e2190b380b3a059d82cf80e420e46073f83b381e7607ac07c501f190f9008ee03e52dced15ae857605eb0d88816eeb5b307532e231712408d642bd0209c54dc16c915c68aa702ec02eb813fc1186080088db446d2209c101c84206e6304004471a16c90c588ffe0633ae1a10868086b021b038781c4c071a071d01c880e4c0728439501cb11c5e857605130d88870d20b7745f1815c909bc0aa26c711f6a0b6504004471a16c91ffe047a45a9824795ec48be305f382ddd13360bd60fae82699101c8b9702e6022ec0adc845405770164015f41692080088e347ff0112011240893070f8397c1cdc0e73073f03a1c1d168e8f0749a23580aec0e5b5b1135b387b7839dc1ffe3837459381c9195f416c91c7c32be42b20e0b82a4c056c45eb0e0ac5bbccaf92a4c382a5c120f7a82d923ffc16ee8bd6054b816908e3c3ff80ba407ba03de03b1c1ea407b8039e038fc1e6c0f7644ed8d7a169d067526fa80f6f03162319d1cee04004471a16c96ff60e3e023d2159070008a9602a50203916ee8aa602ae22e9817540ba76fad05b242b622ad915748bd62f3b05b25bf5a2a580a94055a02ac02ddd1c7c04004471a11e9101cb7ed0aad966482d9217597db4100111c685b247ff838f808f4934b42b20169115e6056c45eb0268c16ee882a110602039154c0ab745d302ea80ca0891b084504004471a16c90c58b7ca1bd9210d811e40c675ba2244d82002238d1ffc0fff02240224811260e1f072f839b81ce60e7e03a0a3a1c1d168e8f0749a1cd111ac0a26072da2cd80934dc4e171e2bea11c685b2431623ff86e3437a1459d02cec167c373b5ba08de3917ac20d0455901785174c2b8a11c6862c47ff811e918ce8b53048f2ddfc41a0b7941bc7216913498de2a0b648ffe02a502ac80bc28ba63ef705b2455b215b9154652b608008a93055b21080101c8460501ea266d6118355844fd89be8200216c91ffe3768058fa2a4c6ede0ab7421002a8c101c8b7745eb025380adc8af2173505b2455987ded61180be304cd8bce45bbc10011ffe1a4c045d823480b48080e454b020a9134615ba08028472462d22b280882049a19288415d18f48d6e06bf01b201b2e090742d301160122e887a4419020ad031c2abdb89416c96486221605bba2ea84df42f8c154615ca344069b211c6862c459d02cf815ae85586e6308e3431622ce8167c2b6a0a5c862c45518dcc418ce8be3684b08e3431622cec167c2b8e11c6852e43162319d08f4890e456782b89192ed08e0a5c85f2052909be8200216c912d405d805d5078f840742f9825c419a119a68cbb0330034ec0d2416123c5309db41e9052e42d923ff81ffe367503ea01ca01ca40e8b03a303b681e8c0f4703d901f181f1c07d007cd23ea92f4a36b942ba05499402622b649a0880e840f086684669219a919760cbe0331033880cf80680068f834ac0d4406ac06b1033a819fe0d1e069501ac01a36179c1a2f014506d7eb684429b0297c63b00b7742e302f58692c04d4478da12840b98056c5b6583ca96bb009be5aef02b7cb2ac2d992c5c8704438321ad00d700d67037a0368c272c0b8b425e04ca87ff01e196cfc89d60b35a442d0b14dadd14fe87f60a5c85b247ff054d515d41341100988ad91074203a103c219a119a4866a465d832f80cc40ce2033e01a001a3e0d2b035101ab01ac40cff06950346c2f38345e028a0d9f96d088a5f18ec02ddd17ac3496026a23c6d0b98056e42d082d8d0de490b206b701d591c1605080b170f2a82d92c1556bbe896a1af30d0c45bbc18b11ffc07864f8b2266c13ac0aa70fbd0913d0b14100111c6852e42d9218b11ffe36361b06210d010d60436023c023c81c3c0e26038d038e80e440724439301ca80e58857605998d8886b6607104497011110cd08cd24335232ec197c06620340034ac1a7606ac067f8346c3ef409a74633a2f5816ee8e3e4297216c90c588aea05f182b990ae48c9f064b82a880bb00a7244df0141813b61ec90e2d04004471a3ffc0890089204498387c1cbe0e6e0739839f80e828e87074783a4d0aec0b331b08039dd6c428a7f6a8535b3072da2ba8111e866846692334d19760cbe0330034ec19fe0d2a066f023590a0c09db6927052e4495024b86b66396e1ffe360103cf03e18657c979c4671232ec0cd00fff1af68f729afb219e919ec8cbb03300338819a6d7be0aeccd4e0802b5ea08e505766a8335e7469da34f9197606600334019c80888b5ec4575088b87b781e68bce42258112e237e0a28d63e0aecd74a0b64862c45eb82f5818ceb0ab16ef0be75ec530e760ab05b2431622f9817ce0b7756400c678200216c912ce04b404072c6cc5bbc14b96b24892a0497054c46a8235c84771259a914543a5e66a635c303a503968658e1d626b788a2b071b039bc0f300f3a1ad9a0a09ad6a2ba86b6035ab1ad10808d1c8c0e7f0753228a83c1089d722cd071e073b0cb1c75143d486b468472462d218f01c8e0740047f03a9d145444fe6b3e8e37039c0cb1c74fc100508e4b597444b0225c0e5c8a2a1ac088df9acaa28a8751c276c1c7e1e081d4735501ab6844485998ee285b32276c69d48d6e035b036881b9e0deb070584e5818ac89974563a2e89abb4361d1b1486c6435a035b81ae60e0f03790383816c6b2fe16c5040145b322e2d17660bb705fda1581158c882f3159066846692334d0cd48cbb065f019800cc40cba0671019f00d000d1f0693834ac0d4406ac06b1033a80cf00cff6aab062c435603588f48c34781a5406b003550346daa74238d11e67986164e35411a9421c501cc40760076783b5c1dc485146a870baa16ef125842a0980c85b323169159406020603031c816f60b7f0635031b80fac8c524382238291c1686b406b5835b81bf40df70380017c00bfc8bf744eb8bf399a98100516ccb5174547815200e3c0e76079983d680f6c856046e7a14501adc09db0c0634ea9a86216701c8c0e7f079d81f290a2809db0c0603dbd15d4d24e688e8aea1a2f0d1140800852e42d9218b16980074a07a78396813b634f94283028780a220f2e5a518f1f85b32d36d0ba434e80b358d3a91adc06b606d10373c1bd6139604cba2b1d17442e2e08e486f23c090b6646c721b210d680d6e0373037f80d6c0deb02ff24e58171685ce158f052e42d922ddd3e2c85c605eb01351094205cc02b721684698c966b4a04a363912bc06b4182aa367c1bfc0a5f66450b6645b1a402d0de490d645db11d68239231690a2834ad4519028cc146c0e37039c023e80c6c063804ed861a54bb6106f4c42a3719231e622e68ec09db0200a11c969288896044b82268102408f73d6b349605bbad25c13361f7a02692319d12960a4f0407229c9154eb35a0968c15617ac04a609a9180c02d922d994896347f05bba174828f286b4037a0383c1716996f05b1a2d8965fc8e0b50d0235b8173c07000bfd05b242e302f5809a884a102e6086800adc85a1658b040142392102008f809db028a19589a36216f0309618ac17f70b664c7ca1c111c168706435a035b80d7006f403800368c171685fe45cf10108200214b90b64862c599b02ddd685e8536052f8d0c013361f7a02692319d094404c204bf82f8c101ca4ab45538bd8919342eca0ac8344247cb2276c0a287ac60e780f7a471f83cd813b60514196386030489607815a1a0cc3d0ba434226865052e4531b3ca984a05b2984f04d484b131d78297216c90c5893834a920b34c174c099b0fbd0319d15ceacd6064f8a7282002238d0a5c85b2431623ff867568a5f05318cf2813361f7a04d3a134918ce8bd305eb015a009420c9305298293c16ee847a42e90121062fc090e44072226c107407bc19ffa1f410cb8ce1e18b48ffe19f2215000a840a861077219700cb433bb4abb039480e8c0eda07a381ec81f1c0f2a463d22c5812a4b14d47092227810cc0d6e0836875687a903ff81eec873c0763838fc67b889d70f03040145b322b28088205fe46ff237fd0d680d6b06b381bd01aec06be040f22e2d10f60a9f09cb041c82002238d0a5c862c42940294808f48c6745a382f5c1914acd0426a22b6d104caf1211c6852e431627de8134e84d24633a2f580ad00a53064d855d808f4862644872c5f9808c3d480c588c5a47ff0cd6c13361f7a04d3a134918ce8bd302508324c6718854002a102a1841dc865c032d0cb340fa80e5203a303b681e8e0f8e03e80ce2818f4959b0ead0ffe19c48f7687ff333999c383b1d9c1c2d990b820f0b44eb978583de0cd7c1c7e052e59b7a5628659a0a7242830276c0bfc8dfe438021ad01adc0d6706d10265d272c88670e5d07b8039e03cd81ef4878144eb817f934400dff4380a35ac0d700de605b1a2d8916ae55f60b340b3307bd2cb34751c26d81c7e0b6647ff0cd490b8207d0432e0276cbc2ccd4113b654d60a5c8c5a47ff0cced195605401077219701964065a05392cb340fa80746076d03d1c1f1c0c7a450b01d5964a23c6e1ffc33341eed17a542cd0cb343ab42f58128c135266548740076783e4c658e0ea7596683e5916660514303f040042d92cbe8101cb1b305bba17481d8ecc6a0bfc8bfb45e982f8809a889be4250825788de41ef00a5cb31342830145014e4958a1ef50f36039e0cb1c164e0b664751acb341ef4980c0a3ca1ad00de80e0f05c5a65bc16c68b62597f2382d1adc0700263d0c5a462b2315d19467ba210740ec7039e01ef197a414b90a1877fa0c58b2e142e9025a8137c8be202f902fed18ce8dfe438022f5c0d680d6e026a2359c0d9c0da2025093a28297216c916ee85c605eb01351094205cc025302b6d0b4232d04283014440a280a724ac50f1f90d00cb1c1e6ccb32659014ba0a5cb2c50751a3de91434a5020934059a21490b6645998603018ac900b45b1a2ecc86b414b91ffc0fff03e603e690f9c0e4a03a103b481e7c07ae07c38c6310a0c0536052f814c86322887618d60276c648c8a12050d028581e4e875443c62c94464a4201510098223d0cd08cd2465d832f81974067c034001ab019fe325c4200a11c90b648fff043383dc964de1019441d0c76016ee8bd6026a21284132e8d9f4368236891b4686b406b5835b80d700d6706c7036cc1b6e06e206c582079554e08b202372231821d48522120f0401440f8c6cc3e04b1b804df22578132c8d9f46d1a1ad00d700d6706c70362c103caaa7023201658f9e43ffc0f08899b029508335134e8bd3176aa35b814f67bbe5cca316a1c1e8e12435a035b81b3e06b6106404041132c84ac04ad2a1f87ff883b864823e7a0b648bd6441b04004471a16c90c588c5a47ff8c81c0f08a0150447a7b8c3e2c866846692174819760cbe0671019f01a5606ac06b1033a80cf00cff04cd87de8134e84d24633a128419260f7245f18c83d104c094b03c62c855175c065045a982cac59ce11ea11c685724573a2b3c16a6090e08f5052e47ff8254913c4050a0507054c43bb43c9e402a040047ff8804c111e866846692334d19760cbe0330032e819c40680069581ab019940cff069501a2863ac080e47b9216c91ffe31d805bba2f5809a884a10253017304340078c42b6215b963c0896718dc8f278316226f917ce0adf0633a2d1c2ac220931437096a05f309be8471a16c90c588fff18d987c09637009be42ec012d01e4e8f7242b922b9d637c04d445eb8159818ce882a45a9811e908a4044e14370fff02508252c4340078c4595962e82002c6c417cc04d4420a2b3a85eb0253826a418b117ae0bd60633a17c8f81414b91ffe0a13050b8283c0a18078c43aa23c9d41dc0f9e4239254c42c5c8704470721ad01ae60d6706c701b18203c2aa7023822389118c0458120f0fff03bc2276863060fff59e30fff18bea34ed1976066817fc01de113b4318244db300587ff81e115c4cb68e1136245e61d41002080088e34297216c90c58affc44db0c02110ec30fe58a822ea816ee8bd605c901720088886684669232ec197c0ce20675833c80d580d62067f8bce509a889b7026e014d00a3c0a3e023d2319d62a28aea05a985490123c865044fd820fc25c4805559d43ffc623c2014628d04014707a38490d680d6e06cf81ad90c54238d111c95240334233490cd48cbb065f0198819c40680069381ab019ae0cea033c033fc1a5406b0068d8c48c0ac8312e1896047a829721479832414b90b64852809a2a29c913748ba604d1052c45bbc238d60aaa216184084d1423d4238d0a5c8a63100a822392a48066846692334d0cd48cbb065f019800cc40ce203400349c0d580cd70675019e019fe0d2a03580351c1a36158a10f9ac20408f4934558463091829723ffc601e3058586ca147861d6844443342334919760cbe065d034ac0d580cff06950805461683dca61ce1112134e84d242b4246f8297218b10cd08cd24335232ec197c06620356033fc1a360a7244db829498084100111c6852e42d9218b12aca8aea0447258a00cd08cd24335232ec197c06620671033ac19e40d2b03560358819fe0d2a068d811e90a5030b40539228f818ce8be705a9824790ca0883f04fd82ebc25c414b90b64862c429a0c2a917ae0bd60633a7c090bb0b35a080085b2431621351613c1f0244b5017602032acd6020a0c0c4633c10010b64862c44a701730101c856e4210831fc59ac319e16ee92b7298305d609bd062c464b0319d17ae0c7f238f052e42d9218b117ce0be60633a2ddd17ae0a3e02a50c0c4539410010a5c862c428f0c19160dc159a05392243914a40c6745eb813510adc9a46064522098152604f408ad052e42d9218b114c609be464b02f9818ce8b7745eb9fbd82972159060b48a630316226f9192c0c6745eb82d1c8e3c14b92b5e18b21ffe0aaf07b92238d0a5c85b2431622ba8111c86684669219a919760cbe0331033880d0006ac0675019e019fe0d1e069501ac01a360d661818011e90a50134545f382f9818ce8b7745eb828f809a88a7242e6031fc2b7414b90b64862c47ff03ffc0a3c301e453185628137c8c9605f3032bd16ee8c7f063f013510b9815ba0800852e4316229c92b340a5204872319d17ae2c80026a23229104c04f412a51f7a18cf300942d92258816ee89460ab2098a8ab204c487ff81de113b40c5a56d1a196019660c7a47092a86d1adc06b6272d0fff03c22275c4028bfda10ec1112115c235a1ffe2f36107703e795eb82e284297216c90c588fff04cf821d82706088f4334233490cd48514065d832f80cc40cba0671033ac19e4067c068381a201a5606a203560358819d40678067f8346c13361f7a0633a324c5f708a63029a032580c941edc4269212845f8885d85e810fff05d923dc9154e101950d002cac12960c5642770187013fc3c9e1ffe2fa91ee508e342d923ffc0bb00baf055ba15710ca08a9605498246c115c08d6163f04004471a14b90b64af9257cc829c90a3c047a45a982479107e04b644b7a27ec0bac19420800852e43162293c193c2f3a421084b68471a14b91ffe2e8003c6213b85f020a724f6e27b8c09a48a5302e90128412a4847a4fbbacea82002238d0a5c85b2451b829780a3c047a45a9824795ee006504573a2eb808400b774fae90198200216c90c588fff05f18193016ee89fe0fae83c9d101c852a045d8bb543aa410010b6486504573a2eb8084015520b64862c5714221d8111e86684669219a919760cbe0331033880cf80d2b03560358819fe0d1b04cd87de818ceaf390f8121750174c0ba707ff8bcfd59ac3dca11c6852e4ab2abce8404c29ca59ae18b20b648b8e05c909a68200214b90b64862c5764a56c82a822e2617142267c10ec088f4334233490cd48cbb065f0198819740ce20675833c80cf80d070344034ac0d580cea033c033fc1a36099b0ac507de818ceaf0a45d507c5912dc896f4fb3829780c2c083f13ff052e42d9218b11ffe2e6d07b92bbf50a380a724f6e23278193e05d415cf04004471a14b90b64862c42770bb345dce8a5e052983278193e1edc44d3a7b8c09a4847a42ea02549104c090e45678ae28471a14b90b648fff0539228dc0a3c047a45a9824795daa0754445d840653eba201a42ea02f8c573c83351adc06c803710aa9c543c14b90c2c0a4f13fd0fff0525814a8400e3c9e0c588fff17330b8985c50899f043b0223d0cd08cd24669a19a919760cbe03300198819740ce20675819f01a0e0688035101ab019fe0d4e03550346c1336158a0fbd0319d19262e6d173a03c9d0a540f72462d23ffc5d00078c574b01d51419a8d6e036401b881c242aa7103d8c7a974a22c68ac94238d0a5cae8605392147808f48b53048f222ec20329f5d0f81230681856312e0a5c862c452f0326c3dc60c1a189704004297218b10a380a724f6e21349193c0c9b04a582ec9154e203a0a5c86160527827f918968a72427904ee87ff8289c143c051103aa23c9d5b241e3212bcb98e0cb00cb318f5062c47ff8b8745c4c2e28443b0223d0cd08cd24335232ec197c06620671033c80cf80d070344034ac0d580d62067f8346c1336158a0fbd0319d1ee484004471a14b90b64862c571c012d912dc842102eb02b9d16a60c9f023d214785394100111c6852e42d921858149e0a72428f0147008f484ee05a9827fd0ca0883f02eb1e9487ff8b68c3bc431690a8006580659831e91c248d6e035b04e59034c31691ffe138303bc2b68d1956053c02a002a180cb00cb3063d2383d0e108e12435a035ac1adc0d87036001b600d6c0f7247ff8223926822dd503342334919a6866a49700262919760cbe0330019881974066c069581ab00cf00d2a066f01aa81a362de903aa2b3c02510a08905fb09ce82002238d5b9eade1080ca209811ac891a08c304004471a1008084209660b302597d457208e6021d0b394f1ac1860625c22392682066844c5232ec1974b696080088e34297222392682066846692334d0cd492e004c5232ec197c06600331032e819e406ac06a7033780d540d1b0ac5029c95b648402041f8597d121454da080085b243162406512e4894a041302ebc11b68c4b458d0190860d493dc3144100121c216ca59e68506029723ffc5a680514050f01444144e0f9e4793a1e310ea8892e16b88b6482cdc3dca11c6852e43342334919a6866a465d832f80cc00662067101a200d580cea066f0346c2b142d79445f02359113c047a4527029c913c613fa0a5c862c54a4a9d9d149e043a044f0b340633c14b91ffe2d3a07b922ba84026088e43342334d0cd48cbb03300198819c40cf2034401ab019bc06aa068d856285a902d5714a4a293813f4916a11c6852e42d9218b1117c096b046b22ddd113c0608023d2312d149c0616096a8a728471a14b90b648baa04b7a22f811b488d643110227808f48a4e05392278c4ffc14b91ffe052604b3880514a5c16483df43ffc5a62a0144027040047ff8559515d413411687022390cd08cd2465d832f81974066606950b4115a3095410db4826290f18850e0793a258c09641291101d0fff07cf228a8144c051003aa21e311e4e8963125822a2829723ffc092c092e0b1401d510a240a2a03c6255c07cf416c91ffe04c444c32550417240f9e45bba28a8144c0510166981d510f188f2744a38672480cc3ffc599a26ac0f090fff058b02cc82a6287be4aa0959283df231690b30154a0aad0c7a82002238d0a5c85b24316217281294056e480ca121808422cd6053923278193e2b9e0c588c96064b8ae782d9217500bb013120a5c8b47051f890e87ff826d81ee48aea100982abd65d4100111c6862c4f32215b90ae00b470320811e95908091e441f827dc25c4238d0a5c862c5630822390cd08cd24335232ec197c06620671033ac0cf80680068381ab019d40d0e068f034a80d600d1b04cd0b1e90a6c0a5f02990a53509bc895e05f382f9818ce9f0242f50b20008f4848c029723ffc591286b406cf8946c132c878c4433814283aa411041ace0d7f09cb01101589412c012fe217e0f620b9a821d02d1c0adc890e464522a695e24238d0a5c862c47ff8b11117c404de44dda292c0a50052605290257808f48f274633a12105764078c4290812a8515a899249cb280886cfc14b91ffe04410495824b814c4179c43aa2338919c68ce6465d832f80cc406680340819f81116899a0bdea26e91074095e04338ac49132c887f46cfa1ad06bfc238d0a5c862c4447219a119a4866a465d832f80cc40ce20675819f00d000d070356033a81a1c0d1e069501ac01a36099a16078b08408f4843a16128319d14a40be709bd0fff15d901e310a42afca0a5c862c462d214a0137484de44af02f9c18ce8c7b063d2383d1c2486b406b70367c0d6c1396132d04004471a14b90c588fff06498319d57082bb203c62afc90874138a423d214a0095409ba44af0259c107e09924793a24791b3e8a5705a901ad00c3c0e1a195508e34297218b157ce8a5e03220321c147e09ba426f2af7823d414b90c58abc215eea14a014e489ba426f231fc17ccae2a080088e3429723ffc52f4047a4793a2d1c121c856e44138acc557880c8a45318562813748f9e44b507c09152e04aa03df286800b3058ba0b648b96298b08e34297218b117a60c7e02fe229c91bfc8dff429401ad01ad6047a46d301af80daca79a11c6852e42d9218b114762b9f14bd011e913bc043a05a38adbd121c864002f50114816ee9e3945f32b308200214b90b64862c4294029c9137484de463f031fc0c7c0be60f812ae2927148967041f82778123c89eb42b81292820022b690adc85700f62220fc48f4238d0a5c8fff051b829ec14e60a47029081e3156a205fc45e982f6c135c2b65435a0367c56de047a429408bdc4dd4238d11cc043a05a38561052f4090e42b72277808a471ba11c68472429722d991b1c0db3036e01bd0120e8b8b424601748554a847a4f8122578168e060a14a6a298c6454238d08e48fff06ff21c010d680d6e06b3836381b14090742460a5e808f48f27421d02d1c121c889b044f01d51203c08c608dd06684669232ec197c0d270695015900ad8843a2b792186203308e34297216c90c58888e43342334919760cbe0671019f00d0006ac069502668293c04de44dda297c0a500a5204b1012c02446847a4633a2ddd3d880b4705c7056e8297231691ffe097e144281e1109d02a1b15280ab8d0b8c095705ed8264d1b3e86d046d121ad01ad60d6e06d3036cc0db80e0f036b01c00133c201502fe213611364a01305f1029e814e605210292021c83e0489df063d232880a080f274293012d02370222e0802847245b3231691ffe2a91150381d51144e0996500a8367d0da08da246d1a1ad01ad60d6e035c0359c1b1c0da606d981b701b7c06f406f90383c0d7c06d6037101c001b16099e05c5aaa9c55608beb063d214900bdc116e4543a26cd337e89560244023d8103c846e42320a5b862d217f10bdc0c7a462d23ffc1ee4a9e915528a878239224bd510411c90a5c8fff052381484120e878c44ef8123052cc0f274507297a8297218b118b48be205f58137918f48a5240e9052e42d922d991ffe092a0495824b80a700a62053385e710ea88ce24671a19c919cc8ce74513832ec197c066003310331c132ca01503340357c0d020d3e033f035781b3e8da246d1a26680d680d6e035c0359c0de80e0f03800362c171685d205bbaa98517c4137a0802862c462d23ffc0bf88bd302f7031e919260c674f3301ef916642078447125ef511665f8e0a5c895e1522a29882f388ce34673232f80cc40681033f118a8239231691ffe2a0703aa2289c5450895705ed8a4ed20208a7b05398291c0a480d9f46d12a7450d680d6e06c701b301c1e07000483a31e90bf888c606530494829723ffc527e201553a70472462d2249c0ca8296e1264241e08028b66435b037ad4f24100516cc8c5a429f015000cb00cb3149d831e91c1e8e12435a035b81b3e06b606f582659132e8b8b44bd247185b32a78914960a73029d0a4ec402a29e704cb2367d1b4486b406b701bd01be40e0f038002e2d18b4888e4334232ec0cf8068004cd0137917c405fc42f7031e90ca40aaa0bb9095e529b099e024219bf840f225e85c5c14b91ffe2965453d0291c0a42052403c6214284028052e47ff8a66512bc29be0793a14994a6c100516cc8aca0220816f012ae0bdb04cba367d0da086b406b581b381b4c06be036b012f9133c080f3e810472462d23ffc527e85c604ab82f6c132e8d9f4368236890d680d6b06b7036381b4c0db3036e0383c0dac07000483a267813be0c7a42fe2123013648ca2043903dc91414888f445d019a148b48cbb49570472462d23ffc132c8d9f46d121ad01adc0d8e06d981b700de80e0f03800241d13be0c7a42460a60117b605fc465103dc90a08297a1e4f0b6647ff82e2d52cc0f2747b92238d111c86684669219a919760cbe0331033880cf806800356034a81a360d66023d226685126843a0ac528fb861d85048239214b91ffe294f4283014200a14293b0793a1e31527e04aa0befa2659515a890f06cfa1b410d680d6b06d301b5886e43ffc52543dca111c918d0cd1294909c5088f8297219a10cd4a767465d81988147406ac068d8562853942d990978097714988b8b84ab82f6c132e8d9f436821ad01ad60da6036b0267826c410050de886f6435a035cc1b3e0d722f5908e34297216c90c588fff05750804c111c86684669219a919760cbe03310338819e4067c034001ab01a5406b0068d83598133428df07cf2145051d8047a4242010e851f60f275456a2578137489bb452f0298c14a40be60acd0319d16ee85ea064522e582b7414b90c588ffe07ff81498512684de44dd23258195e8c7e063f82f9812ce1ec40add052e4294026e912bc099646cfa368d0d6806b8037a0383c0e0c0b2b3eb304014471a11c90a5c8fff0ac50a24c1e4e8a1e145ea2578132ca8ad46cfa1b411b448484035a035ac1adc047a46b3836980dac06e2029402678150e84de448782f98135e84b844ab17e38471a14b90b64862c44dd226ed14bc0528052902f9808f48c6745bba56680bd40c0b1915047245b323169132c8d9f4368236890d680d6b06b7036381b4c06dc037a0383c0dc4090744cf02a1d339c891f02f702f6c14168c7a461d8b8b8297218b10a4c04de4539226e917ce0be604b38319d27141ec403220321c2b7414b91ffe26ac4283029fc0a80053a053d01450143c0511051383e791e4e878c43aa224b81ee48aea13e70a1851adc06b606d1037ac50d4251d1327040145b32257812ec04ba04c582e2d103c881f50c1282a3e3b047242e302f6c153e28550483a36390d680d7b06d5837f9401431691ffe048c141881ef9507e8dfe46ffa1c010d680d6b06b701b301c1e0e1a06f7867391b9e0ba3427081848501a31ea18b485fc42ff22fb809c2282a426c235b81b5686f8035a02e8d1c1e061218f50b1a0abfa7cc419b69019465d822f9255c100508e48b66462d235f80d900d9b06d7036c80e000e1203870241d50008976025d0a0090bdc0bdb02fd031e938e88b8b435a01bd90dcc0d7306b9020791ffe0b5a024a232a918540584058781589153c07be458d26f382fe21384cdfc100518b48fff056501104139c84e442fb02fb80bf40c7a53ed89f81087889aa04198264d1b3e86d0435a035ac38e88def02e302e8d0c2407be458d055fd4de68cdb461727188200a2d99272604da523f0b8b8200a2d99159404410407810f027260b8b46f5235ac1af40aab023304288200a11c90a5c8b66462d23ffc11ec0484139fa20e8101e04ba043109d9c111c9efe053309e404f32a79b46b7036c81c24070c04e7213910bec0bee02fd031e94f3a8cbb066d81a182afe07be45a703249181406120e3a22e2d0d680d9f04c9a1284135409ef444d92a0865d05fa480cc36884a38264e3e3a8d6e06d1037ac1326a67044ab837f90d6871d20800840147ff8212c0848088a4439021cc2f7a880e422f032e90cbc8cbb065f0336c0cec157f046b22369123c87be444d82c5816a4277313ae07c75273099c21bfc8dff438021ad01ad60d6e0376036581b9e0b12448ba2bf82b14238d0cd08cd3465d8198019740ce2066f0406508f4845034730b6653a6a1ad00de80df20707896000bf8a58242fb01b5917168d6b04ab81b404c9c367c1b56099352c1217e8135609ca436c236c91ad60d6e06f501c200df4960208028441135fa9cc910fc8d7f436021ad01ad60d9f06d5835a8272c9ad208028b6647ff89b104de21396040f2207c12ac0877138b235b81aee0da206f589bd4132687be44bb02c682afea6f345c5a336d185c05c6065d834ecf814238d0a5c8c5a47ff836b81c24070e026d217b817b605fa063d271d10d6806ba137a81ef91634157f4ba989bcd19b6888e4615032ec0a600caa465d0338819d60b52080ca82a8f8bc2a78116c10722afe8c12416b047245b3231691ace8d6a435b235bd1ae486b406b5835b80d700d7306cf836ac1c2c06d806ed01bc01c0e0e12037501bd84d9085f605f705fb817168c7a461f82d6c12ae139348cba122809c20c9244c9a1848157e0abe237d0b6644e7217f112ec8dd608028dfe516021ad010ee7a66080284410f8ea35b80d6c0deb040f296884ce08877043f22c0840f221dc12ac17c313270aeb058d810b84a5892c618b48fff1350219700cb00cb3072501d081e7c0f87063d277247094100508e48b66462d23ffc1594044113360945511fe0480024081d09102408f702bb069d83e3a8d6e06e58373c1bd6267046ff237fd0e0286b406b581ae01c1e06be036b03798087826740543a945d14b40957063d22e2d0bec0b2705551284862d2149018f48b27237b0b6645fda97cc2ff421f8e3a4100508e48fff0495029dc14f6265a4437021bc0870048204830392916cc85760bfb27c7549fc935a08008401423922d991ffe044112f8a21484c108d6e06bf01b040d900dae0380038484c1c072403a081d080ed0079e079f03d6c1f0c0f871241a94781b3e86d043aa21ad01ad60857042981bd01be40def0407232e9197e8cbb0330019d00ce4262405c5a71d10bec09760248021f90bf8884b4b0104014471a11c918b48fff05650110412ae0bdb02fe2136917dc090f021e231e9120e8833024602e8d08f48612061320388239224cc4bfe26064240015d8f8ec36881bd65ec608e48c5a5034a35b80d90166b451b25da85b321d0040d2a48346b70367d0e0006b402bb017f917f686f405ed817d85c5c3ffc4bd0874007c3a15d83b908d6e037902c9cb05c3ffc4bc68e7f079d8777c7c3411c918b48fff12e3a28d80e700f3e447d25da8d0a8f4f85b3215d83b908d6e06bf036b80e0019bf45fda2f6c0bec0b8b437a21bd90d680d7306cf835c8272c920e0802847247ff82b280882259c43a122048081408f7047d815d83e3a8d6e06d1037ac2f62a5a2043f096ad0d681c7445ed817f91bfea2c046b581af821e42b2808820d7b06d5837f80878251742ff226ad283435fd0d8086b406b5837f80e105fe208e4a51e12bc21240080284724220877211adc06c10364036b80e000e120483a243c10fc84ba04230212c49068d9f435a01bd01be4258002fe227184d9c2d9918b485ee05ed85fb818f48b8b461d05dc87ff8777c0f3c04724297218b118b48fff0565011041f2e0f9b03aa23dc93b908aea06b7035f80d900dae06d901c001c24253946cfa1b410d680d6b06d981b7038e88def04ab82f6c0bf884da45f70243c18f48907421e231ec123e0a9f05d1a30280c240c1b061301ef91f3c89df03c622c6814341f3e0abfa3c9d19b6a0b5465d818580d58319e16cca48349cb235c91ae606f6128d0264912ec0b8b45ed817f109c213621ffe0f275261a22f811b48cdb4338232ec198e0d3b03560355c2b6424f7416f092f4587095604ab9feb825511bc85b32255c098c58c23e0e8bdb09b50401423923ffc49d8886e0437810e009040906072528c711adc0da206f585ec516cc8576127f07c1d171684c602fb04b7c4e5c255c17b609b2494a05fe835a037885afc17185bbc16c90c58861606170319d18162dde492ca49f1253a832148f61bda49d2906f4ee486e28239231691ffe24de459f816801f0e9dc842bb035b80de416c2492ca49f0ee424e591adc0d725253a35cc37b435b80bec4d3a181c319e48dc92d20874089e09aaa07882972338d2c3c8cbe02982075822f24ac833420b6865d8336c46b414b90a10050a495d0fff07cb83e6c1e4e88be046d2336d0ce08cbb0663834ec0d580d570ad9056283144100111c6886a111520ff418f08720439a447878fa69b879742d4848f416c90ccc0d3b0b2b04228380091e90bec097602fe246f10bdc09ae40a10c5a46cfa36890d680d6e06d781bd01c1e070049190c5a5034a35b81b64070007090920d1b3e86b4037a091e90bec097602fe217b820c0a050463d214b103fc1005132c89974bd8a12e812ac06f6440f235cc6b9436b80dc407000709206b8200232e81a76080e4ad91e3e84ab081e922508e38413090e83342334919a68cbb065f019801a56069c069501a4848c41f70411f05b242a5015b13cc80b8e0dfea163055d41748bd6c100111c686684669a32ec0cc00cba067103378101c9e9008f50c6746b7205385bba15289d1c8cf522444b64447416845afc15d8f54c10010a5c8fff040725ef51974865e465fa19850918092b065d832f80cc0066203340336c19de06860348834cc1abe06760679834480d2c06a806ad8342c111c89cf02740274c14de05300533029a845d223e011e6839280e840ed2079f01eb81f0e078447cf21de10a2823fb11e5a3ffc14ee22c303aa29008123c8b5207b9218b116a60c67463d8772418b48e12038708c4c63d43ffc1174045e0793a18703bb484aa37a90fff058b08fad45860754446d2117811b688ba0793a2c980c3807be4dea2228c09541e321ffe1ea046b707ca00ea888da422f0236d3d308b26045187be823922d9918b48bcf05e9031d818ee0e4f074503bcd3f5a8dfe46ffa1ad01ad60d8e036b0241d148e5d1247940b2747771dc93d41040145b3224f8127e0714073101d801d9e0eb6477123acd0a28140904c924988f504100516cca3b14547815201cec0f3307ad01ed934407aea474e0f7a43dc01450463c0f3603c0a1cf01c7e1ea81dd7235407a781e211f2c074a072d01df146de1eac453b812682cd6875846c72363d0d908d93435a035ac1adc0d7306cf837f81b740e1b036d037ac0e14180142d708e051174045e0797225cc3e7c8992425509df85b3218b118b4891e45a98319d18f60c7a45f7032a9187405fc45ed8b8b852382d2c122e8b5f499d8d9682d9218b11ffe0a27050f014440eb08f2e478fa1178123c88da446b22d4c11460c675182216391546231b4569815a8159c0c8a42b922798175627fe0aec0514118f0607c0802847251a12225c09000e6743992731c3e3a8b6246b702d481b142302123d233c471b83bf920de86e246b721628200a11c916cca32e421c038b91c5699a24f8ea46541adc0deb070588c8c62b440d11adc06b610b103b8d398e104e05b123a6916a42320123d22f60b06065e05c5c117813bc8c3a14ee0a7b461f1efa18b505b2448f22d4c46088aa3110602add175414021866588a14ee0a7b053f824ccd0ac382c3dce8c56462ba17180c20061c0605012a013d63c4a12de0c2f0a010401423922258089808df0397211781cd69f3e430e0621836e425784c9431691bfc8dff4380a1ad01ad606b80707837781b8c0de610ba8c7a85ed9ee7823922d9918b48fff05c3817100c040c060639818e81cae0e9203e723c3d0fac8ef7428a0314d41d487044705a1ad01adc0d8e037101bc8120e966b052382a1d0a540796422f0247911b48b52058b015d85b1411c91264110c3e510dfe46ffa1ad01ad61c74436b02f6c9c9c16c90b9005cc13150ffe07ff83e9c0fa80728072903a2c0e8c0eda07a303d1c1ec607b203e303e381f3e07d007cd23ea90a288a3a08008fff0d320223d0cd08cd24669a32ec197c0660065d0332819bc069a040721140128e08db4415215302c748825139e0541100985f95143c8618407413a83c3410010a5c8ffe04bf0275809d8078643bd2861810ec080e4a9aa81e10cd08cd2465d832f819c40ceb067901a001a5606ac06b1033a819fe0d2a0bce089550a981ec44413810500f8085d205f3081e91adc06c803790896c201e851e0a6184d48239216c9091813454483a1760fddc238d0a5c85b24316288a008f48528111f8319d17ce0b5304df2247915ce85d805bba12e117ac094e04fd813510a6819420a5c85b2462d23ff818f60bd7051f015b909a885a102d102538129607c045bba3c6d444085d20aa5035b818f486f205ab0b5f831623ff83eee07c05110235b8443a8c9344310b664f73a16f103d431690d9006f2070907e3863d4319d168e818a0a5c85b2431622f9c174c0c6745bba17a8147c0b9209a905b245d702e9c55bc10010a5c8ffe10bb01e1909d0218604072207c10e617e510f7a59ad1b1c86c846c9a1ad01adc0d730382037ac0e147d660b648ffe05e322d9c5e3c238d16cc8ffe10cd081e10cd08cd24669a32ec197c06600671034bc19940d32066f01a682f380aaf10da083d00eac88da446da1140089c08a2078da11e90f808611022f0315d1e5487044383286810d6806b804ad0359c0de80da305c5a4e580978265a16cc8c5a50d00265d18ae8c5646cfa1838183e06b4063d21bd018642e2e11c68ffe07ff82bb80b20858e42a60228811ac882a42508868018ae8c5646050187015f68f2a45a30117823d41c110e0c86b4035c0359c1b466b121ffc21874200a14b91ffc0508028503ca91e36962e438221c190d6806b806b38368c103c939604bb8996907a0756865d232fd197606600334019c8265e179c3df7052e452f813042a7e462a0b6484c444c52258890ac26d90b64316915940a5a0651830c8150e8b5f503d0291c2d4414b942ce892b0bce25ef508145e9442c48d6e0364059ad0ac42d990d6c0da206f58382c272c099744cb2315d0ba07c0e0d900dae03710384808e4852e462d23ff841e20756509507e6118f48b5205ab8241d09080a4a0543a292c0a540f2a509c01de913a408760447a19a119760ce2067585bbc807c84b03eb286f4437b21ad01ae60d9f06b904e58132c84ba04df996483822848038343ff814b40c330543a3159146e211b038221c190ef486b4035c0359c0de80da335e104004297218b118b48ffe04e9021d8111e86684669232ec197c0cba033e01ab019fe080e44cd813493ef4094b0633a3c6d19260a4618f50ce2465d819a103c410010d228692465d8198019740cd30407221cd03c41268166c105746b7038483f4a7ea208e4a0d518b50ffe07ff854d041963e6a08028b66462d23ffc0c040c06072b83a480f9c8eaf43eb2314d09340b36038327d6d3e9886b80423812e81b46265a16c68b624f08214b014b4406e1574855c45519ebe835b08321034c3ffc0cb80cb61f3d1047080320c545dd1f238200216c91574855c454b07c51101c8bae065d232fd1976066006a90356c2b14313e2f7a81e20a5c8cde433821980198e0cd306ab8223914de189a159c81e20a587da211c688bb0934a07882d92804c111c8b77466925d4d171c674a11c6852e447983a79125c79860aa4204d40f10b6642bb02fed0bfc8ac742fb13188b2aa81e12f38926b0cd104004471a16c910d40e530a9c20788200a11c908822082043f22079092281fa0802884602120470826b12149008840182e90b77843b203685230a8785b3237acc12c14b911168a6e11150d120a010c7b18cf04704fa90361d1b1686b4035c0359c1b46819a16cc9ffd171706b606d1037ac080297b716cd09762f67205f132f0bd70add203a401f0a4a120f040142392367d1b4686b4035c0359c1b161f3c44712231c11944bb619260be30a581f9883711e37869581a70fb7c2add159c7dbe0a5c862c46058182018ce8520271b200608f50b5317d508e342d922b8d0ae4891b3c75060618cf05b24fae87ea45bbc32e9403e32fe0f7c95840f19202d4bce233890ce48cbb0330019a0197e14961117044649c1a19a124b2525a19c4806e1b46914d11c5051e032822d4c23d456acbce41ad06b3c34ed1a7c8cbb0330019a00ce4179c088d0ffe02f127bc0f814331c198c803e1ffe0aea1ee515eb421d161d82382105846fc100110ac085a101d052e4334033f8088c8a67134f061613fd0ce3465f01a581a747dbe0a5c8668067f0111914ce134a18b48bdb04ab817f117dc0c7a429202a1d09c4465e11c68d3b469f232ec0cc006640339020a908a411ea08028b66462d21ad81bd606fa040f22e2d12f60aae02fb027390bb88daf436c230e80d680d6b06ff01c202b3c17f20b64862c43342334919a68cbb065f019801a7606ac035081aa816ee95b204a78182017349fb9189705ee1925085602a9015282b6478f23d0c3ace144e7ed6168e054a0add0b4b0fdb0ae7830b017a8633c247916a42d7e3d70057621490d8e436421ad01adc0d9f0bc5905785b323169179e05e80bf90be33f0b1f594fa622328fadc11c90de88deb4fa927e210d680d6e04638218c1b0e06c80483a22bc471411c918b486c803790384816be8c7a42d30436d0a58241e08e48ffe024207ddc120e9f870f811f7508030b5705a50b5f8471a3ffc152c0aa3055ba2ad92b640b1f4fbb811e916a62b9e0a5c8a3e05eb89a7829721478bf441bd93ea48d730465035c840f42a8c0c588fff0571a15c90c9c16aa17ac12b3134d0b570929052e44e9021d83e2c888f428e019a109dc8cbb1a0f0d6e20af0bd604a709a6870727908fa642d9918b48c56462ba30d8186619d5171706f4437b21ad01ae60d8706b91f3c8200a1c110e0c8e0e435a01ae01ae60d6706d181b18103c8863208b043c1365096f09fd097302950a078200a7a48208c11c208008554468fa1a4119760cbe033401978f4ac238d19748cbf465d8198019b60672046da227823d410050d6c0da206f58411cbd8c7c513be656ca08e48c5a459f816802d8431690e000e1205fda17f917dc567a123c11ea0a5c9ed60b65040042d9278cc16ee854a055d21a450d248cbb0330032e819a677b216563e7a3e0a2d9a25b0336e1b440deb3cd10976171705b247ff83e5c1f362dde0a5c8530052705ef4447c36b81b6406e2070907bcd14e60a5a2f730c5a4273278fc543c4d6c6a3431690dc40700070902a1d0bf88a4633a7064618f50b6646f58382c31182e2e0a5c89d2043b02f58111e86684f670cd28297216c91ffe0f9707cd81de113a408760af58223d16ee8668466922f5819760cbe033e033fc1336787a0aec1ea946b701ad81b9e4d6a080085b2465d034ec101c8a9a16ef05b242a5015600aa47ae60e3c69723c662dde1ffe0ed242bb12588c5b063e531ae92d61c170fff07ad03e1d1f2c8576303f05760ee4235b80de47a920aec1dc84e63835b816c48b63481a214b0f08421c82f7a848c3ce305ea05a3856e82461baa835a0359c40f43ffc1e4e9a6e0f1917e9101d0cf203441aee842f847083280c67822708d682d9218b1123c8b53056f079900ad88bca18cf05a415ad040145b323169127c093f025003b8913248d9f43682368d0d680d6b035c0383c0dac0706062b230cc18f4852422dd0dae037101c0020c085ee0292026cd0bf884e2150f0b8b44bb099282d10304c645418b10ad88c8615af08e3431623ff81ffe0a2b028b028b8145e0518071b039bc0ebc0ebf079781e601e74079e479f81e801e8c87a407a5011d008ec0c5f0631819703bfe0e9e424d015d8f0ec35cc10be06c608e1052433a70873054b0222920c42ade0bac108a0cf00d0e39af0a874296106087ff81a70d85410011a768d3f465d8331c0d220cc6055d22a58407432ece6d4334919a69607465f01980152c0d2a067b02add13148aa325230876134f09db05950289c3c1c11ca0ca8406e08028521022d0237d11c490ea4423812b840f4436d0b5849ce20ae905146b701bc816c69e0116c504724944244241adc0b6345b1240d1124e05ac21b71dea0f3515412b2704004447219a119a68cbb033001a0019bc09ba441f88da8200234ed1a7e8cbb0663819a0198c080e4439888a8575074cd162c09db02972770109d009d203bf23b993bbc9b942cd705763ba505b245d502e9c4ff414a812e6061c062b21c110d680db3036e16138ee303cdd16340f4e428a0731c16c48b57081a235b80d6c0da235e31d664edb22aac10c406f249a60ac68ed2a141814fe1d5a458d03cdd0aec1db23ad30de24d3a0de685b122d8d16ae0b56265d052e4439871f4111e8cd24335232f80cc40d0e068d829c9188e04f636390400429723ffc3aa21d5a458d03cdd0aec1d6f0b35875a5080408730447a19a119a4866a465d832f80cc40cf2034001a201a760cca0695034dc1a3605a40539231280c421d7b03bf2759909740aab043102b19132c8dd246b986d282d921379244e09ba45f302ddd09708a9a04ffa15b911a405ca10550d8e4c0081ad00efc8dfe0e1d088e896304019107404014e3e21ad01ace081e49cb02a78158e8dcf46b701bc8235c40d20a5c8ffe07ff822390cd48662068d83598195e29ca080084014297214200a140a1a03c823c4d1e9c962e444721c110e0c8668435a01ae019760d6706d1832e80d001d120407220e8103c84ac04c92257812e609ba0efd0401429726c241e6e9d054283029a80a10050a050d01e411e268f4e4bec8276c2c5c8704438321ad00d700d6706d181ba03a24088e4334232ec200c883a040f215d8272c0a9e158f0401440f821cc103c888f44bb8334913248cbe0250812a819fe04d21dcd09db0200272381e9c97d90d10073650804051402bb073b811b684500df503c4d1dcc861102908731c18ae8b6245b1a2d28d1c414b90b64866e466f232f80cc00d0e06a70334c111c84e804e901df91dcc9a760d6603c4d08a004f64bf009ea8334088a828a07358e5a412a04f5c11c90a5c85760e61232ec2f4484e804e901df91dcc98010dfca291c120e91ae46f3265bc21ac86b803809978820023ffc1a56069c0803222f80840079042d50187015ce8c5645f105ea4705c100108e4852e446d2336d19bc8cbb0330019980d100d2b034e0401919a6088e4274027480efc8ee642bb069d830021bf94d66029cc148e09074e4a2108409fc079044b99b3687ff810890b5405b24573a1758938414b936ba08da446da22e838aa9c7d0e35270d4375286914d37a32ec09d00688034e06c6c80341140d8e431691bc40dfe05b122d8d17f68ca605ab932e85b3236bc0de80b8b42fb025d84e7416c9153685cc05cb09eb8200214b90b648ffe07ff828780f2088be0803220391976065e4334032f8111c8d12034801a581a7406a602741bb6829726f7913c405910e23022b919ae8cbe0669015d8111c9c2f4274059ad30021dfa0a5c887302bb070bd2cd68d8e4c0081ad00efc8dfe02740223d17f6866845f1032ec0d00137a0cd08cd3465d819801a7606923727052e4e11822b919ae8cbe06690223909d009d203bf23b990a426fe60800852e42d923ff81ffe040204398209c37d4088a4773219a119a48cd3429086fe419760cbe033001df919e406800695034dc1a9406aa027401690137484de42b7217580bd88b9305c703139244e09fb09710fff0695034dc0b482b5e18b49a760543a14b014b4132e05b1a37891bcc86b4035c0383c0e020c7a42f705fe8200214b913a408760447a19a119a48cbb065f0401919fe082609a50f13422806e3919760668034886e643752057605971bcd8295025cc14168992436e21ad06cfc4bd886b410010a5c85b247ff03ffc111c84e804e901df91dcc98010d3b06eb0101c865e465f033681a240690034b034e80d4c046142d506ec015ce8bea42eb02eac4ff416c90aa885d8061709fe8239222f8d9e4291c483c10011ffe1b93434f234fd197c0cc7034b034e8198c080e421002229156c85aa05670ae38b35a14b9111c84e803bf215d8c00c16c92b64055c455d22a8c8dfc100116cc8c5a47ff81a001a56069c0803222f80840083f03c8216a80b220ae745f106d9d14ee166b46c72363d0d908d93435a035ac1adc0d7306ff036e80db40deb03850277c141485fc430f030f8bf5414b913a64e5e36ca09ba36c7052e427401df90a54097302bb02fed366c49ee08e4852e47ff8336d0cdc8cde465d832f80cc00688034e034381a540d3706a50334c0b480576059706c98111c84e804e901df91dcc98010d3b059ac365c0f134d8c84019362007904295025cc150e8a470483a233816ae0b6246f121ad01b6606dc04ef8a078297213a013a4077e47732600434ec166b3599052e4d9084019363684e8111d052e44398223d13a41b1902888f138d88028783c8410011ffc08730228013d913d48608020a017b02b7410011ffe08be027f225ac084205aa24e1052e4d61a273c09d009d204e9829a80efc8ee64d7ca14440a280f1347a726ba92ae255fe35da966b46c721b210d680d6e06cf81ad81bd613962f630aa316ef096f13fd05760d3b02c9cd744228c182413da08008ffe0d6603c4d114608db4337232f80cf00d0e06950352809ec89ea460503048182c0f4e4254217b018ae8873020a0382d0adc8d6e02d081bc85b1c148409540a874296040d11adc06b606d104e584cbc15d8111c866846692334d19760cbe033001a001a56069c033c033fc19bc1a7f04ed814b918b49a9d428401428143407904789a3d392f541a200b172382d1adc06f20380040d116c48b6345fda2958194c436e080085b247ff8236911b688a3045103c4d200c8420041f822f80b5409ba03c822b9d0efc92704295069d830020b6705d3059ac26be0a8744a9014841dcc887609a50506046d2236d114608a20789a40190a1c08be0f2106e046e321ad00d7006f4070781c04bfc455c8349425cc0a545f7e08028b664547815201cec0f5a0bf301450d18c223d2bd606684669a584819760660065d1213862d258c80ac086e646e7a1ad01adc0e0f037901c0020688b6245b1a17f90b584b7a15d43d4a0b64858c05498672115748b8f0c190b4702b722439152c054a044f0952821d02278121c8cea465f03348445411e908bc235a18b487044705a1ad01adc0e0f037110ec862d258c80ac086e646e7a1ba10d680d6e035c0383c0de41034438302d8d16c48c5743231209853b829ec14fe09330d0aa1c781cec0f3307ad05f982c64603211c6862c4cf52167016740b3e0723039fc1d960f3b07ab01f101f1e166b4364235b81bd60b330cff83bb933f88574301919e94c06216b8cdcc14b90b648b6644e9021d8111e86684669232ec197c0d3b069502b6917a60bd605bba174833c42e2e0aec657e16cc966b4364235b81bd60b8b45ed99e18b35a31691b1c8d93435a035cc1bfc07040385017f118ae8c5646510306c63d41ee0c0142fb863d432f808740b460695056e835f01b58cdfc10050974196609c908be0845040042c602a4c33828aee02a905d1857d4163015262ada08028aca0220826cd09b0883208790b6646c72363d1b2686b406b5835cc1bfc0704070d81c2818ac99ab05d985fc862d217e80bdc0c7a46190caa8200a25ec139c884b0bb90b66462d2661c3322160c05fda17f9171685ee037a237ad0d680d6e03820384818ac8ca218f50b6646ff237fd0d680d6b037a01b58171689af45cf09b3862d265e11bfc8dff438021ad01ad60d6e070781b581c1609b3462b217b8186431ea16cc8c5a45fda17f917d60bb302f703159305a31ea16cc86f246f3235b80d700e0b0380996186ffa4a4c26c421184cb412e80802881e49ba97ab862ba2e6c2ff4100508e48b270c0f863b1090404080471a14b916cc8c5a47ff82b281c7e8aea0c91a16f031580bfb42ff22fac0bb40bb605d9817d817a60c56471721c111c148706427401ad01ad606b8044721bd01c1e0dca06d181ba019a497f5063d21581197c0e2b463d8264915240550467f834a81a6e08760250815e00adc84d4424305a4829722d9918b48fff0c7ca1c111c168706435a035b80d7006f4070781c001b4606e805c5a5fd417f685fe45ed01738173c0e2b45f105fb818f4856044e9021d81c5c8c9305510223d1324866844af032ec268a0d2b034e016a8573c2d9918b48c57462b263c817f698d00bfd0b6646ff260ac0d6806f40c6c0b8b8200a11c916cc9898444b0225c113404800409062d831ae8dfe4380260ac0d680d6e037a0382c17168c57460d984485b32316917f685fe4c668315d18ac8b9b0645832889cdc2d9918b48aca0382238291c1686b406b5835b80de80dfa07078375c1bbc06f205c5a5fb817b40b9b02e702fcd160c0ca6301b0b6642de062b017f685da05d9831590e0886b40376058a85b32316915940dfe46ffa1c010d680d6b06b70383c1b940dcf07058315d18ac8c3205db831e90ac0860e0aa10472462d26031146c0636031c061a5310a988b4380235b81c160c3618ad0b6645fda17f9176618554c160c568200a2d991594182b05fda17f930aa86b406cf836ac0dcc0df603820315d173605f045c5a4de81bd486f646b5835cc1bf60d7205f9a2079272c04ba132d0b6645650611017f685fe4c2aa1ad01b5606e40373037d80e081822462ba3159173605f049bd015400b0c158216cc8d67037a04e5830960b8b45cd8173818ae9846158f0b6642ed02ecc158c8c56437421ae038342d9915940dfe46ffa1c010e0286b406b5835b80d7006f406ef0373c1c160de602d40315d18ac8b5e461b0161827382e2e1ace4e5a1c1e86b40e090b6646ff21c010d680d6e037a0382c17168c1f18af0aca037703788c06c2d992c168de24379237990d680d6e035c01bd01c160701062ba315917f685fe45cd82ecc5c5c559c4f9416a05af459ad1b1c86b406ff01c1018b48bfb462ba3159194455be0e7859ae1b1c86c846c9a1ad01adc0d7306ff037ac0e140bfb4bf705fe896f84e685b3231692c180b8b45fda17f917d6567a16cc8c5a45f7017d8270a31ea10e65f86168c08a6121d05940f6d0ffe2f470b330fad083a103d05ca0bd90aea11150b97182f0521025502a1d0dc48d6e06d1099287a722cbc79bc100111c697ca04072215c114408db466da19b919760cbe0671033a8bd3c238d19748cbf465d819800ce806722f4f04e0135f04ba13270cd24ba9a32f819d45d5a080088e34439810e880a431e90bdc26ce132c899744bb012e81716895b103d0b6644cb2265d12ec09571717081e44ab099785998f4e86b701c005fdc5d5823d433ac48f43ff816663eaa0b283eaa1ffc0fff034601ac8195e4aca0ba82dde11c695e20a5d0d8e436421ad01adc0d9f06ff037ac16cc8ea205fda17f9132e899645cf02ed85c5c100516cc893e049f84c882d9255e831642d9918b485c205c302f3c0bd00bd2063b031dc0e4c0e4f074383a280ed407a007af83e281f460b7a05bf031ac219a90d606ff237fd0e0086b406b5835b81ace0d7f06c7036bc1b660dd3037601b581b6e0dca06ef038181b140da206e78382c2cd60b272e83043a05a30227c4874100111c686684669a32ec0cc00cba06710337808f488da446da22ec1144203a113e236e10e4087604d98ef385b1a2d890b420b520b6d01e512e12853a053d05c7d10a40b570200211c9120e8b4b07bfa289c1d568853042b820390a280511065d23e991e348ac7465d82c68182408a3054901a602bf45c74144e3aae0a5c892e05ab811c90a5c890742420122813660ef344e9021d82e1c0f0b429316f88200a1104139484e64425087e8239214b92db816ee0755a24b816ae0907493da1210091409160525826cc1de689d2043b05bd915d41eea11c6888f4334232ec19c40ceb023d2117848f4100508e48aca0b71a23d8092405a8446fa11c11166085f103d040142392241d122608e2446fa211c823421482d1e10060802852e4565059b41e1684e80b5183e990a2016ca44290315d158e8997457f820dc2a8411c916ae0907493da12100914091605a58292c13660f7f4779a21d82d76169e1d57052e449701111080088e343342334919760cbe065d0338819d60d2f0699011e9123c88bb040722bb80a9808a2030e02bed181418aa0c4016960755a287c16ae04724483a244c1196237e08e4847044712231880ac10050a5c892e050d028782d1288520563a2b19132c89974427820dc40f459d81e348b570200a11c9120e927b448b02d2c12260c270577813e913e684ac050304388103c8aab0b15047245ab8241d16960f7f4abda2a48272c2b1e15d4223a0a5409731395163308e50e97424d125882d922ddd12a605d8130f0fff055ba157115262c7e2c4216ca080085b24aa0826290988935f496a020fc172e593e154e2dde11c6961e0447211e90cd088bf271908e3429725878111c847a43342334d1976066006758353c0d5806aa0ac50312d0c308a5305a9891e8239214842c5c87044705a1ad01adc0d8e037102a1d093058361ffe05760f5d0b8b42fb09ce862d2315918ae861a061b85528aa04238d0a5c8cba4b0c8cbf87ff854987b942fb865542ddd12a60966130f12c619c508e34297234ed1a7c8cbb0330019a00ce4132208f516122c2309df0a0911d40b65052e4afd224ac2c0e223a1266241e17b617fa08e48c5a459f816805af410010cd08cd349afa32ec0cc0054a065d033d80d240ab74407210842624100111c685b24990811e909888ce24965a32ec084209660348927d85498aba82d924750af04238d0a5c8d3b469f232ec0cc0066803390223d1256049608f5052e4aee224ac092c574e111e86684669232ec197c0d27069d834a80ac8574611c695ab08f505b24447a4e0c0cd08cd24669a32ec197c0660065d0349c0cf00d4a067b0262921dc12b749b302d9c4a9c14b91256111a11c6852e4671033ac0cf8068006a5811e9125605282b5505b245dd02ef85bbc29c92b340a520a6d8ada897c0ce28200218b11ffc087609c522668137484de44b5020fc0be8864e123d05ee18f509ba443b099a89a990578471a14b90c588b4702430319d14a429ca2b1010020b64862c43142313d181e060605bba30ac633c14b9282c18b22af2898a426222528a4bc14b908740a3a05a30229c487414b9125c4e5608e4933d18b50b1a26db05e60ac905b24aa084d085bbc550423c64d7e197619a219bc86602709118e0cdd154121dd0472462d215040930093302ff2241d19164ca61b6e8d6b1c150fff1ee50cf643300334c2224238d1974066606710406508f488bb08450b66460f0291818ae8704470521ad01ad606f406db8385c171684fa45ed0226c2a56243a16cc8e0f470921ad01adc070406f58315d0c202e2e21e016ca183c31ea0a5c85b2452f814c8098204c20a5789be89bd8b77824d10a4842d88d687ff0f7687ff01970196e3eaa1ffe152d03aa22cdc7cf4166816661d621ffe05a105a3032490c1c1efa1ffc05761eed088f43342334919a68cbb065f0198019c40680068f8349c1a560d3b0356033a819fe0d1e069501ac019ec08e342d9218b12a0414fa459d02cf815b48bd605bba2e9812c40986426809bb8297216c90c588bca05e582f3809bc8a5e134f08e34297216c90c5894e944b10536916ee8516052f028f817ac05c802f00319d0ad894c00ac908e34297216c90c58898645c902ddd0bbc0ba604df24d14145c0a5e0a6b847a85eb8c6782d9225880980530a0a5c85b2431622619094409460956a2e98137c89bb45318294809a00c6745a3815b91914890e457b0a9b854d856e8569090e85bba2f5826a4238d0a5c85b245f3826f912c404b0026002ddd17ac04d4428f011e916a6055415cf05c80ad90b5215cf04d445f302f585bbc14b90b64862c44dd213790bac0be705bba319d0b900b8e02b7231fc0c8829ca11c6852e421d04e2908f484b0029409ba8258080e8200210b00854203a08028b6647ff024d8127c093f0250038981cc40ebf03b003b381d9e0ed6076d23b78102c05be02e0051890a820a7e24b10441036001b609dbc14a026f431691bc40dfe09c902d8917f68ca605f9a31e91bf68d6b0e1108e34297219a119a48cbb065f033880cf80cff023d2266c0a3c269e08e4852e462d21104281212584283014e814f40a27028a028780a220e97477123aed0eb8892e0a1ca26d82766143d45f7031e9276c86b406bf836bc09c8887e449302d891bcc86b80380817f917a64f6217f689ca46ff21ad06d7c14b90c588eb6427401498282a0bfb4805a37f91bfe870042d081ad01ad60d6e070781b581b4409934429022390cd08cd24335232ec197c0662035601ac01a3612eb026c03acd0a380a72432b1324862d22f88280405fe46ff21c050d6806b806fd0379817e68ca616c50472453f81260126611bc4483a43246cfc14b918b49258453d0289c143c0e97475da24b80a4c13f005f9a37e91bf686b406b584e480e1031ea18b48aca031a0329816c48de34379235ac1adc06d606fb836880be0899344cf826bd10a408720447a19a11976067c03400266826f414b918b48eb645f704ecc18f485ee0759a274810ec13b6435a035fc1b5e13ba092c2289c0a220e9743ae224b80a38044643342334919760cbe033e033fc1336269e08820a77024c021f82724367c27248a7f2379047242208383d0e1086b406b58367c1bc406c0036c046f114fe053a05b121391124c21fa17ac15b2272c4dc21054203a09344c9616cc855e05d1099785cf8560863d22e2d1c248d6e1bd712e0111d135208030b1a045188db84ab84da862d237881bfc0b63464705fe85298a72865d819982114100110e64dca1ffc09db0e8d06b40dcd0bda17170cd3111d08760447a334d0cc00cf604c52251809444d7e26b619a2080293750563a20dc106626be0802882e041589af840724b1865d4265d13268a1e097d0c1204518236d0afc866e465f0d3286070c4b8200218b11ffc0873020a0252809444af60b648668496a02ddd197634ee08028ac642b0220bc10c4207a23c4235a1976336e1adc384a10c40866103d052e450b898686f58b8b8809047a86b70dcf83342334919760cbe0693834a897bc14b90a5011b8265f096209890cf64990a198019a64cbe1b1e070820370d6b1bc705a816c7047246b3a1ad90d680d6e06c3837880d9008e2480a8b638991052e82392316916960b4a0483a31e91b268d730e150bd30bfd0e3f263f0cae18cf08b3103d092b111d067a493592dd839e10a4862d22fed0bfc9034465303238833417385c5c2d9918b48dfe46ffa1c010e0286b406b5835b80d700db3037a0383c0d840db706c50373c1bcc0b8b463d2238908e08b634563a47490c90064605a50117121c40ba213e50cbb258f056415af0c5a46f1237990d6806b8070781c0418f48bda0bfd081e445789078297218b118b48bd30647031e919260c674657030381476322a21f016ca236836be191c31ea11c6852e423d21258962449b0334432ec1974203a1adc1c021476319e080086684669a32ec0cc00cba067b0203912cc131219c49028465d821cc0cd0222e19760668111d08e3433d233d91976066006710334c935415b115ae8c860bd90fff07cba1268755416c916ee856402e5017302b64238d0a5c862c428b028b85394238d0b64862c443b0251816ee8bca02f302f3818cc0ada44d3a121823d411c90de88deb435a035b80d9406c8048b89078543a282d0dc086b40db90dff46b586d682e60ad68200216c90c58887304a50105016ee8bca02f3056c888890b384eb82768771c17b826d410051594100b4563215811694082f0aa10b7742a50ab78239237f90e0286b4035c036381b8c0de6244d04724364049a0483c3ff81a560d4b05f50ae7823d232ec6714223d087411ea08e486e2037902a1d122c2d8e0e008d6e1b450c5a4749026591b448d6e03800436d194c2fee197632ea08028b6647ff03ffc127c093f025001c501cc40760076783b491dae0eda476f8204c0b7c05c008f28482013b60472462d2484923421231063d2383d0e1086b406b581b801bfc0dfb0543a2fed235a090749088bf38239231690b580ca60483a2fed235a07014543a1ae06e342ba8911c2a1d16c68916120f040042d9222390cd08cd3465d8198019740d3b067b02629098884b004b110df84a50b7785f709ca867b10ee88ee0b628239231690b580926063d213910e108d6b0db105ac18f50a73053b046c808e48c5a4565047c90ca80c7a4707a1c290d680d7306d5837881bec0dfe06c982d8d120e848a04d791a2862d22d891bc48de646f3a46250d6806b806b98383c0e020dc708dd8c7a84ed847848edc12884c5445b466f411c923aa8d6e03790465881a447583794473823a486b8038085fe835a0dfe86b7036888de417780bc02dde18b48dc606f304640543c3169191e0c8e0543a2d8d1b8e8d731bcf088b43342334919760cbe0693834a80ac82b6a0a942dde15de162216ac2d8a13b6264a18b48bfb48d691b58334226f919761a02194e2a1e0d680dfe17f70472447b045d823122d8a16ae2d8a08e48aca048b0291c16c68de346f3235ac0d700df70380817c02ff431691b1c8d93435a035cc1bc40dfe038502d8920522fee13b445ba124e2d8a18b48648064782d8d201017fa0c902d8e0d701c06197c343a1976067c0340026684dd431691594044106f12378d1bcc8de7435a035ac0d700d73070781af80dac0df703808371c18f4843c22d90472462d216b0124e0c7a4543a383d0d681b820bdc13620cc0334e18b48aca0543a26bc194e05f017f5047245b323169227e88fe08a2042cd1adc06f2037f01c001c240b6245b1a16b018f48b4a064702fdd17e685da02de04530158c913108e106b81b170aca080f210c81ace86b4037201b980aa0158208e491114249035b80de42d8a08e48c5a4897a44451adc06c803790384816c48b6342d00241d0b4c0b5618f50d8b435c06e8823922d9918b48aca0859a35b80d9006f2037e01c001c240b6245b1a1680120e891302d30237d18f48d8746c5a32980d6806b806b381ba0203c0ac745fba17382f8410050d6c0d8a06e78407885e4241d1adc1b22161c2b1a16cc8de24379237990d680d6e035c0359c1b9e0701080f02fed0bfc8ac74563217680b9c435a0cd08cd3465d8198019740d3b067b043b917760bbf16ef098a487404c4863d21950543c2a1d21c413e2080085b244a381290101c896616ef050209e104b204b182ddd1294203a1936312e133c26be18b486e2070902a1d0c9031ea16cc8de246f321ad00d7006f40380843345c5c12905bbc2d9918b48bcf02f40bfa835a0d8e8200a11c9159409130483a36390d6806ee02d421600116610b80ac30ac7456322389106c084e103d06f24859235b808c406b6214d040146f121bc90d680d6e06b3836281b9e101e040f22389106c2b1e1b14101e08e1047245b323169159409db05138219c20da8d6e036401b880de406fc03800384816c48b6345fda17f90b400c8e02f40329820de0c7a45c382dec0be0907e0483a1248124e04704543a362d135c06b806d18997823922b2812260b4b047121b111b168d6b035c037281b4606e8080822b1d12ac154208e4906818b5040145b32373c20ae8a8f158f0a3205198a8782392316908fc07bc18f50cd3433006928239231690d9006e207090241d18f48a47052d0a878200a1ad8825410011ffc076c07b1880e8827240d11adc1ada080289db081a235b81b140da20822a217c10c6207a080288e2423824041132c841a0213081e820023a580ea0203a0c588aea056ba15b115c68c8605a98c678239231690d9006f2038003848120e8b6245b1a2fed0b4c0ca618f504004671219c919760660033d032fc131484c4449b880e8200a10c00864207a18f485a6120f040047ff81da01eb6203a1226241e08f4880e43392198065fc289c4cbc238d1ffc0f4603e3047a832e02fed16c68701435c0de682002238d19740ce2040723cbc1eac11ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21810 25905 == pos 7 ||| neg 8 ||| neg 38 ||| pos 43 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 107 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 7 ||| neg 8 ||| neg 38 ||| pos 43 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 107 ||| pos 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21810 25905 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 17 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 1 1 (by decide)), (sz.scStep1C 2 (by decide))⟩, ⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scStep1C 4 (by decide)), (sz.scIncC 4 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩, ⟨(sz.scIncC 7 3 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 8 3 (by decide)), ⟨(sz.scPropC 8 3 (by decide)), (sz.scIncC 8 4 (by decide))⟩⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 9 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩, ⟨(sz.scPropC 10 4 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scCapC 17 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 7 ||| neg 8 ||| neg 38 ||| pos 43 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 107 ||| pos 116)) (b7 : f 7 = false) (b8 : f 8 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) (b107 : f 107 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [14, 17, 77, 86, 169, 193, 201, 206, 215, 232] := by
    by_contra hno
    have : (pos 7 ||| neg 8 ||| neg 38 ||| pos 43 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 107 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b38 b43 b84 b96 b100 b103 b107 b116
