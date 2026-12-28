import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866109059)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))))) (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 114910844559501) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48929945329673)))) (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119309428007063)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 125906229469349)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160291368085293949090))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 103915460010125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105904807) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 91882494582086001678942224) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377215173) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (leaf 57729796874309) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631447) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 123709622395033)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364353055)))))) (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 123710025212113)) (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419363537) (.fork (leaf 132507057856721) (leaf 141303419314385))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (.fork (leaf 112434676543674628493180980) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238745) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4309253) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4227377) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4227389))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4325725)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 109962840309806) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89d0fbe480a618263fd09fe4c5b0c2df21ef9054f82a9c121e0b7911e4c58947b931e5b1e188356a6b93157b1ae0829a27393174506a14a72679c22e4898e4c75ac2ed6162b05958306c1a561dbb1564cf38442a132c984498284c19960d429664c332c168534c9866585b2c112615930f89877cc66913f498b9982acc11260b930f8982fcc66933c490b4048d2616f234709ea4c2fd43eed2d4985fa85fd43bbd254984498762a72931e9314a4c774c3e61314984498274a42930ab305c982fca5c93082d0b61823f43efa1dbd0bde8bd82449321890f994f1263f821665060a4d1263e261693044987a4c19961dcb19b04fe2617ea268897c4c224c19953789841685b0c79c208fd0fbe876f414da093d04f685a8c2cd20cfb18c4c58ac183521898549856ca7d133ce10534885446521268986b087e9a75130d611544c5eac69120b2b04c8825ac13a134898400876ac7113162b1444c28ac18813089845885a446e113f098fea87e942fc937098fff8ac247e620cfe9584cfcc45a113309864a82eac49621faa9684c23fc6a8239089284c27d412213909851582aac2dd617eb04dd829ec19f6290106b082eac2f561fab0435824ac16561f2b0655829ac12d60b5b05bd82b4413a222f1047e87df46de20801041685b0c14120b850b51824f414da0c9d044e8bbc63b820c409b78c5b0c18121de30b128598c2d4522f18b61827d441e208cd060485a8c2c4a1e050488483c610023f718620820b414121e8505c28561472e21dc1057282c746ae30a6d063e8e74272e3082d0b8e87ca262e3082d058e87b927ce3084b05564b9c63de60bf3044982e4c3e260ab30b4087f0458e317c90ed44d1c63ffe2f3104588cec411fe0cff1fd8ceec41ac12fb185dd83104195608aa9dd8c76ac4062323099d8c5b0c192a3f310ff8820241ac21dab05d587eac2c56092b0f95833ec3e760b5b0b5d8a4043b9a0bcd0b128798c6d4124b1849587cac3e7616bb0ec6877327e630bf517e84bcc63ffe303114808f4c411fe0cff1198cc8c41ac13d319560831c41ac217ab0fd582cac3e56096b0b5d82fd4706136318655823ac18e13a3198188a402546323a104004c8c63b5617ab1e18c58ac165609bb0b0d8a742706315d10bb885f3260633541067d480c6564229009fe8c284c16452fd184e88df465f42096a93e8c20b43efa1dd50bbe87db4163a0adc96e8c589414121e051a604e7463eda177c94e8cf38414d22d810b344fb467cc20aba9768c7f3410f21f111c4887a0c155a0b8b1cd087e2a59a308790be08c844142938d18fe68324c13261d9305498564c17260c8b0f858212c2e6a0aad0f4182ed25aa31dab0bd5895462c560b2b05158586c42a308010534824a4188136518af0823424ca317c11d28c7c443ea12a518fe68c844182a17c1061085a043e2616930ec98224c3d260b9306658772c109624e09dc8c7a4c2f152b918fe68272c3b9608930f498312c2f160aad051e85db263230b2b0695831027d2308010eb88310415a20a2b0b15859aa65231e290bc248a46105a1fa90ee082bb4163a0a6c9c48cfc4410e9289185b0825ac165617aa9f88c7f3419163111054982e74133a0b8b055648c463ffe2511046c82b642b1d25118fff8299c19b20d269888c222c1916089305498332c2b9633611508c284c1a8532118fe682b0c3de61df304498564c3b1609cb0b658cd84138638e097f0c250c2b2616ca93f0c2a4c15953be1860182ab257c31e550bf28302c152609f296f0c30347f42091492f0c22ec73c32a2106384a7861ac20bcd0fd58fb863e5616ba9770c2f346dc30abb0b5d82cac3e56096b0fd58ee8279c3082d0b2e85d7414d924e199b08e38614260d4305a187a0c7ec31ffd05564bd862d463761849e829b24ec30be30b124ed8654c2082c95b0c5af4164533618fe682b0c72c20b23057e85bf412853961860985a0c1a8531618495859ec18f93e618595825aa5cc3099d1b30c2e7415592661843185bb43e792a6186ae8317414d92261841683254174a34618f76833b411f938618b8a82c543dda089d05364fe863db62fa1859585eac1ac127a18eb889682774315d10eb882d8267430c7111d0c31042ed60b2b06954d68616561eda92d0c23c4156939a185498564c19161f0b0b9a85ed25d43089304d94da86101a1d8c9350c26ec3b76162b0595822ec64421dcc9650c7f042d0134a18495878ea4943177d0fbe87db43e7930a18b4088286155a3f218ec982e4c1095372184b485ba24e4316c318a08e4825643162b067d4cc862b0a0c7c9190c20a42d013d21841685b0c17ba17dd0bbe4e486192a1dab0b9d82d8411e21d8c9710c77443ffe0b1f0f3f87cc25443162b0eb54c8862d86176b0b7d8a1025843098d0b514d0862f9a08fd0fbe8a08614c61de30b51480863de609f3044982a4c2c160c0b0faa87e54117a20c09ee0c5f8c2c492dc18b2487ba26b830b2b0b0d4970611261ef29ce0c5b0c129a1e4d06388263411e216a305b08a20419f52ac19aa0875aa65830a630b5148b063b2616809e60c5a0417261d929a60c5b0c3ad60cfb063882d342d4520c1841e85df27e830b7b0655821ac1ac127418ee887f9c2d2e1f3099a0c7744194e0ba70f984b506137635418b15895063b560d609ca0c5a9410ca364098a0c58ac42830cfb0b514f9062daa0a950f6a4d9063ba21fcd1e2087cc410fe157f05564f1063f9a161f0f8f82ab248830bf51c20c5934179928418b518263418e120418ee88277c3dde1f309bc0c77442bde163f0f984ae06105a0b5d052e829b27b031fd5040a4b60610020a2b04dd83104105a0b2906b0829b410d609ed065582dec11f92a818400820b412520d290620829b411560cab05dd4a2062c561daa9840c2d6c41031f2b0fd5835825e031dd10fff82c7c2ebe1e7f1980c5a043e6216931680c7a4c3ba535018ee88307c2f7e1f309480c5b0c3ffe2201047f833fc2dfe0a1f0fdf8584c122616a29100c5b0c3ffe1e13068985c4c2ffe171f04bf827fc2d45) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25c1050a4cd5643521ef3100a877ca5aab2b810eef8f9542efa295585bd832ac10d609609f2ac7f34105a083d0fb6829b42fda0b1d1c4a8300474ca319506a282d14672a0aad0601825242d4a0b430bb682b2c15260a4a99cac762c2f1608930f498234c3ba61f5105888d402632b1fcd1df2876a412920cc105568762c2f1608930f498234c3ba61f510f048d402712b33150fea824fc192a09610ed5858ac13b60bdb044a87752662b1fcd187285a043e261d93044982e4c3de6084b15ec484563f9a08290be482ab4105e1d8b043e8224c127e1ef313f24b0563cb20c491f7282ea42e660cb3100ac224c2b2609d30b698e6924fcb1fd510d44ef9617521fcd0b9987ccc11260a930ec58292c155a0c030b5285db243cb0905058c4fb963bf21e5906248b5924dcb082d047e831a413da1dc89172c5f04184216809672c5b0c55d224e58fde85a8a71cb386104164a3962ef23fb09872c2f843d4a16150f79877cc1126159315b2c274c2da635011eb2c782411a12d6585d485ccc3e660893054987c4c18e609730b4082f844ccb16d90bec4e9962e660cb304498564c3e2609d30b698969248cb0ac30efc8796418920ba90b9987ccc11260a9306398272c12e616d905918200c3fb135a584c2855ba4b4b16811cd2cd404534b0b110f0487d42434b082d0fbe85df43fc61f6d0ec1829b2554b25410b15828ac694a0a110b5f4d29610020c4106b085eac1656096b04c885b425e4b0ac30b61857e4160a09050b5187d3c1ac61e59062482ea42e661f33044982a4c13960b530ad9825cc164608030b1e828e417d20a410ff04d0962cf2156e9212c8fe42d853825840085b0c192a3e45067082b842dc20bb10bd887e5c19621de71382859e42bb21ed11bfc859ac3cd6096b0654858ac12560b2b048d82e6c19f615ab05f587c6c2f560d5b055d855ec179a17cd12a2823142fc616850b5182da412c20a630ed08786441b215c892a2c5b0c1572162504f1885163cc616a29f22c20042d8635851dc28ce142df21ef90437859e42c4a1e5b06ad858ac16560a2b04b5827443d220c409bc2c59e43ef23dd89dc2c5b0c1a1a373899c2c9ae46e0a0cc50b3c8c6626b0b16c3064a855e465320bcd0be682c34510a0ab10f918a01412b60d5b049582cac3e76096b0ec6858442ba128859b828ca642f9a3f0584788a2447061370595608ffe24e0b08010b618338415c216e105d885ec43f2e15e70abc87b442cd61e6b04b5858ac12560b2b067d8766c15760bcd0be68ade42d861e630631834e2500b16c30b7c87be42c493ff991a48c22418e137f984008338415ce0b791be88574247f3166b04b5858ac16560cfb055d855ec68420bcc90fcce2243cb53ef9841687d6c2c761e7b0bbd88be47b721eb4917cc20b4192a34610ed24d3e6105a0c950be6832ec125608db0f1d85ad4156a15ed0ed24ede64b720ac295bcc79342d453379935c8319c60f21e4d1cbc87a343b4d39798b6185f3411760cbb0b5d858ac12561f2b04dd833ec2b560aeb0efd875ec2d461da705088b6e415e13079840082f3411760abb0b1582cac1456096b0ed38284451713db9946c87c0a5b730c951f1c856824b73173306598224c2b2609cb0b658bae6164636b9860982d0a4d73329905e685f34131a1e8d1fa08e4847a42162b0eb58e702517316d1185cc2644188120b98fff8ece414cd2f398f468dce6653217cc939cc20342b7d3b3985fa8ca643ffe17cd0f46856fa5a730bcd045d858ac3ad616eb0504831c242732a21045d4f8e6105a0b3d04b185df411fa08ed191cc347414d922398efc8796418920ba90b9987ccc11260a930b59856cc5fb309690f744df662c2a21a90f5285a0257b3161519ecc5a94155923d984a6831c27bb316c30fff8c66413f20a1f068f85c7c153e1f23045182a9c17ea22d89d6ccbec457012ad9858a8d6842f5522d996ac835843b56162b05158e36613223d58946cc5bb461b308ed047e48366105a0d3d047e82bb43c3127598f608b7a42e652b59845d8cd662c56235985158f5661882080096acc2004192a0d610ed582eac2f561fab0435858ac12560b2b0f95832ac14560aab0bf58326c127609bb053d87dec3e76096b0b5d82dec2da217cd122087634116a0c411674876643f320bbd0ae087e0c3ae931998fff89a6413fe0c671b4ccfd047a4126999c4c85bfc79321e66994cc82042d752299968085e2a79330bf51df48ab0446d1249984a682822713327e91a8c87e9a613308090638482662d86176b047582cac19561dbb04fd8ae04658208fc9e8cc7b6c57023c689a8cce86417ea2619063882534179a08bb170cc58ac6c3316eb050449866783216c29d0cc3344543316c30b48831c478331d6b0475858ac195608bb04fd82f342f9a1e4d0b5185a343b4d27e995f489da277d336e91a344afa61002169104c88ce827bd3169106384b7a611260c529af4c7994155925e9844987c4a73d317330f998224c152616b30ad98dc826dd3080914f049ba63e623ae998a485cca55d3082d0fbe823f4177a37609674c20b441d21f7d063e83274113a1dc09074c20b472e21dc10b728d5c24ed32b690ab74eda61ad21d9895b4c2fd45ad223698638825347a512d698b61875ac11d6162b0655831ac2cd608bb04fd85b44179a17cd0f268244444d3168d0b514f1a6162a2c6984728310268d32ac10638491a615261f929c34c7c4c659223a89834c20b462e230290f724bea65d5221a911d48eea62d022ba98f52828842c2923a9856187c4c2d2608930f498332c3b963ca898d4c304c164521a98fe08faa618ca0a149754c2b0c3de61df304498564c139616cb1e54c2c8c18260d429a54c2cac3b7524a98fbe823f451530b3d069e85a8c2b7a0a6c9794cb504570137298b15822ea4e5308011d94c2f3456533889045d4cca62d1a34c09194c35347a530d610504876ac2c5616ea9c94c5b0c7e8234c106b0823f414c61fab1f7085f3274530cbb055d85aec12560b2b0f958236c3db61d7b113085c526053) (ReplayFast.packedGroup 6 0x162b16214b08e2d861d6b048d833ec18e216a30b4883414167a09d10f35825ac12560b2b05f587c6c1ab634830b124970e2d861ea10482828442ba2166b0f35858ac12560cfb057582bc42b1a16a29e61c20b42d5a0d3d1ba187a84618528c38b358574261872a890b304830e3e36092b0f35857426e87082d0b618ee0c15da2c430b15875ac12360cfb063885a8c2d220d0504e8879ac12d6092b059587c6c1ab61e190b128561416d12c438b61859ac3cb6204306828c80a6087363104fd4810e2c4a3f8384e887fc413222a3106384ee0e4706162b0b358e40a470716c30eb5829ec19f60c710b518cfb42d220d050b1a8274412d60b2b06ad855ec2c4a332105be4f20e122215d09641c3244188134838ac282da42b921e189441c7f343bf21e5906248feb4447239e90559832842f2a0b93140182fcc155a08651ec04e40e10023a03063885dac16560d2b1a128c2e413a13a038b488d09413a132038b51827ec195608eb1a01c31c44807169104e84e00e4bd216809401c762c1096089305c987bcc3b263d81063285a0257fb08cd0ff14cff62c560c9a91fec2bd43fad3dfd8466828225bfb31ed0feb82224703a17d50b1a834d4127e1ddf190e8feb43e9e231d1b3687bcc13e61df3044982a4c2b2609d306398762c1396082b0fc9825cc149616cb196e888f4105e3f3d0f908d09460fa162b1c3e820043d8a290104be82bec2df6092b059582a6c1a56156f042c85ca41881387d97de8caf47779307d8400828ac3ad622bc97dec796c2c4a16850ab74eef6100216c30462834142fd216a3057d85bec12560b2b054d834ac3b320c4105e482d042b521e490b404caf66c7a0ac2915ec31c4188216f105a08d4042d021e490f5285f841a813f3d991e82b0c2d86383d046283414543a162b064d833ec2d460d630fde8216416460bc90ed482d145479363d86b182c8c747b0a13151ec200c1685323d9d0e8d0f2447b165905d4879245ce1343d84dd833ec4539383d9fee87c6c12560bab0b304ff761632084905d4856a42cb2164505e4820bc543a162b0eb58326c13760c710b78856146a020859195a884542d0217e113324cb763ba20a710f50824143e621fcd056185b0c6c3a345d122e822f42cfa32b50556890d4105e1fbd0b30876ac1756162b0495833ec3e3616a3058c87a8c10920b2305d4856a43f1a0a8505a2858742dc5345d9d0e826ea48bb205d05bd832ac10d61660902ec9874453a0b7d0ab7859e45d3a162b048d8598417561fab049587cac3e360b5b068c858942d0a0b68974ec20b43bd6171b058c82bb42b91329d85958356a453b1fcd041682b0c2d86083d069e82cf414da16a30bf68358c155a0b2304a485a941406176c918ec7f343e261d93044982e4c3de6084b188ec5854142a16a5043282ab26c3b2901130ec33ec743b162b150ec76ac2cc1321d8b9982acc11260b930f8982fcc6cd9381d93f68a076554a301d84fa85afa403b1da104b04ffb63d4a161497f6c27ec195608ea93f6cd50467d93bed8b1e83214164533ed8eb5833ec7ff229010662859e44d3139ed8b2c8b1c253db0a8305914c7b63f9a3d0d1bd682fe43bc2090904688234c19a616d3044982a4c2b261f1306398762c12e60cb30ef98feb43e9e366d11368fbd42d020b4110368cad4155a17ed121a820bc10fa3d8d049f89f943bbd366d8bea858d41a6a093f1bec8777a44db2c6d1f7a85a0258db1fcd05a0881b4705a0aad04a48999240db2fb104004feb63cb20c4905d44deb610021fcd160a8bb5471ea1f4f1b268c534479a0b4106008fab4155a2fb11c164fab63f9a0ac30fff82524175215a906a2821142c8a1f41066085b043ea208d3066982b4c2da60893054987a4c2b2609d30419831cc1396165304b98302c2d160d0b0ef98d4042fe216d90b5087f643cda156d05018305416460a8d0fc6820d43ca9382d8400820b42fda0a6d069e8e22410021e7b0bbe8af36520231910b7d48f363f9a082d1fa682ab42fda3ef50b4085a4c3d261dd31a8085bc418e21d6b0bb5823ac2c560b2b0655879ec3b7609fb05368a4041a7a177c9fa6c252417520b450b228300c16860ccb05658224c15261f1304b985a0417c20a3898a6c7f34549a0aad1fc68cad26c9b1dd10bc5889d46ee92a4d8bf6890d47dea082f043e824fc551a0b4110268aad43bbd204d9ec68fe3613761dbb0b1582cac3b56176b0638834241ac13d8d8400820b414da2b81069e8310414560d2b0b1582cac3cf616fb1480823f2551b37350b408777c2d261e930ee98d4042de20c710eb585dac11d6162b0595832ac3cf61dbb04fd8ae046b693d0d8fe6820b414e21709160a87d3c3d422ed51e6a8c3544b6a1ddf15c0885d46eea38f5195a82ab42fda0a6d069e8fbd42d021f130b498224c3d2608d306658774c6a021e0904688c7d4102621f50ad4858741a8531f59fa0823f243eb0bd905a14fbd63c920be105d4835142c8a08d104698334c79eb08930549831cc12e626649c7ac5ccc19663a6504498564c17c22b649bbac762c2f16084b044987a4c172608d30ee98764c6a0216810f0482f8411a121758ee887f3418023a65195a8d1d4155a178b113acce543d261e0914a44d1d6105a17ed0414890d414da15a90417834f4109221e50b8d87c6c2c56092b067d825ec6b6b29011672496d6516a0c011d328cad4422a1da90b2c820bc10fa093f155ac7f5466a932b58416859b412920a6d05d482ef42cb2082e945ac20b453aa37350536859b450693735931a8224c3e2609d30b408d40417c230e50f0487f5411a2093f0b69821f42b26082f0659890d24c6b17330f79890d4105e087d049f87f54686b0865050a490d62cb21fc90ed44a0d63f9a3315055687f543b16084b049f8224c1726087d0b998764c105e16810b2c87924175129d58bf6876f4662a1fd5049f4bb562faa1635069a824fc3bbe335518728bd5279ab24d514808835419f524d5986a8b55452aa1f7c986ac26ec41ab162b0ed5825825eab33150b40821943e26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d0fef48d6e2d860d0d0586877326ab71fff04ff823742fbd295b8fff82cd4126a1fde9f2dc7ffc19fe08dd0eef4996e3ba20ac304e98272c10561f31059182a0c3f1a0cbd19cd4a16e105a16c3042485ea454360bdd1e8d855f457372d411e704ce6e182616e291cdc26cc19960be904a28350a4b370d330fd9830a43d31319b8ee882b0c2c1a090d064b82f5c14aa080b178d8302a45371dd10561833e415f20be706278335c3bd209b30ad98bc6e11260a930f89827cc4e652b1b840582a2c46370a8d0f2a4f46e1002082d1f0d858ac14560aab04dd89dca42372d4105364f86e192a1dab043d859841832173c950dc2004105a1fff1375858ac14560aab04dd833ec520225eb06208cfac13fe0a6d058e88dca57d71f9105b74cfae105a16c31e7082cd42fba36ea92f5c7ffc11fe3ce1067f4c7ae3ffe167f1e70825fa5dd7094d05e64dbae7e82177c9375c7ffc13561dab0b35877ac18361e5b0fad858ec117617bb0f3d85dec2bf6336b04ff823fc2e260b351e904cdae3ffe26cb04d8856c411623c6b1635833fc79c21dbb059585bec5202226b1d35c7a142add2a6b84e88942415a1226b9f658589278d70ac91a894b1ae4e562fab176582d84166a306b8fff85bd42b7d3fab95a98bfca5f57082d19558a6ac2df60b2b0edd829b4163a39ab0b1287b341ac139ab8ff88c0aa535716c3148085894170a16a306b085b3412c616f504414caae105a16c30589879742e861625053682e143b760d61059585b342df6224a9395c20b42d861fff1f658af2c2c4a0b850ff8830241ac215cd059a824d464561e5d0536876ec165616fb1c154c8ae105a16c30fff83374163a302b1c15c5a8c2d1a15be9815c200415f616fb049582cac2d560d2b17784af2e10022901057d85bec12560b2b0b55834ac3b760c41179188a427d9716611765c32543fd21da09365c7ffc6ae60bff0ae38215c13ee0b1f0b8f85d7c3cfe097f0f7f833fc59e60a7112a587f7c64961f750fff82bd4146e33b30adf4d52e182215d092a5c20b4126a095d05b0829b411e21dbb059585bec520215f50be64c92e13ca3c4a9125c258c2d453c4b841687ffc10860cdd0bf683474163a238b05dc821e4175e0b6f051b830442b220ad091c5c7ffc73160a3705fa8962e7a6615d09cc5c32543b4a3e8b0bea835827d1708010fff832546e160b4110f9831042e7e1e2b0695828d412560b2b0bed8776c112a164d04ea4bc2e160609629b85c7f344816260b055685a942cc21fff0eb887a8411e20acf0adf8b82c2ffa16f504da4b82e16860a1316054982e3b16084b044982e4c3de61d9313994b02e15862b91175c4902e199616cb04498564c3e261df313994bfce3f9a32111f8489ccc2d4a20a099f9c2dd42eea16f50f9a4b7ce52020acd0f6682bec12560d3b05ba487ce18ca17c1050a87bcc3be608930ac98274c2da629a517104b3ce1002082d063882dac2ed6092b059585aac1a561dbb13b9c29b4163a2b7391b98310266e71dcb059148dce3b821f9116b9c7ffc16dd35738b618f3842b761dbb05dd824ac16560cab054d85e6c2cb6176b068d85bec1156290114028becc18e20d0d058687efc166a1dcc97d9c5ac4776627b38f508598277670d6916d98598267670a110ae848ece70d22ea913994b6ce100216c30fb8823c418821dc90b128f2cc2efa2cb3059a8578c2d460963058185afa79671e7d06b04b2ce2efa0b350bcc85b0c6b4a16a30bc28258c2c721f910b5c49cce2d0222e51ff64acce3d420d189999c79ec72a6157a9e99c75c42cc12d338aec8c0cc79c209bb0add876ec1776162b049582cac19561dab042d8796c3dd6176b04558589474a631a30b304a0ce5502156e9819cfb4c63a6156f16a88cf4c2c4a1e5b12a88356a67a7080118a9829a412520c410515858ac10b63a5298e9c5b241a7a32529f69c20b44b2635530b128a34c2b7a0a6d04dd858ac3b560c1b0b3487fa42cc128d399a9859a42c360b2b0bd5855ec16fa0a190b304ad4e3f4a2cd099a9cf64c1032162b0f3d82df26aa71e5b06ad8e54e2c562b9294a9c564c2da53153850d8586c12560b2b062d85eac74a717050fb88598264a71669060d8286c2c36162b049582cac1456091b0f8d855ec16fa1fbd05b48be8c12312b9385958586c65260a689ec9c206416fa32931ae44964e7126166905348fa4c2c5632929f49c77ac3b912e938495856ea6d27082d064a8f84a752715ab0bd58d44a652708010416828ac13760c410594829b27127082d064a8306c1436161b0b15824ac165609bb063d855ec44252313850282b24722616249a89c32544a271da10b304e44e1ab60b2b0b0d859a242270d4505f44f84e145608ab0b15832ac10f61e7b05dd8884e3e7a0a6d0ade82df268271d8b0bc58212c11261e9305c9826cc3de61eb30ec987f9418ca168106508f78e17d21de9052c825a24bc709c106204e78e3cb2164905d44c78e3b163ae304498234a5dc709af0edc8e38a4dc70a2116504eb8e6c9a09090ef08234245c717350fda4f38e2ba209d105088b20c18e138e396fe826ba51c731ed04d74c38e105a0c9504ed82f6c1376089504ea8ad8e19ca0a6c99b1c5894653a27229eb1c5a842ca92d638f8985a4c3b2608930f4982e4c18961dcb04258d0f26cc7231d0b404998e1656176a9d31c5b0c170a17e30638884e417992c638f2d85d6c2c560cab1a6087aec179920638fea85d927f47169105044be8e3ad616eb18d149e8e3ad60bfb15fe831c267471e930b4948e8e3ffe1f130b058352c2d0209bd063285b52634708010f50831c4188208cd05c88282275473623185187a84494522a3844d8356c1a3228a30b124928e15ea30c30feb4a28e3b0a0b689851ccc8c47f920a39791828227e47162b04dd4bc8e1002372385c8831024e471dbb047d8ed84118533239a91858ac3ad616eb12914d48e2cd631229291c31c4170a29238b488f7f262472be904e84848e1656176b1ef44b88e590608009b11c2bd43fae16bf1e618970c5846) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c91ef182c9c140a16250f2d8356c2c560b2b0515826ec2c362ac89f67c993c3de60bf3044982e4c3e260ab304a682fd42d22323b0b35825ac2c560b2b067d8356c157615cd045387a14429e0c59128882d643eb226e30b9382c9c17520a4917384853e2d8626570b1282e0c4289264f8400820b4451e23110693825342d22323b0b35855ac2c561f2b0515820ec127609bb053d8786c79c20a690b348863c14da09ed06208839c3c5215c113134863e105a169d054e8cfca6d1f094d05fa85a4413a23ed105e648a3e10021dd10fe6832a443522ba90b4087c4c2d261d931c348224c3d260b930641826cc3ba61eb3042587cc4114e1e8505488c8ec2cd626570b1582d643eb217eb05cd820ec12760b270f5c87fe415423de30b2482ab42fda08a90ae08253467e527f7859a82b64466230891e3b8cbdc129a08d70f4285e4450ee1dd698fbc2ea41a920aac9f7bc5b0c192a158506b082eac7ff61faa997bc774470f61621118e882dc3de609f30ef982fcc11260a930ac982e4c2ea609d30b198302c2da60ab30f98824243ea208d10448857843bc209710b38833043caa1da90ad485a9444ef1e5906644f1de129a160f0f4285e44111e28778b7a8b4e260ef1ea50610858527f6f1dd10fe682b0c516e1f13064985a4c70d20893054987a4c146609b30be58232c3ba61eb30ee58260c3e620b23061687fe415420c8d050987e8c7bc638b7840182322516f22e51f5485a02416f21a913994fcde3f72087911888f4dc166a33b1119885d5a466f354111ac4f4de114e0d270b1382a446476166b0ab5858ac3e560a2b04dd8786c55913a37841e88f5c158a158505c287a14114e2437841682cd41ac21dab0435858ac19560a7b05bd823f42efa0d1d063e48f5e5b0e38d7062c8944416b21f590fdc8a15c2e4e0b2718f38f35c2c4e323b0b35858ac2dd624989e6bc58845c2e231d12c38b9c271af1fcd05618e65c1a4e1fb918f38a15c5f520c8304538995c64763a970b13828f43cb21621170b88c743de6258704498e81c75cd26578b35825ac2c560b2b0b7587a6c17360d5b055c8b7443db128578fe682b0c187a15a3050982d0c199616cb04498564c3e261d8b0ef989b8c686a0aac9ccbcd79c2ed23fe71d4b821e4114e162705488c8ea752f0ac318f38c8ec2c4e37170ad18284c168616cb12058564c18ca17c10ef9828526e2f1fcd056187ffc5c2e1ef304f9877cc11260a930ac98272c129616cb05918805c3c792e179d0b831942f820a149d0bc7f341586240b139985a4c463a1e9306108772c65ce0b23100bc79b46d713fe78b35855ac2c561f2b04dd8786c79c21669053485b24652535e797638ec9c66ce21e718f3c5e44114d21e78453858a46d4d2ee78f798224c3b163ae784e58a7b4155932e78fe682b0c2d02260b11d985a4c155a1e9305418cdca41cf166b04b5858ac165609bb0abd8f38416f933678400879f43f7a39a71a33831024acf16c30b14829a41836161b0b1582cac3d360b9b067d8356c117216a30b12878143db134678b61828ac3c560d2b0b15824ac16561e5b045d87bac2df616250b518798c493208090ae68969e2dea1da69cd3c78a414d20c1b0b158246c19363b689b53c2004794e0c410f158216412560a9a9e53c216419360a9b0b4d858ac12560b2b060d878ac2b761eab114888542764f29271e70856ec1776092b065587bac1156392790e382002524f3c270b158e71a424f082d0b6187b8c3e3a0c7c9313c20b4444e0c7d0f8e8cfca444f3dfb0b614f09e105a0c1b042d8796c3cf6166905348589416fa0c9d0453820042d862a81049487b24188217050f1585c8c62c139c78400828ac2dd621c784a68dc8c14112ec784008851c7e8e162b051585bac13763ce1047e855ec1656161b053483104138224989fa3c5b0c192a173b045d879ec2efa08fd1e70859742b76092b0b3d831f42e460b4d123d4851e548e162b0f3d823f479c2094d1c234a91e10020a2b048d8326c1ad230bb0ecc4911e71121e7a9c23c5b0c13761dbb0b1582cac3cb608bb0f3d85bec2c4a1dcd0bbe8798c49c92d87859a82b64430d25878600829244e66214905d44861e2d86370706b0876ac3f56086b0b1587cac19560cfb05ad85aec16f616250bbe87ef42d461e6304a6877326e0f31f518038d50414f616c306b087eac10d61f2b065585aec16f6177d063e8778c2e460bcd0b7a8cc22740f1d8b04258224c17261ef30ec985a0443520c6510ed85d5a600f082d068e8dbaa7ff7092b0f9587cec16b616bb15fdc58943b9a2c3b05e64f7ee3dc633f296fdc580c168535fb8fff8e7ea4bf7260b05564e7ee13fe0cff14ed824d41086082d1a7d858ac14560aab04dd829b4163a171d111d4d3ee105a0c1b0bdd87ea42e3a0cdc907dc34146a253f7b8b6185a8c69821fe293bdcf9ec57353b7b856182d0c19960acb044982a4c13961fcb0fd182c8a52f70a1316644c5ee3f7e0b3511ed4f9ee105a16c305ee823fc166a171316a08cfaa44f716c3064a8598c3e79347b8abe892ea48f72bdb05e64e1ee3f4a32111fd5828543d06386911724deee57c21e5506328e00c101533bb8fe682ab411921d8b0449828ca4b77082d146d8279478762d3b04dd858ac183617bb0fd485c74457532bb985d8200245770843066e82cd411fe2832925dc5984100220bb185dc78a4188120bb864a82da43b4216c30f0c828141a0a08c504d78b4cc2d452d3b841687ffc4bd60b3504ff829b4163a171d0fd48306c2c560a2b0555888ea64770bf504e8488ee56e608009e1dca0ec68752c3b8f318cf6a68772d4112f5490ee45ca3ea913994a0ee105a16c30fff8b50453b60bdd04ff85c4c67d52bdb8ee68cf6e2dea1d8c91edc7ffc12fe31eb0b89826ec6e52235a94edc20b459b6211a90edc8b9414293edb852c87a625db71fd5043289b6e2c16098b0b2585b54123a1e8306264b36e105a171d126dc7ea471b72fa10b0d4a36e7cb6295b1aad8b5046eb52f5b8ffe82d0a6eb7082d0fff829b479c2) (ReplayFast.packedGroup 6 0x157905bc8f762e7430a93066954e8643f20800b1d0c7c542ca943a196af87f32fb431d8b05565768614f20979069753686158651a11b8b8284c2b460b42bcd0c5b2c481615930600877cc516d51a18fe682b0c147a163d170b8bb9c5d514ea1983b8fedaed431fff2550827fc18ce1713059a82b646d314aa1a6a0856e4178a1fc5066294c84d6427f212c5099b048e420a7916b982cd4114d58a18fff98284166a0a370b3c82dbac14316272050c59e4114d7f218fff9dc8414ce0c350ad35dc863ffe0b35051a85cfa8e431fff069382cd42b1d6b218fff879fc166a0ba6a990c25343ba20ac30fff91b04e8421e0d0486879fc3f860ba70b1f87f54eb820c8f30909ab0417ad61218fff85884463a20b70f79877cc17e608930ac982e4c3ca6160b0ec58352c2da60ab3148f8fdbc3f4208d5056a8219413797421b5e093f0480420a7924108229ab04308930ffe8a5ea90431fff3ae082dbaa0430bcd0b7a879ba80430d271e948dba4df8316f5044753f06100266c10ad3835847a521dab05c88e222d78343c106549ab04b58232992ae050f063ffe4ec105bc828dc2c4e75c1b4e091702ab830bcd32e0c5bd43bad45c1b28085bd46dd22d38b4e0c35843b56086b0b15832ac13760cfb05bd8f384ad814ec1b56085d5aed831fd51c3d55b0659ca1f7cb360c7f547cbd46c193ff92b02f5832f8904e956b062c4e6ac18abc8de12958308a70bc88969c5a7162c1864a821f4141216eb0f75857ac2c56092b0f9585eec3cf615db0fed99d0291830c95045d82aec2d76162b059587cac13b60bdb0fdd875ecce83089513e851d06146617330664856a2d6831fff05338349cba82634192d382f3286830d4112348334aba8308bb26c085aea9a831fff18ff99a0414ce15a70b8983534186a6b81056282d6419b272410b159fa02bc831fcd0f898764c11260b930b998212c486a5a419cf182ab2d48316a30bde8fdeae48308bb262082f32c48315930659509063f9a1f130ec58d7a42d014c41864a8229c2f220a090f75827ac2bd6092b059587cac2bb6081b0fcd87f6c112a15d505728339418ea6781845487ae28f0326e30b4087a9418296b81acc087a14114d7381844a94e062baa0ae5062050e06105a1f7d0bbe87db444f54d818b1587cac13760cfb0ebd8a722f30334a90b7d566062d860c953f40858aca3031e5b0b9d822ec57f57e81851585bac114e080114ff83102ad03087d05ea59a06b8021713059a82b64129a41012a809c2043d0a166ea140c5e445a717c818b328e7b478921733065985a941126159317688262c2d96396105265c2068102162b3040c22ecce0140818b75828242dea36e8b780c5a0410c20c9305498254ace0316f505e651c063f9a7d010b529cc045abe1680b980c599473da17c90f8889d62fa031fcd1fa48f124486a39e31850554067dee65018b61835843f5633090f9585c8c2d7624370531877328203080116a0835844ffe1dab04358eec43fe2162b0655828ac155616eb0bf5829ec19f60b7b1fb88b922b8031fff0b9f828d41a9a44013200c309474614401864a890fc4ffe17591fff858ac13561dab0ed0879827fff1fff0b758f2fc141127ff864a8358446521dab1b74858ac13b60bdb044a829d42ba929ff8ec88282263ff1fff04aa87f5442be1e7f05338a3fc3d8a2901057d85bec12560b2b0f75834ac724d28ff98358d5fa61ff1669053487b2455012f7f867d85bec2c560b2b060d834ac42a1237f8b128f5fe2c561e5a96bfc2fd4146d357f9b9f8253442fd397f8416823b43eda096290bfcb2fc487e267e973fca16c6bf5367f942d896ea4cff16c30fff8c2fc146e3e5f0ac788afc6c32162b04d5876ac18361e5b045d858942b9a1e630b6187ffc141216610f75827ac5d96092b059587ea418760afb056d82cec2d460b6f049482e0c62e233f2915fc7ffc797f179105b74b2fe3ffe0ac511888f97c146e30bf979f858ac2cd62402979fc5bac7f45373f8fff8e4fc158a23111f2f828dc7a7f24030b35825342d222e189c9fc25343ffe283f121f8d0fc16560d2b04b58586c48060a371f2f8563c42a20b6e9a1fc9e7c2d85243f8fff87a1416dd283f841685b0c3ffe34df0ff882e142d460cfb057d85bec2c56092b0595826ac3b56166b060d834ec14761dbb1201828dc7cbe158f0b34829a4431e3513166fc5b2414d934df8fff88d7c2c5609ab0ed5859ac18361e5b0b128900c146e3e5f14af8563a46bf0a2b0b758828a5abf1d931c3482e4c3d063e7094afcfb2c2cd1315f9135859a242bf17131a0f4f97e3ba216210bdc88c74416e1ef304f9877cc17e6089305498564c172609d30b198302c2da60ab31d8f87cc24f3f0d5b055d858943cc615cc91cfc2004105a16ad04f68310416fa1e2904e0831f4170a0a08974fc2004105a16c305a683024698216250b3182df4193a30bb063e4e27e1926099305498564c19161f0b11714dc7e11762551055d4ec7e12121f510468857843bc209710b3885a041982261e948fc7f3473da24350b2c8c7dc2d01361f8f8885a024c3f1fcd0ed4856a43cb20cc90b52825b43ca9341f8ee882b0c72de160d0f0682434174e0b35056c8cdbc17ae087911b787bcc13e61df305f98224c1526159305c987c4c2c160c0b0b6982acc45ca0d611dd88323c7ede16810f52821542c820a4105d4883be1a8a08d09fb7c319411aa376f8fa085d043b520d450fa84cdbe68e2308891b7cc1dc516e231d0b1088cc4191d396f8ee887f34746e3f3713fb8fb3c2c4e387b197b88c441a4e2d2f183b8a2dc3e260c930b498764c463a3869044982a4c3d260b930be08234c146609b30fa98774c3d66084b0f9882424114e08910f4282d4413c21de104b8879c42ce21f271bdd85a94155a08c9197382a0c7bc60a131dbd82c9c2ffa0ac9050287ce4665f16250ecd824ac12b52d2f8ee887bcc13e61df3044982a4c2b261f1304e985acc2c6615b30b6988b943e6209090453823443d0a15e10ef0825c43ce216710f938deec2d4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e49994c9a8c2dc936a4923a8539263ffe1da71c12856facc931fcd060a8fd2414ca5a40b524d17c42e661f3306598224c152615930f898274c2e9616d30b4082d04d3127071302485bd4909309770bf782afcff1160498b7a82e7a80930bf506b35fe263ba229a50f98829c412121f51046882b043bc20c150b5294e24e71316f5044b54e26192a76a10638875ac2c56173b045d859342dea1dcd0ec687a8c2c063b78b4c4c77443f9a5e0914d287cc414e209090fa8823441a220ac104f087784182a0aa50b5282ab42fda79092944c2004105a164d05e6822ec197616bb0f5d858ac12561f2b0655875ac127609bb067d878ec3af6175b3a8497424ae121f250652825d2ae1347093384dda8418e147098400820b43ffe1ee10fcb8315c112e1eb50536823b45c915d098b978a0149a130c7904375d4262d860d0d0b8682ad4157d7909849385934179a0cbb0b5d824ac3e5615ab0fd59cfc2bc130801041687ffc2c9a0bcd045d832ec157616bb0b15824ac16561f2b051582e6c17b61d9b063d87eec3af653f12ef88762417121f890f7b857dc2b5a0bad05ab9efc415ba7251047e87adc156e4fa1113d859e412717bf18fbc87adc2b2215830b5c5cfc6192a201ca9f8c2004105a1f25045285752bbe3080128f8831029be31fff04bf8e0942f4d65f19db08b9228be31fcd1cf1876a4155a082938f8d49442d0151f1a0588289ac3e31fff05db85bbc2e3e0aa71c1282b5aede31fcd0f7982fcc11260b930f898762c156626e32d8854bc63b520cc10fa89f3c63c1260f0ae78c20447ac96cf18ee8903c42e660cb304498564c3e2609d30b6985a04ecc226513078c24243e6140f18ee887f3473c61da90556820a414ca161d121a85a04182a1f130b49856543b2a08930f498e27c13661dd30f5985c4412d21f3122b8c7fe42bd179718ec58212c11260b930b998764c4dc61681052482ea2bce31fcd0b1085854142a16a521208224c2e661da90f0e85b044bf572718fea902442c420a21137187c4c19261d93044982a4c17261ef305458232c109650713838c2fd4cb815071a3d8986c411ce0bb70bbb87bdc124e0b572bd8d0ec4cf6316790f5b51ec63c2e16ef062f82d7c3d4e1ed729d8d0ec42cf20c6ea1d8cda3cfb6345b10b15875ac18e22ee11ce08db842f9945b1864a826ac3b56166b045d82d8470621da0b0d8c7ffc9d627eb18f3f82e9c704a0bd6a758dd2c4144e0aa70bd3982842c4e368f04538769c2b2209d10b35825ac2c560b2b0eb582aecf3a174b18fff902c4b162097f1c1285f5ab1631fff385885c7cc16170b19c1282b5cc16315b53798502c63ffe0c571c128359ade631fff16a096cc4146e0b6f0ac8859e45fa15b319c12830dc70d21dd73518822ec197616bb0b15824ac3e561d6b0f1d831ec3f561d7b05b0944c42de208b12550544c63f9a082d3018831c4154a16a50f46875c4155a09b50bf693e8461b20a6cb518c2f343c9a4dd0b918c5b0c11760cbb0b5d87aec2c56092b0f95832ac3ad60cfb063d875ec2eb60c710b519bb842c0a2760b018c7f34158617e5043282ab413060a3d06b187b0c9ba208bb0b5d858ac3e561d6b0fd5831c416c20a710f9082a346f754dd18b6182f342f9a168d22488e702f3a317cd2ce8c7a3418e169d18ee887f343ffe485123a88793c2e6e0a870fa782c9c159e1ecf04a782a2415b217130fea88c74c6221ef30ef982fcc1126159305c9824cc2c161d8b0b6982acc523e74113360878243ea208d10588877c413e216810f20856a414521e1d33a8c30742da947518fff87964812209470b8b859dc2b3e08bf0f1f877bc127e0b3f0ad385cfc15120ad90b8993e44138a08c5314885b0ce4a20caf0b0287814fdc21d6b0475858ac1956087b0f3d827ecddc216a30ef199e82e4a358110561549463f9a1f130ec98e1a411260b930b998212c73c61da92228c58741559785186508292473d20ba8a428d01443cb240913f90824fa80a31fff0fa782c9c166a0acea7c8c774415861fff35c88793c2e6e0a873e885ae463ffe1e5920488251c2e2e16770acf822fc3c7e1def049f82cfc2b4e173f34c8987842bad69918b3795044c52266910ee785a142c4a1e5b0b158246c19360d6929b059a46ccc25e4130b09e244147e40110b7a82d0485216291845899a0285232b593e48c2f342f9a1e4d0b6187a342d1a7ee12248cbfb42d4578918ee88c844ecc279e13e4087cc4a3c26f00a048c7f343faa231d318887bcc17e6089305c98762c15665b119cf1876a417520aad052488c82c62327e51dd450c462b063362be88c7d3c164e0acf0f678253c3faa231d3a0899b04416e79a126d082f443c1209f30ef982fcc1526159305c98302c2d1616d3055987d4411a20b110b4087a943c820a4105d487954168a0a8d2608c768c16857411a0f087d5aa8230ac30b37831e4195e5811923287b0c81c14811911c828f4510550118b78822c4ed4140118fe685a043d4a0ca1052482ea42e661f33065982acc11260a930ac982e4c19e61f930b6582fcc1a8247810af082f842eca56e1050e8a842f3c31dd1190891c0493c376610f989478612123650b0f0c2fd47c8941e185fa8e092fdc31e3f0ef7831c2ddc33d212770c20b4192a24a0ab70c7744ccc25e4130b087cc43c121f51058885a043d4a0ca1052482ea42e661f331dbc8224c152617f3060585a2c2e961f1505468580c147a1654a070c7f347f5a24650b99832cc76f20c1304498564c18061d8b0b6582ab415060d42a9b0c5a142c4a1d990b9494e82bac3177d068e823f29ac316250f2d8256c2c56092b0eb5877ec18e2098d04b15c5863ba633a330b0c274c3ba608930f4985ccc2f16291ebb30c78242e221f50b330c234c2da608930ac987c4c3b160cb3148f54986127a397f047e50986115216b8be30c32543b56087b0f3d825842efa1ea10f9e511863faa231d105b87bcc17e6089305c98762c1566291f0fb785a14125d4fa1841685b0c192a2660b3d0c5b0c192a5180bdd0c59e43ef2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f310f048234412820c55042a858f415195bf98ee887f343b5239e3292885a0410520cc114d282ab43ea2178b04848e522cbf31dd105508242411a2097104d282152e3f31fcd046985b4c112615930f898762c19665b10bb7cc8c84155956f98afa8e392cdf309e5237cc77443f9a725904aa9bde411020c810fb0823843c6209310ecb8295c2ea208d30b6987b4c1126159305c98762c19661ecb0ed48e78c155a161d30345bde63ba21fcd2adc824941a4a0b250656823bc2f3e1e5f046f878042e021e2d0596830543de609f30af9877cc17e60893054987a4c2b260b9304e9824cc2d6617b306a58272c16a615b3060585d2c2ee616d30b6582acc3b520ba91fd6921e411d20ce90fb4825a42caa1f19223c87cc412125318a23cc2b0c3c121f4504d18c6a290f31dd10fff9eee4edb20aa1057487cc43c1273b90fa887af413e215f13adc5eee61586163d05918580c6d7173b98ee882b0c3c120a850fa887d1413e217633adcc5a64145155b98ee887f349eb244b90f4485624136e1577058085cb4175217330f99832cc1566089305498564c172609d30679856cc2da60bf32a5c87cc4ecc21765050a830542b2a1d9504f4552e615421ff90b74512e63ba21fcd056195b648e726b3906508292417521f330549856cc13d216e90f6e833e4db51473985618348c10fe6da8b59cc774415864a39067c8587c3fa20a313b78979c4bc720c150b52856543b2a51d936748224c3b521f1304e98762c2d0208291b20578e6ec721da91cf19ab62ec7317330f998224c152642410ad9828f45b814a398fe682b0cdb521edd05168570cb0726ad90ed485ccc11261f1304e9979642d015839a8ec8224c3e2609d30b409776419a616d30f6982a4c2b260b930ad985d2c19661df30f658feb4142a0c150eca857a42c06094505a1577663ba229a50f9882a843ff209090af487d442b660cc1054987ccc3b5151d986a98234c13661ef3050a830543b2a76d9ad4c857a2adb31dd10fe682b0c15f21ddd36d45ab663ba21fcd0561878742d8279710b4082ab478821f13064985a4c3dba1ddd044982a4c3d2608d304d982bcc3ba617653b3087cc415424570a7acc7f34158608ad057e85bf43bfe5a5929ac8224c19960942a9acc7c4c2d024a590ed48feb473da0bc90bd7878bc2ede0c79043e85a1410b20c9b0b158796c10f61e7b21c085892bcb31dd1056085b043b520cb30ac985b4c534a6b98ad2cc292417524a5997f0832cae4b31fcd056198e643e5a08ad057e85bf414461623052b87cfc3faa705915d48961c4bd21ef2b82cc7744e7320a150f79877cc17e608930ac982e4c3e2609d30b6982acca5e21680b5ccc7cc412121f50b9ccc3194a733240b04a158e663f9a4be93a4c94a642e661f33065982acc11260a930ac982e4c3e260b530ad985b4c17e672990fea98c442c2a2ba90f4485624b5321ee90bca85ba2b5331e450efc87fe4a0d17299853b9a062a5331fcd0ed482ea47f5a39e304c4829249a3174998ee887f34124a0d250592823bc2f3e099f060a87f543de609f30ef98224c1526159304e98582c181616d3318c87cc415420909042a94c6612e208d0b18cc77443c121f5104f8877c411a94d198fe682b0cd0321fd520488e81c3dba09dd0aee877743c4615c3260c85b042d021f130b498224c3d260d530469826cc3de60a8b0ee985854f8320aa12e788e502f83350190af487fe415194c19850a87bcc11261f130b0585a043e820cd4b40cc57bc1a7e163f23a8540663f9a0ac30f0e85b042d0279710f8982ab411261edd0aee834fc10161fd5052a52fa63ba21fcd0440832043ec208e10ecb82c5c2ea21fd5046985b4c112615930ec5832cc3be61da91cf1828543c3a0aacbf74c77443ffe6da904908348416621ffb06838211c2b8e0a01048085f4418625da90b1093ea4e1d15ce98fd282852d9d31f33065982a4c2b260b530ad985b4c2bd21e450efc941a2e1d3666933b48762c1716089305498354c11a617330fa9939a2ced31fcd0556915a43f9a60690b0e876a4e4a217330f99832cc11260a930ac985d4c16a616d33b34515a619960acb0b6587b2c11260a930ac982e4c2ea60b53065987b4c9cd33fad3b34c224410221750b334c7f34642247a90556829943d060c15050a85654c0d20acb0b6587b2c1526159305c982d4c2b660cb30f69857a47f5a1e452834c204411a16069b0948350c13960a13044999b229f530a3d0b248e78c449209e8a3d4c762c2f1608930f49826cc19961dcb19b0820142c7a15e8aed4d07842c0d6da98fe69c9c4ede26a292be4830043d4a0a21065082924182a0ba90b9987ccc1966089305498564c13a617b3067985fcc1396082b0fc98302c2d160a4b0ba585b4c2d960d4132549e4a4d2520bf505eb592a63ba21fcd05618578417c277290b06824343b861655051e82ab42c060a1d04a15dca63ba21fcd056187c54fc521f310bb2878243c3a081d050e87d4413e21df10af887a6473d20945040285b8c164579298fe69bf24d2531f153f149c4a62eca5129850e984a61586202906a15f8a63ba21fcd056182994155a0a3d0bb68595412e25a298ed182a32d4531d8b0bc59e5c411261e930fe085ccc13660b4b066587acc7f5a39e30ed48e7b42d820969060a828542b2a1d950af482514100a2dfab7e4c7ffc16ee085f3f5855f2610020ac30fff993242d2e0b77042f879fc3b860ba70b1f9078417ae16212b6499b2411261f130b4082d042c9a3b28b4e4c5934179a08bb0b5d858ac3e5609bb067d875eccbe14ec98f88859942f6956c98b7a832facd931fcd0b9982d2c19963fad1cf1876a4155a161d2164c580c12857cc9a1d08cd84147a08050ffe8284c3f4564c9b72485884e0e261f138a497d24ae9208e70bbb87bdcaf620926afa4c785c18be0b5f29d887a9aae9351f126f893924a02253490fff8569c704a173ea9a4c910411760abb0b5d858ac16561f2b0eb5825ac3f560c7106b082844114e15910b685c5262fae0c370b138359c3bae) (ReplayFast.packedGroup 6 0x17550edf82914168a15e90b7a825a42f9a1e99055d82f241656161b043457ad63ba21fcd3f7285a043e260c930b498224c15261e9304698332c2f964b3504658772c11a20b9d0eb6825c470d236b93e648260af16b1fcd0496834b4185a099d259a8224c3e2609cb0b4087a94a3c216d30f698564c17261df30f65944a418294b358469828cca3c208d10ef082322fa6b7e550ee882b0c9c6a0cf9057c8587c3e3e15ef0fea98b942d021e410fa48f1043b1608930469826cc8d294e358fe682b0c906a15dd0f118570c1a7e1fd53e1a8224c10160a8b054682952f86b1dd10f898274c2d021f310f52879043c120c5504689a0d6e7420c0aa41ac77443f9a0ac32dea85834121a157f0b1f92d943faa0b9d052a91f56155a2549040556f563ba21fcd056187ffcc6aa0cfd057e85bf43f8e1e570bfb8327c15be0b7f0eff8270c17fe0aff0b3387cfc2e260b350fea94e643d3a52d5044987c4c13a616810f9887a943c821e0904689679419a552d58ee88234c13660ccb0f2182914128a0b450ba2857a411a21f510f2085a0419261693054987a4c3b7e1dd30f5987cc412d216f104f88966c2ede08bd0b7a829e43efa71651cf0879eac6ab1dd10fe69fb942d021f130b498764c11261e9305c98354c11a61dd3042587cc4155a1e090ba4941a2fcab1fcd0496834b4185a65950af7858fcf52a099d36ca941542d021ea50f2083054143a685504498274c139637813094878243d9608d105c987b4ad0ab08d306658e72411a150558fe682b0c3e2616931c348224c3d260a83050e8354c11a60a330be58772c182a0b230f5282654b5320a131c5b87e8adb2b1fcd139982854143a3868b2cac774415861fd5264a833e415f2099d317289ccc2d0209f30ef987904152615930ad985b4c8d2b20ef0af45ea563ba21ef30ef98224c2b261f1304e985b4c2d021f310f208f592992b1dd104ce98b9496ca27330b4087bcc3be61e4104498564c13a616d339725fc5615861fff0b478221c171e0ae704c78563c121e0a8f239087c3c191e080f0f078339c3d1e1d8f0b8987f54c5ca1681065087a94cc2a099d04329e6844e6651a115f087bcc112609cb309482a0c164609a32608598563ba21fcd056185b0cfdca63e53ef2820f42c7a0a3d28d082ab43d3a1d8b0bc5823f411261e930f3d825ec2f261dd30ee5858ac12560d410f9882c8c3ad60cfb0efd82f842de20d630b518283c111e0c7104c682c145e1563e58af090d04a3c17de58fe69c794155a0b9d3cd089ccc5c1609f30ffe9679615260c0b0b4588c6ae3cb1d8b1a098224c100a2b1abf72c77443f9a1e410fa49db96155a1d8b0bc58224c3d2608d30ee994784e5cb08d10f0487cc2c5cb1fcd0ec988c741726099d05ce8f9c2e9cb085d2a72c7964cdf164e58b159139618360a68bc72c5d5418a958e58ee882b0c192615d30ad98302c2d0209e90f5282be43caa160d0f9855d96534a1e0905888234c2fe20893041952d962c7e1fd518cd54d96bac2082cb1b2c5b0cb2ca087b0b15826ec19f60bfb0b51826143c9a15bd10d256596105a0c9537d293b82e2cb082d064a94e94179a17cd3692879342c9a32210f468263419e20cfb057d87bec1656162b049587cac1a560adb051d82cec3b76171b0f2d821ec3cf6167b058d87cd42c4a168505b49de949dc20c7d0b569be961a3a1f3d047e5de96105a20d9053685e0c974a1d750b728c1a2974b08010fc883102a74b16c3045d832ec157616bb0f5d858ac12560b2b0f95832ac14561e9b05cd820ec127609bb067d82fac3b360c7b0efd8586c3af6175b3952824142c4a09850b51826347c7172a5b15287e4456b162a584169229414da74a5391887b64c94974a584c682c14a4c164a58b6185a8cddc20be305c182ae2914b082d0b5685e0cae4a16b90f6c8ab24f6496f258ad082bc29e4b164d0ede8c38aae4b082d0b8e832743ef97b258b029c8c4d64b08010620827242dca1d750f9a8784416061f38b692c5b0c179a17cd0f268b082ca4b08010b7087b843d020cb105138345cdf8a1fcd0afa948942fda1f650bc182ab43aea0a3d049d82fa42c5615f90efc910942bcd5225b928984a42bce0c83281282314884a162b0bf582e6c84c144258416877ac2b361e39069c877b413915025864a996142c567fc584d5876ac40396fc58fe685c64f0a209690fc287fe4100a4fa9132d82ab2978b1dd131629db143e6229a538f85f716105a16c30eb58246c19361e9b05cd826ec19f60c7106b482e6411720a6d0fde87b642d4616050681824f49ac176c58fe68274c3ba608930f4985ccc2d26178b0ed48e78cedf162c58ee887f3415860bd1053882a843ff209090fa8823441a2209e10ef0825c4be0a6e850b9987ccc11660893054987a4c3e2609d30b5985ecc3b16164b04e5856cc3f9617730b4082d04bcb20cc10ba09e61417d215e904248592412d20aad0b8c82af43d3217ed048e87c14148a0c85064182c8c3d461fa30bfe93e14848a3d210eb7876bc3cf60c790b1599612848b4b850537822bc3dbe0c790b7a9961458c6162b0b12821ec3cf667a121c0825343c9a0c7d0638859ec12560b6aa7c2c20042dc21de70af3831e4cb0a0b390b158566a970b15f513948d304129a1e4d0b15831c411761e7b104c85f32ab0b092b0ecd596162fd60b9b33c05e6163f9a0ac30b1e828f416460aad065e8247416c60ce30fa25ba163f9a0ac30ed4833042d021f13064985a4c13265e41044982a4c3d26159304d987d4c1a660c8b0f598772c3e1608910514825a42e6a09650b0e857a4176a163d0bc682c8abe0b77050ed483304e3e177058fff85ccc3e6608b3044982a4c3d2617f304798302c1a161f15041a82954147a65f8a682c77443ffe0955210296fe42e661f3304598224c15261e930f898274c2fe615b304798302c1a1616810f8a820d4534a1f31055087fe4cbf20a3d0b2482fa2840b1fff065082924175217330f99822cc11260a930f498274c2fe60c0b0b458342c3e2a083528f097fe63ba2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1f058f8227c194e0c4f0af782cd42e260ad9317285a04194270dd2a728783ae1bb0ca93e2e543763ba2555d065488c44f8ba5d5d31ae87bcc3be608930ac987c4c13a616d30b4094784148272e4b1aec7f342c2a6d9519ec575762c7e0b4f3172832842d01555d8ee882b0cc2ba69d10f06824342c621fc33090858fac2bb23113f8a505763ba21fcd0fb0823843b2e0a57058b85d443faa08d30b698224c2b261d8b0ef98c47484bb2e610fe65f1763ffe771d0f2785cdc150e174f0fa78293c159e1ecf0b738333c80a216cf06278233c169e0b2704a785c4c3faa62e50b4087a94a13a63e539ce829e4109d739d8ee8963b4dd3a16151205936843de609f3044982a4c13a61f93060585a2c3e620d410f2a85bc417c2088d06a79627415196e9d8ee887f343d3a0b9d04ce823f4155a083d0ec585e2c11261e930bc98202c3ba60d410f2a87cc417c2088d0b788353c5636589d8fc785bd43d4672310be6542763ba21fcd0f209b07460ee0b9d04ce9db92ee3b1fcd056191d343dba083d0b1e828f4d7da1fff228e82ffc15fe16670f9f85c4c166a1fd5267687a7463e9451d8fff96fb4943a0b870ff3876dc19de0c1f0f0f82c7c113e0ca70af782cd42e2662e50b4082d24165e6a1d84bc88cc2943b67ed0f529b07460ee099d300e82e9cfdc96c1d8ee882b0c13e61df305498564c181616d328f09ea542c1a090d042a580763ffe1e9d04ce9fb942f7e1e7f359085c4c63e967ed8fe685a04bdda20a0adf6c7ffca7d96bed8fff93734f3da53ed8bea87f54117e093f059f8569c2cee159f0b9f85c4c573631f4bcf6d13b42d021d9305c98212ccdda61ed8fe69bbb4155a5eed84ce9f3b2dddb1fff05ff82bfc2e267aecb376c599cc5ca15a6bd76c7f343ffe7ced0f4e82674155a0bff059a8c7d2f9db4ced3172858fc65cd4ced8fe682b0c15fa16fd29cc513b63d4a63e52476563b63cf63c310abd523b63ba21fcd056192db4c4da160d04868215410160c0b044982a4c3b1609f305568267460ed4b6d8fe682b0c3ffe0cfd057e85bf43dfa1fc70f2b85fdc15be1dff05ff82bfc2cce53990b8982cd43d3a08fd0f3d855ec2c560b2b04dd8586c53a209790bd7877e417c21fd906a0855cc2b260852b136c7f341586786d04498762c13960aad059182674150623b2bc36c77443f9a0ac30bc98234c3de6080b05458350460ee1fe505f087a74133a17a5054682ab410aa0b8b0bc582a4c3d260d330fd9830ac3ba61ff30ee587cc43e2a0b230b788782416aa175506aa8358c150a0c130b7187d4419060d112ed0830a47db61fff245697cb45be672ad059a98cb2e55b0a270493972b2c55b1fff040382cd43b8d5cadac5682cd4154e17a706338799c2e4e652d0453562b63ffe17ff2e96522b6105e156f0b1485a143d7264e505cd57cb63ffe732d0f628a4042e260afb0b1782dbc125616290bcd87ae2e65b1fff229698cb62ffe0c570afb974b62e3e097f04ff858bc16de652d8b428959a8a5b0801047e879ec2af61d7b05bd858ac16561f2b0655828ac3ad60b9b052d824ec13760cfb0b0d82d6c2d76086b2e8488d6c9f9a402d2416950b48f9a0b2104b08201aa85b082d0b6182ff4125e1f6f0b4282ae2905b080104168762417120868a016c2004105a0ca53024875d29f9b08010f708225ccf9b16f50eba51f3610020c71062090f343ade0a2f0b9485a143d7143cd8b6185a8c160a3e890b12537363ba21fcd056187ffc19f20af905c387f9c3b6e0cef060f8787c163e1f1f044f8329c2bde0b350b8987f54c5ca16810f529c3343d3a099d047e82ab43cf6157b0ec5858ac1656089304dd8586c2f260d4114e882f8412f20b2eb866c5854481609f3054987e4c2b66174b06a085ba417c20b4516fd51d363ba21fcd0561975d4f29a0cf9057c8587c3e3e15ef0ef487f541366229b044982e74133a7da0bca6c7f34158648f53626857743bba1e23069f87f54f89a09b30ad9876cc1766089305498564c17261f1304e98334c3d160a0b2ffc85a02f89b1de90b22827a2d89b1dd10fe682b0ca5ea1ea53906901342c1a090d0abf92d942caa0b9d23ea5013615861fff26469723419fa1fc70f2b85fdc193e0adf05bf877fc13860bff057f8599c3e7e1713059a87f54fd1a568d04698334c3da60893054982e4c2d6615b30f658f78c128a44f4bf46c78242e8a0d45227a89f84b1c9568d8ee88234417c21dbf0bd7825e45636089304e987cc42de276f50bb7572363f9a36613b86532363ba21d8b0bc58224c3d2609b3040582a2c3ba61eb30ff987cc47bc616f10f0492034100a231abb86d4434112617930469826cc3de60d410b0a82f843faa0caf04a3822fc127e1def0f1f85c5c167e15a70b3b8567c12f2629133fa879144225510d8ee887c4c13a616b30bf987cc42de21e09240689cccfbca09f30f8a82a4c18160c54b906c77443f9a0d2d04ce92d94cdea089304e985acc2fe609cb0f9885bc43c125bf52406c7f543e2a67f5066982a4c2b660c0b0b458f78c2caa57f5840282a32cfeb08d105f0976849be95bf585619b654481609f3309482a4c150615b305919b7d6100a3de2a6fac7ffc2faa1fd504a3822fc127e1def0f1f85c5c167e15a70b3b8567c2e7e0a3f0b3785c4cedeb16f538b28d1a2cdeb1fcd0f798332c182a0a1d11cd9cbd6168a0d42a97ac5a043e261693044987a4c1aa608d304d987accb5323de2a27ac7f3415860afd0b7e8790a91eb1fcd056187fe4d6ea0be90ef4829643bba09690b5987acc11261e93046985a4cfae96b7584d9856cc11260a930f898334cfaeb51e10b40575d63ba21fcd056182124fa6a1fd1041887fe4121278b5233a85774145a0d3f259a87f5411261f130b4087a94a3c26835062a519d63f9a0ac30fff97ad415fa16fd0b1682ffc15fe16670f9f92cd42e260b350fea8224ca7321f130b5985ecc3d3a16810f5287904169251e10bd78334c2da61ed304bc82a4c2b260b930fe9856cc18161df30f65855c418aa1fe50f218223416aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7213bfb19504cb8264213aed09f04eb7c60a0eae09da98c1ac16c13841685b0c17ba31f4aa09c77449fc60921069082b1c140231f5041e82e74133a425d19dd8762c5d421de8a7f1d1f8cd7c60ce7350e8279a8fc71e8f350e856bab7c70c790b075af8e3ba27163043c82e74133a425d057a8762c2f16084b044987a4c172608d30519826cc3ba61eb30ec995b8cedc63de30550832843e6229a50b405db8efdca08c8ab71c20f463e966e3843c9eb8a8dc72d4134515eb8e3ba20b9d04ce9097415ea1d8b0bc59218c11261e9304d98774c3d6650e3060082c4467761f3118fa82a84107a3de2a871d31f45a825da134515fd8e3ba20ac30b068243410fe0c7f064785abc12f231f5191890974107a0b610ec587c841126080b0b2a82f9414a975638bab85c3c141e0c0d1ac25e58e40520ac2acb1c323c46920bd6a4b1c22f43ef97163a12e8fc8445c96163841685b0c3b56086b0b15832acd8c576638639829cc11261e9304698774ca8c56a63841685b0c3b56086b1dd8858ac1956080f3631c26ec19f60b7b12545518eb54608d0b231cc2042d0a1624bc31c778c4e41586385859418c2e1548638ec585e2ca0c708930f498234c3ba65aa30fa85be8e3ffe08350f8a87e52af47163d0fd159e8e3ffe0cfd0fe38795c2fee0c9f056f82dfc3bfe0bff057f8599c2e260a89056c82cd4d546083f3cd1c57d410022d4115609ba8c11760abb0b1582cac14563d18b751c2f34738217ccbb51c208417821680b351c21743b1e0a790bb756a8ef9e21dd0b551c21743b1e1dbf0bb7829e46e3e7ca38b7a9a8c2b9475d410b7a8e10299471f1304e998c8c2d0164a38ee88782412124b22ac51c3084a14568a3ac7687df42f7a3788a851c2f848e460cd30f6982a4c172609730f65820e4128a1e42a391c774411a251e10f0492c8e2e8a1f313d60913d2c6471dd114d2823443bc21f30b691c7ffcc30656233d118349c1a6e0887058782e3c15ce158f048782a3c8e421713212e94044111e458306b05588e2f7e093f212e96f0af447425d33e19488c3e8e69c305d35488e70d274432ed09b08c97860946b611c7744d3860a27049382a9c3d4e17a706338799c2b4e08a718e494044f2860c71053887cc410221e0904f882d42cf871fff0f3f85cfcb78738693a2192f0ea34279433ee185a94f1ca17e4bee1ccb9c11926df4b6e1c35843b561fab0b1587cac19f616bb14809a8c2d38716c30b8982cd4b5860ca305518255c3ede0bbf0b7a835848b061e852361c25346dd23d28ad61c2004ce861f81067082b842dc21ee105d885ec42d2e1f973a218779c112e5da10b7a8358469f21dab05d5821ac2d1a162b0495832ac17360cfb063d82decc9496743ac2198d0cf687082d0b6185eb43f5a0bdd13bd8c7d2c6874d430b778317c173e60492f245350e1002082d119887624171224dabca1c77443f9a51a11c3d9390c17a21ff91fdb8f78c6d721d6d04645390e3ba20ac3040887cc43c120b510ef89090c3bca0865158d87b0c130542438fe685f942daa16a50ff682ab2e8870ac31d1e82c8c65ce0c031b5c5610e14f2086f04b7875bc18de1eb72808879bc8b060b6115cd9de0e2dea6a31045d832ec2d76162b049587cac3ad608db0f1d831ec3af60c71047e87a343ae24fa1117c826d28b071dab0fd5858ac3e561d6b0b5d9620c18e161838f9082a8484ba1fff2441828343e8e169705bb8207c10be17bf0f3f875fc174e6b21280885c4c1ac21dab0fd5858ac3e561d6b0b5d831c4197e58838f4685bd42f9948838ee887ffc3e6216f10f049340c1a4e168f044382e3c15ce098f0ac78243c151e47210f8785c4cc252387b2b3e8223c2d4a16f530185340e3ffe612906419d80c128e08bf049f9fc842e2e0b3f0ad3859dc2b3e173f0b3782d8414f23bb0bb01c7f3415861fff28d08e1ecacfa0c2d0b3685a94130617e506b187b0c6d720a850fb185e94151a17fd060187e5410225da10baa82d441a2244fd3e7e9dff4104e17ff337e8799aeffb1fff32fe8289c124e0aa70f5385e9c18ce0a67045385c9c2e2616290b428959c3d723ce1174985e6acbfb08012f7e85c842d0e15873156825842c5216850ecc8cff43b555efd8fff99bf418ae15f70faf91bf2cdfb1713217e51bf63ffe52fd148085c4c5cfe2f7f05b754bf685fa2e7f2c5650bf6166a78fcbe7ec5bfc198e1597047b8597c3f4e367f2456513f614b2259abc7ec2d843b560bab0bd587eac10d6162b049582cac3e560cab0eb5824ec13760cfb0ecd8586c16b616bb05bd974247a42767d26be85bfc11ee165f14e8535f61002082d0b61900b446b60c713f3e8a7442d461d890fc482adc160a0938bf3ec20b42d861dfd33e682efaecfb4fcd0acb559f63ba21fcd197382ab4142608650ff682d0c2fca08030f4a820443eaa1df105a8531f63f9a0ac30fff90574e37a09dd0aee8788c12461ec70f7f857fc3efe0867069f8233c2e260b35056c87f54d77a70dd3a7287a3ad77b1dd10550832842d021f13064985a4c11260a930f498234c3c161dd30f98878243ea21df104f882b52e37b1dd10fe682b0c3ffe7a3d067e8288c2c461fc70f2b85fdc193e0adf05bf877fc2c5a0d2d04e182ffc15fe16670f9f85b3c2e260b35056c87f5499da1e9d042e98574ee3a0aa1065085a043e260c930b498764c11260a930f4982e4c11a609b306658774c3d66084b227a87cc4148a094505a285d142de21f510688827c42ede0a7930f6963b4107a1f7d045e8966c12d21e2f0f74858a4177a16850424821a463127dc4bd1ec7ffcebba17d50fea8251c117e093f0af7858fc129e15a70b9f82b642e2663dd341e9c374a9ca615cb41ec7f34172a1d95065085a043e260c930b498e1a411260a930f4987bcc199617cb05798772c182a7cc9050e85d92c7bb085d212e98574ee3a084b06508f302ebbb1dd1356e8217484ba231130ae8762c2f16084b3e2e8224c3d260b932eae8234c3ba61d930b408228419420a4106279cb92d5bb1fff130594374170e) (ReplayFast.packedGroup 6 0xc153c558a47cc55615d305e982a4c17260af305e59c4a2c5571fcd2d51823443c8215a90f0e85d94145216f305c982ccaf1571fcd06498e1a415260a1d057985d92c15716813b8585a94e0155f2b8425979cc17261ea5116055cae100215b5229582c84100e09612595c76ac3f56162b0f95833ec2d760b473695c5b0c2dea17cd05e685a3456f1452ba0199142c91961e9d2de59e8f42ed25e2ab095c7f343b3a1f9d0556578ae3ba2085d04ce909743b160b8b0bc58212c11260a930f4982e4c11a61d7306658232c3ba61dcb0ec996a8cf2c61681046882f84a3c21f310b789ff2cf4261da70b7a95f2aff970ac3060287b0c174609830f2155f2e1a4e08a738b29ef2e63920c70ade5c77441682085d212e8762c1716178b24319044c11260a930f498344416220ac10ba08234c3c161dd30f9896a8c14e208d10f389e84c2b4e1da7045387f542dea74cb045d85aec2c561f2b0eb5826ec19f61d7b063887df459ca5512a665dd92cf94574cb8be682f342d1a0b8d1a6085b542c564a12a465d6e2ca4960c010ee887f34c2965f4b8fea88c74f3424da10632890ec3de61df304498564c13a61d8b04e585b4cb546612904688a6943ea21f31066085d042ce209711bdd9a52e2d4a0aad054187fb44db5614b8f878569cc522764b051f85bd4f921764b845d8f0c41575664b846987bcc19960c1505a182b04e49717450fa85492ef47a6e8b2125c2b0c3faa231d3cd093684487616810f79827cc3be61ea5044982a4c2b2609d304e58302c2d1616d32d519e58c11a251e105a182904b4521e54adc5d062cd3a16b8b930587bcc3be60bf305e8878241126159305c99ea541266160b0b6982acc2b521f51148f828a43be209f1043299d4283175e8b3e859ba2abd17428b3745c569cc5220a3f2b45c5bd4f922468b845d85aec2c561f2b0eb587eaca5170c713145c7a8412c1428b8ee887f343faa231d3cd0882dccd82260b0f7982fcc17a2089305c99ea54126609cb0559856a4c252291f0b0e828a2ee171fcd0b4087c4c1926700b044982a4c185a1ef3057998c2e2eca0c14a185c5bd485217d0b8fea88c743faa20b73360877cc52a629a4a285c7f3412aa164d263987a74c2e60ca92a19937cc2d4a1ea5380585a04a9e6527334b99f94c179e39ed0b998224c3b160aad194c949cc179a69733f2982f3cccc216591738890d4c2c21f33242482a4c2e95700b8fe682b0c3e2616930ec98e1a411261e9305c9828cc2e660ccb0ee58212cf2c60aad05a194fce1506161d0591876a42b520803113b537ceabe662732f39557ce3ba25b732a798ca64a4e61dcd04469a5cc2ed27e5305e7999842cb261b33959820f4c2c21681148f85df4b54651e10b99822f43ea21f310449857c413e216b30bd9879a42d3154f3a81998d0489e7082d0b61822ec1976162b04958246c13760cfb0f8d991cc3eda177d043e85ef416d216a3068288362b6e7082d0600915cceae61727043e85df43eda30e30b15822ecc6817573a9399a5ccfca60bcea2b9c596492e672b330b05a5cea9ca0d4ea4b9c5964bcb22e71060a585cee8e60d2729398223abce71fcd0ec582e2c2f160893054987a4c3de60ccb05798772ce4e77129060a549ce2dea29e0b139c762c90c60893056087bcc18294c73bc399d1ceba82639331a0591ce105a4f2505365e1cea86608fd0fbe9a74c107a08bd043e85ef4ee6647b333d9858ac11766fc105e659ece13764332a3d9d53942f1e16593330962ccdb6672b330d998584b546673304685b6ce3b160b8b04258224c15260b930b9987bcc15e61d93121a85d948f0161b3b9598a47cc2c216810b9987cccb5461ea5044982a4c11a217f3060582904c74172b38fe687c4c2d2608930f4985ccc19961dcb121a82ea4f2c60aad0eb682d0ab16739ed0be485ccc112609d30b5985eccb5461e690fa885d0415317733b81982174fa6567338ee88223412e21dcd0f98822ec2de2162b135090cce19f62e48be99c203c181e0a5904ce909743b160b8b0bc58212c90c60893054987a4c172608d304d98202c15161fb30f5987fcc3b261f15311985a04a3c20ca13f72930ccafea3de2b119d044c198217413d0987e143d314c338f52832842ca95433864a879ec2c560a2b04ed82f6c112a6032b819c21741a4d5033aa7282c9ac06753810400500ce10021dd10561832542c1a1e0d0486820c42c621dc30fe182e9cdb2609550b2690e4cc7260c8f286985da4eda669d30f3d858ac145609db05ed9ce02d3a7082d0b61823f43efa0b3d069e85ef43b7a16a33cc0829b2eda73f4130699f94c2f9e66611cf6859642f921733044985acc2f661e692269822f419320a99062285d043ea144d3841685df43eda30e30b1598204197d50d3aa7282d3ac1a7176932299f94c2f9e66610b2c9d54c117a5d5304498794c2ea616b30bd9821843cd216990622822443ea15d53852985ccc10166252baa9c20b4192a177d0fb682cf461c6162b0b9d822ec179a1dcd0b7a9494afca7082d064a821f42efa48c10fb682cf4179a1dcd187185bd42c56173b2929df1843b1962538fe6890d42cb20aad05d482db412da0d491eb15914e3f9a1fff0ec582e2c1096260b044982a4c172617330f798202c3c960af30ec991e042d0217650af2830b43c3a1e3d0ad4859042ca9639395cd91b8a87271e9d042e91b8c191d6d938b1f87f54c5ca74933d1e85a042ed21ea5374987a7484ba1d8b18fa8224c107a080b0fca5ba4e3f9a1fff3cd0890ec13e61df305498564c1816094b0b69821543f2a0a410f1e823443cda174505a15d24e3f9a0c6525899e684487661210f79877cc191e08930ac9963b42c161d8b0b69880843eaa08d50b5285d04155a1f510ff68e72296271e9d042e90974191e0b8b2c7682a4c3efa1e0b045e87d52aa2708b104a687a14cf42162b066d820ec12760a7b18348989a82271d8b0bc58224c3d2608d30ee996a8cc64566138bdf8c78c84b97a13b6099c84ab427087920ae5a84e3d0a0c70a509c79ec92c5))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8930f799ad1a918f1fff1710829c4ce1215bf0eb5823ac2c560cab045d827ecda5567478fff85b4c2b261df335a3c28543faa15bf0b9f85bd42c9a2728bea3caf3410015d4784009651c520217130b7d8331c2b2e08f718c85651ecc8e5efb040b8287cb4364d090b979b91c85f67646b723dbf6c89b676478487829e410dd66478400820b43b120b890fc485c1c11ee4ffb069b9711c14f21eb6ae23c7f341586418704698334c2da61ed3044982a4c2b260b930b598762c139616330ad9877cc3d967963309483054142a0b430b5287f542b2a1d950bfe82ab412ee1677054185bd42c9a0b2305e68200c17460cbb055b8232412563de30ecd85cdc140a0938a0c3c77443f9a29a5244385a94182a1ef304f9877cc11260a930ac98274c2fe609cb060585b2cb5461f313cb1823442ce2097105a1879b42caa1e550fea87c52910f1fcd05619b81c11260d530f798332c142a1fd504bb859dc2dea164d05e6822ec2c560b9b34839641c82266fdb1d1e82ab42e8a5aa306a182f4c15060b9305e582c8ab20f4107055b5a41ed0aa17510641834442d721eb6a083c278410220a7128035b81e3ba21fcd0f898274c3b1609cb2d5187cc4c6460aad3cb1823443ea20a71055b827841982174104bb85bd4a00e16770fea9e6841a860a830ff68bb6aa00f164d3c8482f34140a0cbb2ac2878e29ff71dd13e859136c2cee164d0f5b90bec534a08d10fa89bf6c13c2433b066082adc2d4a0c79201d825dc112616f504e982f343e620cbb0538824acf2121d9b0502878e2bdf77bbb06638565c3f4e4a7b049f969ec2d1e28e3226d857642ade0c79307d90bee11a616d30f698224c2b260b930ec58272c3be61ecb3cb18305416860d430b52919eac1f71fcd14d2823443ea2433b0688833042d4a403b04498274c3b1609cb1a8082ab4f2c60a710bf69f9ec196615930b658350c19062a31063887d343d0a0a093160827ac1656081b0fcd99e02fcf739ed0ed4820bc3cb2087d0fa7881b47059467b8f1982acc9dd55a7b91989a9ee14f2156ea53dc77443f9a1fd5317282854f3421ef304f9877cc9b42089305498564c13a61d8b04e58302c2da65aa330948a69411a21f511a80833042e82167104b89a52c3ca97bbb840087f34158661bb2f9d85d14b54644db04e98774c17a608930f4982e4c3de60ccb0bc582f2c182a612905a185a94a97561bb840087f34158608d3066985b4c3da6089305498564c17261d8b04e5858cc19661df30f659e58c182a612905a185a949dd654bb855682a0c16460803205d97684ae560ce10f7087ac481b540bb85739f04cb4355f3b94d2823443ea209e10688833049bb65a1b37ed97684f8267d0b2c1d928ec86771dd10fe6989cc182a1ef304f9877cc17e6089305498564c172609d30bf98272c2c660c0b0b6582acc3e621f153cb1984a41686167104b8859543cda4eeaa51dc77443f9a0aa50b52900eca07608930b7a8274c3b161f310556829c42fda483aac1dc561c18f21e86a41ddda84a512430aa81dc2abc18f21e6ea01dc5ccc8e821e590ed45bf6e3f9a0ac3265198c8c8226089305e987bcc19960b93060a8e8f4179616a50591984a415060aaca6edc20043dc21db1065887ac43bce71db0573829e4feb571db86549f42c2e2e164d236d989cc8ae61ee7043e92304e7120bcca36dc2a94112e16f522cd82f34117616bb0b1587cac3ad6093b04dd833ec3af60975067295c2289b75aa3114c91daab1b70ac10b6087d441a8a5aa31d74876a281b7555b060a5fd6e3ba208d10fa882b04aab60c150f79877cc1126159304e985b2c3e62167104b88225c2dea789b26fa85c5c9b422be0aaadc2a94112e16f522cd9e26c3d6a4df50b8b85ff4c5ca0a153cd087bcc1686089304e59e58aacb70ac3042e8267484ba0ae70ec582e2c2f16084b24318224c15261e9305c98234c10e61d7305b987bcc10160ccb069987ecc3c1608cb0ee987acc3b961d932d519e58c11a2691b28cd82b042e8208970b7a9e26c9bea17170ff282a948b361eb50bfe8790c13061f6304718f9028b37163b0f1d858ac12560cfb065d9b4aaa3371dd10fff85a043d4a51e105f082904112e27410b7a8d3e42be209f10446830a4f1367a3d33fa85c5c2ed208550ff282d543cd27fcb04cc825643e89789b8b26975041799689b8fe682b0cb4360afd0b7e8288c3f8e0c9f0b16834b42cce64a33d8d91c6e3d3a67a2bd8dc250c19960acb0b6587b2c11260a930ac982e4c3e2609d30679858cc19661df30f6987d44e236691bb735899442d01711baf0d933b42d021fd50f5298c2abc370c01066098c8c3b7e4ccb0ec7856a444ee1da8ad0dc5b0cae5616f904fc85e1c103e0ab104d882a9c500a1e5b04ad82d6c2c56092b0f95875ac13761f1b0ebd8f724121e085d2bf588364c8e67ee13bf5df42c849557ebaa728293acfd766eb2eb551fae3f9a0a65055683524e7561f33065982a4c2b260c0b0b659a7ac2e8a0d4305a1876d43cda17512cf5c29042ca969eb8fe6823443ea20a410eda859543cda0942af75c2d0c168a0ba8a775c7f34158653f3055659bae3f9a16650f888a94490c658630b5282ab42e6a1e831f8887ed2b9d71dd10fe69f42c8ed62651046985b4cccc208930ac98314c3ca6088b0ef9830542d4a0aad0b9a820a49d921ec105f8831828ed71fcd06a296a8c13a608930b9987bcc3b520c1504148cf62bad71fcd263585a043d4a2a510532939ac112609d30ec58272c155a7963373587b4c17261ecb36355b9ae93c21dd0a735c77443f9a08d3066594784ecc21f310ee982f4c3d260b930bc582f2c155a79633635cbd6c66c14c6b8f8990e84b0423448b235c234c2da6666104498564c12660cb329d5541aeef5616d30f698564c17261df30f659c9caef5708d10f2098eac2eca478105f982e4c156673ab948f94eae145215a8b1d5c7f34b35647810ef982fcc2b260b930b6582accc252161d0ad4566ae3f9a0a1d0f0e984a42b5262410b65506ae3f9a08d30b9987bcc1996) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4676bcbbdd1dc2c424976b4bbdc9dc92ef5a7b0b475c5debe6e1ddea8bbc58ac94ed61778eb585dac11d6162b0595832ac3cf61dbb04fd919de11fa67570fbe569de3af21e030661529de192a7fc4b93bd04dcc96e16f1244b906dc127e08fd2a3b961dae8ef59b70eef551ded36e1ddf0fea82bd4fb6d58778feb90edc66dd4877af209db14e3f216812d518e942ff6f08f53d4b984accd814fb784e58772c11261e930b9985a4c2f16612b148f52ede2e726db70f9c54ede2c426398b1dbc27ec5c9143b786629ee82fb6f085d1f2f576de18f21eb8b6dbc31e413b14db78400966dc143e31f52b5b87fd4986d59b7bcd19c4dad36f23370472940dc3dea4ab706b0506de12f60b7b0495832ac2b56086b1a8955ade10020d610ed592adc2c5608e5144452ade105a0c9505d585eac12560b2b046d87b6c1a2a1eed05d2552de9f4268b6b25bd858c1ac144b78fe685924149230a0b45bc2fac3b3670b7ba4b87ce2a16f1e110b9c582de11fe40b79e9082a247e815f37846e99cdc11fe0c6705449b04ace6f43373a9b8205c176e0a1f055382a24100215f5261b50cde2eee1fbf0bd382a24f6ae235aba9bd00dc2b2e08f70fd39c4dc2f8a0d090b849c75ae26f61373e1b544de9f2e1f7cb09bc7bd42d7d4137864a831c43ad6176b0475858ac16560cab04d5876ac3cf61dbb04fd82d8411fa1f7d33ab87682f86f64373a1b570de162a2c690400530dec86e5436ba1bc2004a86f50370620590de145608ab0b15832ac2db61e7b05dd9235aa06f08e5156c83582806f0801041691f5c3b120b89049382a2471b60c68a3ebde75c144e0a893dab857d4fbae6d2b067d9935c2df57dd78b61857d4745217cd05e6879344e420a6318fa5e75eedae0b090f8485f14e3af0c710eb585dac2c560b2b060d879ec3b7656d6bb6bded5c85ad56d7a6ab823f2cdaf1fcd05618762c13960aad0ffe82c8ae5af1dd10ef082f84660142d78afa85f34179a1e4d04a69139c644264d78b1582cac2db61e7b0edd9235e11fa38e50fbe5435e3ba63b9105565035e2f9a0bcd05319e18adeaf17452d519eb041685575785f085a02ceaf082d145485b0af6af08bb055d85aec2c560b2b0f95826ec3db61d7b047e95be43ef94d578416829a42cd2572504f6829b2f2af082d0b61832542d460cfb0b1585b6c10f61e7b068a823f43dda1f3cbb2bc29e4114d56578be682f343d1a3328bd2bc7d44dcd6361eb52bc762c2f16084b24318224c3d260b930f888234c3ba61d93373585a02c8af164d0afa82f32f0af0b110f985615e90ae50d306475215e3f9a0ac3284b82bf42dfa1efd061197c5adf2f74e50f0753e5e66b21e7abbcbc21dc126e74e5059b51e5e1a1e169f0b278796410ba46f8b9cbc22ec2d76162b0f95875eccf655d978ed5821ac2c560cab05bd99ecacb2f7a97212e99faaf32f1e7304b98224c152609d306699518ac32f1fcd0ace85e7415595e97840082c8412c14e97853682a7410d1569784d39325cdb5146978495825eaf52f1d8b0bc58212cc92e08930f4982e4c121208d30ee98764cd2354c97b3d1984aae92f082d04f682722c92f1dd10bc59218c3d26171114a45225e7e82501706b05425ea62e08cf0f4787964def15f17b44d9928c12860ccb0f658224c17261ed3398b85ebc18f2176eb98bd628c99455317864a94044802e15a70b269a39cb4360cc53a0b8349ca0666a170f3d875ec2c561f2b0eb58276c17b60cfb05fd85aec18e2089536929285c2f7a1fe3063a82752d42f54f334e95285e2d861e7b0ebd858ac3e560cfb0b5d85a8c131a1dccba0bc32a4d6815417a9b2821f414da0b69106c5605e3e2248632c3185994b9d550178ed5858accf654017864a856d4f3ce1df514729a7243e1e69d12b4591a2c179a17cd2273879342c5632210ed585cec3cf60b2b0edd8ed8411fa0b3d314587632f3cf452b28f3828fcad1676e7263e5479e2c9a329905e685bd4c9ce088f33739db9e16820c0122d359b9ebe5660ab0f52906ac11261f1304e9824cc19e609cb2d519deac2da61593281d832cc7de964e7853c9408289cf1d6b067d9b49418e168e78efa9a72291cf1e593f745c39e3ffe0c59061288c44c74e526735339f42cdcce57678fff833fc15b21fa6bdb3c7ffc10867f2726b3823fc19fe16ff0b2f87efc3f4e0ad937935359e3ffe4967061285c4c2ffe1f5f04bf827fcde4d49678fff9769c18b2231131d39499cd4ce6e67b33385ffc3ebe097f3e335999e15b21ea70bd38799cd0cd6a678fff85c7c15b20aa6a933c7ffc2bee0ad904935f19e3ffe6867062b827fc14ce175905679db14e3f229a524635a19e3ba20ad905ac87d64144e15a70ed385c9c164e164d0b7a99984ed8a0bcd14d287cc411760a710b15875acce1163a78fff8201c15b21dc6aed3c20048b4e0b8104388271c104e6f26a2d3c2004a34e1e970bbb8317c5652235aa8d3c20b4bd4e086d06369629abd4f082d2b539bc9c3f5a5ca6ab53c2004105a1f2504528567cc092164d05e6822ec2c560bdb0aea5f29e2dea0abeae53c20043ffe58a7379387e5c13fe24471e905e29ea9ca0cceac53c200412ae08bf0b2682efc2dea3b28a053c5bd4177d7f278ee897d2c3f996f278400877443f9a082d056187ffca58e0c650f3282b042d8208c1243182ab42d4a76c7046985b4c3da608930ac982e4c13a61f4b04e5832cc3d967963309482d0c130617fd0601875b419c608e30ad495d943e620a7121099c09c3b121f890b83823dc2bee0ab70b3b825dc2e26164d0b7a9e424179a0a05065d95614127170278fff93f1c19fe0cc70acb87e9c7f62168ea7e3c7ffca78e29010b89827ec3b8e0c570b8f832ac11d66708a9e3c20043ffe4dc732e385604d1361dc6a6e3c7ffc102e689b0b8f5971e3ffe71c7062b8225c15ce5ca30b8b5c71e3ffe67092b95875ac2e7e15bf0b1585934c10176c78fa885d4412125aa304e98224c1aa6664b060182042a58f1fff2ea38771c18ae15f70b8f833fcfa8e674714d29231c13a6) (ReplayFast.packedGroup 6 0x700b1cf1916bc2dcd46df844b9137c175215a90f2c85b9c99be0893046987d441982428b326f5337e3e2616813e859937e8b5e0d16a26fc5ccc196608930ac987c4c2da616813e858a6941a2e45af0b7387964c01d775f860090a2c1a2e7e5f28af85ccc3e660cb3044982a4c2b261de70b598762c139615b30b6985b2c18f208d105208225c8b5e16e70f2c99492a2bf0ba90f2c976bc2dcd7e5f8424829243c8216e7046882814ccc21de70f73831e42d0a332f0f1c5c97e3f9a174506a296a8cdeae09d30ee98224c3d261733066585e2c17521da906a1875b488a1705f857a90ebc1a2e08970b739166c3cb271f9210f9ce7cb54609d33b628224c1492173305d45ce7eba3e76c538cf8e78c17521da904249a7bc3bce0893063c8332cd83e43ef06a883304896d719f8fe685ccc3e6608b306598224c15261e930ac987c4c2d6617f30ec58592c13960b530ad9823cc1816174b0fe585dcc1a1616cb0b409e58ca63e1ff9055087d14b83e164934f782ab4134a5b1f0646858f4af466fa30af48310c1aca0969044c82472b63f0ac305918580c19c61642a98fc77443e620811058883542ba3f0ac30b618292419420ba90b9987ccc11660893054987a4c139615b30bb99e58cb83e15f9040282c8c1ac616a3067d858ac3bd6159b043d879ec11fa4fa13a4b85ce2843f168d058185ad2b83f576f0fa25b07e3ba21fcd28f78e78c17521da9042482f24d3de089306a9826cc199608110b38879c487de0aad225b85e2c73da1e930f7387acc2d0a0969045c857a4885e0b9aa1f7c7f342fda08290b0e903bc2d0217fd0b498590c3d261dcb3cb15a7be3f9a1f130ec59dbe2a3df1dd10fe682b0c2e661f330459832cc11260a930f498564c3b1609cb05a9856cc3f9617730b659e58c102216710f38825c43e8a576f042485924155a17ed207785ff4af461643067182c8a81df082d0f5a82ce42b4a159b3bb7cfc8c14d9576f85618e7a477da0be8bdb7c77442bb25aaf233782f843bc2089730b790ebc2ca216e70f2c8feb43bf224653b62822cc18261f310f4982a142ee61f44b0b7dc9442dce444f0be685a34da5645af067d858ac7df1466fb6d785b9c875e79973b3185b64ff5e08d10f2296a8cdeae17d904e98774c17a60c030f248224c3d260b93051985cccd0aa178b05e593baaff5f1fcd05618234c3da6089305c98762c13961ecb3cb18e8f4c2520b4329d7c2c8c15063be0a1d7c2bd41a2e5dafa2d78225adb5f3fad0624877e42e663cf50f99516be105a444f3695833ec15f616fb0b15824ac16561e7b069d876ec11fa1f7d069e829b43eca1f1d3b3e56abe3ba2085d30cb85e743b160b8b0bc587e2c10960893054987a4c2b260b93046985ccc3ce60b730fb98202c12160a8b0f2585f2c18661dd30ff98772c2ce61d932d519e58c2db2752f26978234414860c39041c8792417f278570b40534be18a2680eba97c77443ffe698f243182f843bc20a430b40826943e6208972d17859143bf217f90eec878f4151a1ea937d187d04d05d5a2f856187f649c9e16a90b7387d14889e0a850be69b4ac1646088d067d87e8c885f162b041e879ec11f9682f856187e142ff217f13017c7e341645402fb9cb9915aff9f1e591fd6831243bf239e8bbe7da95c9a9e1fa5309582852f79f0d6720248e092d79f5e970ed587eac10d65d9730b1858ac3e560cab0543833ec2d760b7b0f2c823f43efa5ecf0afa8791c839e0bf50f035073e10a217b93a7b57b3e2d8617cd141082f32ed9f79a3316787dd4d59e17b9057a9d93ad59f72cf1c128259ae59f38250fdc9b33ac59f64cf2a6787ee483c26ccf866b820dc17ae478eaa67d078412cd64cf8ee887f3410a217b93b2785884912e4b4f0fb0823843b2e0b170ba887f5411a616d304498564c3b161df330958c472969f534f24a75cd3ecb1e1f7ca9a7df53c119e1e593a7b5f53e889e1ebf36a7c5bd4fc9d4d4f8f79877cc112615930f898274c2da65aa33d2b5253ef49e6e4f22279f93c829f16f505f75f93e179a094d28475b93edf2e0c4ea727c31243fb1764f8f778245c13be0bdf23c75e93e8f1e6c4f05eb8e094181a1f7504ef82174c96e538f05a75b13ee09e0af53cd18277aa89f0bcd04a69da3a889f08bb0b5d858ac3e561d7b32bb5c13ec96e0b4f0f2c9e68c13be085d239c5be3e2d761f2b0ebd823f4bd1e1f7ca3c7cfd04d71d7b8f85e68253489cd6b8f847e87df483c2638ea9c7c7964db51638faf07992dcf3461f570f2c9563c3eea458eaac7cca64cb1f6a312cc75163e13ae798f842e9b6a2b31f40d70b615a63e3b16178b044987a4c11a61dd32d5183542bd1f08bb2347858accaed768f8be69b4ac3d1a3042a347c22ec19760abb0b15824ac165609bb053d833ec18f608fb167293e84424e1f42aa47c5b0c192a17cd05e68298c3b1a34c10b1585ceaa11f616330bb94a2a811f4c6b3f87c7f349a1e5aa33d2b8234c2da61ed304498564c172609cb065987b2cf2c61da930948e5841686161d336b5343e3f9a09d305e98224c17261733066582f2c3b52612919b09e58c2c3a3f6105a15783ec96e48973cd19983c2c4277f6b307d603c3eea0af52d07db70c3dbd6a0f8ee8831243bf23fad111c85ccc3e665e4130b08224c15261f310b59856cc15423de2ac07d55dcefed680fa08995d5a901f778322c182d82a01f16f50f6f5803e3ba271f925e282924a3c226e905d45dfde3dbe16f536e159fde3ffe1f7f047f833fc15fe08c706638265c2b2e1f77060f8297c2f7e1fa7327b85f1411120d090b8487f5c18e21d6b0bb5823acc2ee162b0595832ac3e9e0c1b0b6d879ec3b7609fb043c823f43efa2e491672820bc14b24d570b479d3dc3bbe61371c725d3de10ba0af529db593ded2ee0a71287b923dc10f21fd6a47bc8d243f72168ea87bd03dc503a1fd6a07bc2144f2ee747704f29b5dc2d1e0af532cb992dc3e9e48973d1e82d0418027b67330990974cdc61e4519ca5b5dec96e4897057a955de10ba69d0b2bbc26ec19f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf5042ea40841552fec104498234c14661ef30405a6084bce21fd57e1085b0489b6c1c0fe10c77443f9a16810b498764c3d260b930ee987fcc10965aa30f8a87d4411a2a1c10b889cb5cd9e2f1c11780660863f9a1ea50f2083524182a08d10f0e9435cb5459021ffe08300540431fff636090a2c2e7dffc1c7e082d04198216c124319618cb9d67b66c7e0c7f342d021f1306498264c11260a930ac985ccc1a660c8b0f8582ea42cb2a1c1051485cd42c3a1e1d05da82e3453c1e3c1de6082bd5fd8208930469828cc2e66080b042e877443f9a1da90f2c8351411a21e4160e085a042d261e930ee987fcd438276613fdb87cc4e5ae1f1578e0c25c42ce20cc90b52825b42ca9a1c1a145982ab83830b4113289ed9bfd831fff0f898762cc25650114360856fca89e0abb0595823ecb4ee0baf0f24b23038d83164d14f061b063ffe65970adf9513c117616bb0b1587cac3ad61fab516082d0418027f2728d368b063ffe1681052494a2c159dbcc1842e82bd4cb2ea5810ad485ccc196608930ac987c4c13a6093306798762c139616d30fa89231c1622428b3bd585a039183168105a08ad63e18309e1396b85bc418e21e8d048287a8415e180c1e9a0a3904120e0b070fb38789c151279a3043b87ee5ce821f75057abad03ce839b411ea48355c2c42779722279b53c3ced9b41d5a0bad06704a0d56d5a0c21442c42b340c5a0c56a442920a14d9a0ec904ef2dd3418fe6824941a4a0b250fc38311c182e1617047785e7c2d4e0a893cd185a7c3f72085d52a0b390415eaf940d2a0c7dd5f2820bf50b6b7e5063ba21621244b83054133e1ef304f9877cc3faa089305498564c13a6160b060585b4cb5466319046887cc42ce20971042a73906704a16d6c720c774544821f010f10834c43ff60c07056382f1c151279a30b23a49043f72d241057a82175c482b241a2279f93ba48338250b03649062dea0d46f120d239c190da2418fe682b0d7f020afd0b7e87bf418460a230b1187f1c14ae1e570b3382a24f346083f642087dd4cf461fb94c2082fd42c6d98418428858843bea5f16e420ffe0410a217b90b1082bd4cf4648972f8b9be3ca89e1dbeffc0ce0942c6dbf81c1008309c144e0ca705d38219c100e1fb975c082c9cc2ee444f7dc0b1e0616121f0906387ee064b4ed580ddc0c2fd42c4ddb81a8088e0c418e1eb818bb487965d30216094ac087dd4484a83810b138769c192ade80c1c0d6a8c12a20a510b288274cd31e089330cb85ccc17520a493b6275606a89e1da6cac0ea605c302c980d2c0d6a8c3ba61e930b4985e2ced466197392f7a60783021da6d4c0c57d5930309a758c09c0cdb201b18184d395a5c7e4226e2f0c0d0b5cc86e9a00e0c0fbc043eead2811212b6a03bd03544f045d832ec2c56092b0eb5856ac15d6868104e290edc3d1a0a11379261a062ba2368f0508831c3b503f60104d382bd42c4e40a10ae88274414222a18e940c322416121f090b13831c43ad6176b0b1582cac2db61e7b0edd82bd411fa1f7d1c728269ba9030c490efcbc204c32e0ba9350785ccc11660885044987a4c139617733cb187d13e1031d8b0bc58224c3d26173304d982dcc3b961ea90f749e58c3e321f44f780ecc04e066619704d38762c10961ff5044982e4c11a61d935d80b2805ec01bb01fb0085f141912dd010b1387c9c3ea24d2f04686cc07fc0271f904539c9443e4e0c790b7ab6405ec02dd018ee28322416121f090b13831c411a21d6b04f0858ac3bd6159b043d879ec11fa4fa1385b76406134e7ee923a882c243e120c710eb585dac11d6162b0595832ac3cf61dbb31db7f8075c021ff504068269c2c421626d700f2805ec027ee904d37d806c86eda00db00c22ec157616bb0b1582cac3e5609bb0f6d875ec91adda01aa27a680615760b2b0f6d970db94030c89058487c242c4e0c710b10875ac2ed664d704d3608061002082d0b6182a24d79e76cf0bb08338415c216e10f7087f9c2d2e179706589ef3c2f7273890421949fc2c4276a305e08345c3e260c930b498764c11260a930f4982e4c2fa6173304d982dcc16960ccb04658774c3d661dcb042596a8cf2c66197217f984a416864c6b044b916bc3bce17fd0b739166c3cb21eb50b5a856942d1a76ff06b185a8cf2ae16fb0fb282cac3b760a6cbb7fc7f3415860b2304c18e8f42fda161d0af3826a418f20849207750bfe3ba243af0f288225c2dce459b0f2c98dfc1352777f0fa2983fc3e6254b90f8c825a2c1ff0ac3054282214164609690b1e87ba2eeff0ac30b61877e4100a15e705919087c1ac616a328bb833eac6ff0ac3042483124896e16490af385fb4d2fe08050b0182c8c15061642b4bfc7744105a1f452d8f858f494fe1f310442825a43bce15e9063c87c8481de0b610b819ddbc3b554a7f8550832342ae1527f85619edbc2bce743f042e9865c2b3a0d170ec582e2c2f16084b044982a4c3d260b930bc98354c11a6173304d982dcc199617cb0fa9830cc1a660af30f058232c3ba61eb30ee58764cb54679632d9f833d4875e0a43044b85b9c8b361e59210f900bc2e2e72bf0b4094c7c3ff20aa10fa295afc16460c8d2bd155afe2d860d63064285a8c12d20cfb2217857a2e57f1dd105618300414920ca105b287aa4a17e698f0af087cc4145208850bd087d142fe208053017542fe18a20d410ee882b0c14520891044285e843be21f451f208201456c15b3f8ee882b0c2d866a5724318225c8b5e459b0b739087c3cb25e3f28f087cc42be21f450ef3857e4100a0c79221282c8c2c560d6310a0578fe158616812d4c833043e8a1de70f54831e41092623f0bfe8790c19c60982b11fc2ce43d6a40ef0ecd856948d2e6364ba1fc7f34e0be48970b8b9c97ceebe46df044b9137ce7be08d3066987b4c11260a9305c98762c139616330f659e58cc2520b430eb693baae7bf1f5104689e77c11261f130b409f42c19820d170ed4916bc3cb216e6bcefc77441aa6081105e899b041a2e76df0b40833048b5e403b1cf185b9aedbf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x386938058224c15260c2d0b998332c119609830ad4875b46d71e4d1f328af9443ea208d10688877443f9a082d056185b0c3ffe0b6f74a8857d5f2a2173306598224c2b2615bf0f8985d4c126616b30bd98762c139616cb2a2785a0411227963309482d0c11760cbb05f085bc42be209f1064185874cdae162b049582ebc14520aad06b187d8c14561d6b041d824ec13760cfb05f58766c18f216590b4c859b42d460c710536879a4160a176935927e547f8a2b9518fffb65466532544f0adf7a5463ffe6a5720479d98418b21e590b2c9cb5dc2a30acf0b1782ebd02a30a05063c9918b7ca31fcd046987b4cccc2089305c9824cc13961ecb051485874c251e6518fe687ffc2f9208290660858bc90c61f5105b783564155a16d33fd78564c175e0cb3063c8e78c159e825185029918bf8a31fff062c85d641ab20ba90ed482b3c2c5e1fc9225b6d146a89e08bb0b15828adb401a4518fff827942c42e791062c85d641ab20ad905ff85ffc10ae09f7058f85d7c3cfe1eff04ff82b3c2c5e0af5042e9998481225e4130b096a8cf4ae48c714d290043af23082d191c8c38bcf231fcd0fffbe24415021e8904c48562416ce09b70abb833dc15ee09f70efb82fdc1602172d406087a742b521733065982acc1126159305c98794c13a617b306798352c139616d30b6582fccb5460af50ee885b0c3ffe08d10fa8827841a22ea917f709d98414ee1f31043085adc14e21de1065b984a4ef2e33611cb08281418f20c830f5187af5752216250f2d858ac19f60bfb35206ea463e0a168504cc87cdbd523796330949de5c16860c830bfeb92442f4a17650fea85854154a1e770b7a9166ca89e09b5045d87a342d1a162b041d824ec698233f2f248e2d043faa0a776c08879dbf1231fcd5090b0c44124a0d25060b823bc2f3e1e5f04af8237c19be1e010b80878b4165ad3410f4e82bd4182a1ef304f9877cc17e6089305498564c172609d304998272c2c6616d30b6582accb54608d123cb85da4f2c60b435188856a417521659051468c4617b20cc8e188c7f341586c511067e82bf42dfa1efd06118288c2c460a570effa03043d3a0af54d7097c5b8a231fcd0561a57842dba1edd0aee8788c12461d970aff828b4125a15c30be1a03043d3a15b54d7082bd5442286117c0889f94b1b60d3f2c2b85b4c2c9a3f410ac99f94c196639ed0617618463de609f30ef98224c1526159304e987d2c2e9616d30b6596a8cc64609832164688475022f8110f79827cc3be6089305498564c3e2609d3060585a2c2da616812d5187a94a3c208d10546967abf0230a150feab2f83b02316f51fa0913cca89da811cef0b2f8412aa1fd5263e8902c2ed21ebf0b7a9513c11760cbb0b15824ac3ad60aeb75f085a043e261693044987a4c1466173305a58774cb54608d17860833242c065eeaf5f0c7a94a3c2a3e0e5f0c34fcb0ae164d1fa0913cc179a16f50f5f68f8660ee09f305498302c2d160a8d0fca6778611a616d304498564c3e260cf30ef98818c4e6595e18ee8bab843ec208e10f18824c4172e16570b008340501821e9d6770823d42ea208d30f698224c172609cb0f65afb83fdc31fd52e746fb8672c242fb3cb182994cdae0b42e770c7f3415ea5a130ba88255411a61ed3217d8224c17260cf304e587b2ce2519ae18efab6483d5c3085d0ee882b0d074217310f0f8227c3fa20a3105e18208c15ead8615f30a4d843d4aace0f670c7964ede1ace1d3b08224c3e2609d3049985fcc3b16df6123c0877cc17e6159305c985b4c2d960ab3148fa838411a21e4105d49ceac168a1e8306a1683862e8a0d4506a1876a43d060a28efb0c7e9414ca1f151b2083524c8d673ab23f587ccc1526168b054669d8611a617330f798332c182a8b6105d487904d0aa1db50ba862d861a8a0b450fa8876d41a8593618b4087c4c192616930ec98224c15261e9305c98294c11a61ef3040582a2c1996158b0ee987fcc109696210f8a8293552c216a51c68829947881a9618fe683054cc920a650b508d90582c21e6d05468595382c3094305a1876d4e495be61860087c442ccadc610b52ac985d4c2089306a98234c2e660ccb132885d442e8a0d45040882d0c17b20ba8f530c2c2c1116098b0b9a829342f69b2618fea8e81c4fca3c410f7987a0c11260b0b044588b8bb8c31fcd1e248d3247e921ef30ef98224c2b2616d3132885d141a8a0b430ed482ea43ada69eeec30d053c1002c6c10af787f54c5ca20b73cd087bcc3be60bf304498564c1726160b04c58762c2da60ab306268a47c139ecba106009ab75574208bb0b15828ac2dd60c412345825341722158505046ae86a89e0beee5d0c5a0418ca376f0fe688e8c2daa08290ff69cbd43b5183a18ee882b0d9342160d0f068243418fe1d7f0418858c43b861fc3406082bd4a1a617694cd0858fcd1ce15b574d0666863faa6120f4d0c58fc2c9a76d2e4d0e6a843eea40a7041685b0ca022b6a105ee87f747a421e7b04bd858ac12561d6b0f8d831c4f14ef6a184828accb6d431dd10fe6b1c84a62e0c010f5287f54cd821615118e9ae2b3543fd210600bfc85e5428aa184a68a783e543082d0b61b1b05814209fd0afe877f417fa1ead045f87f5415ea1dd133609118460ee0bd10f0482efc3be60bf33d4aa1c842b260b930be685b4c15661e8d0fa8856a418e21f6f068882f2416d609b9049585e6b81430af521459005bfe433d210f3d875ec16f6162b0f95832ac3ad616bb043585f34179a0961047888f638e43ad21298b61c86192a08bb065d858ac12561d6b046d878ec18e21e8d0ed2832d3a643094d05e6822ec2c56093b1b74855d3fa430af55690a3484a62ec6c1045f6b4863faa7d0b1b31634867a4209bf0f3d875ec2c561f2b0eb585aec2f9a0bcd0f4688f63b24380c11db0ba48613761dbb6490c58ac165608bb0bb585bec179a6d2511ec684863ffe0bff0bff8215c163e175f0f3f87bfc13fe306b431087a7415eae6215010658863faa231cf310c2d04180258173db361887c782) (ReplayFast.packedGroup 6 0xd5898b618325444f64fa10f9e85cdc2e461e5978c485c65d313d481063e82adca16e7908f8c4c22dc3d6e16850b12831e4156ec08906249865c2b3a1d8b05c59044c11260a930b99834cc14521ea8eb44c23f4bd9e1f7cf344c20043ffed7090bb0833843ece1fe70b0b85a5c2f2e1f97062b8795c12ae0a270b8982cd415b280c139c4ab2242c420d174f98bb227e1120896d644c20b4112e459b78448ae041a2ed1f10b8b85934179a08bb0b5d858ac3e560cfb6bc8875ec2d5a0ced23847c22613761dbb0b1582cac117616fb3695702274b027faf639887d449946fb310449833042e661da90ad482d1597a1d7098fffa57c4184e1e27065385a9c174e086706338299c2cce1e670b89b0c242c4209a70f1a857d5fb62e9217f0470c27ea121e9d6684a34243c6afdb15f047b42615861df97804734262bea8d09b8198269bea13fc090f93b78244b4eb9090f1a9fc85a3e209a6fc84c5a3412c5b909fed8ba485fc1209a768f882bd540120c5905ac87d642e4e0b272f2090044180270e6ff04cae057c13da010ed377827c4129a09067a931ac114e6a57063c9fc3c18b21e590b2ca7cc4164e172704dd828142d0a237ecd04c269c11eab6a1062c82d643eb217270593a8ac490ede2098bea878d4fe42b1f104d37f027a01209a70f1a82b0c2beae9214f988316416b21f590b9382c9c3bf23fad2f2085ccc11666161044987a4cb54609cb0bb99e58de013d4811df687d13a01309e54004b47c540137f21057aada8300130ac3062c82d643eb21727059393edcccc21df91fd683124bc8217330f99822ccc2c20893054987a4cb5460c53041985acc2f66098b0ad985dccdb5e1de105f08cd0499461681307f823d418a217c905d087b043e8a1e990bf8831942ec6084ccaf8c7ffdc3e2295b35909fc84166a162105ff8215c13ee0b1f0baf87bfda3e1f1f185b48246363e308f53be7747c610ba0af53bf5787c6c802082d0b6187ffd48a284f1747887dd54de215fd0efe85ffc15b2b6f185df8ab05a6422f39063869bc63ffee2710fffa6bc413fe0ad9469066bc755e287b155d86abc63ffee4f1056cba485fb6215bf2a27822ec1576162b059582aac3db60801041687ffc188208e5048a8569414da171d15f587703c9e31fff16a0a7cc5b2a184f18fff82bdc13ee0bf77938821dbd1e3082d0b6187ffdf7620bc10410a75c419fa09fd0afe877f42cae089f066f875fc2bfe17ff061f9da8c15b21f130b498764c11261e9305c98332c3b96084b30cb984a4f2c60bbf05a1857d5a642fd710fd7895042c561d6b063887a343c22c1b0feb8c7f3415863a3d29d7675c63ffef571048b82e5de4e20856fab8c7ffd8f62ea7173d887ffdf2e287b155d887f7bf2e31fff0f4ebc5c5dce22d41056c85d7c3cfed170f8b8c277c2d3ed171bb5187c4c2d2608930f4982dcc16960ccb0ee98772d64e1ee718fff8ae0417fe175f0f3f87bfced46a5810f8985a4c11261e9305b982d2c19961dcb41387a9c63ffe1e1f058f87bbde4e30ad947e86c9c63ffe5aa34138b89c63fbe17df056c9683b04e31fff4bd882ffc3dfe09ff056187ffd72a20c59056285714178a175906ac82b3c2c5e79630adf82dbc1686544f0bfe822ec1976162b0495875ac17d61d9b5bd8831c414e22f01044287d1417461df90b0182ebc2cda1e1104e487ce36f6308b104a690a032f630ad96f9879ec613fe0ad9305b71ec62bea500ec3d8c2b657d61fbb18fffb3ac43d3acbb1056cb4ec357631fff61d872ec63ffedeb133d1b76c5a76317ff04ff87f7c2beac3b1da28856fb07632ac137517f6c61456c9210695776c6105a16c35f58827f42bfa1dfd044f8337c3afe15ff061f9865d4b021d8b04259218c11260b9306888234c3b2615f5046882784d01e0bbf7e1887a35836317cd0b5a8d2841975beb1b05ba0303bd631fff05cb8215c2cae80c0e758fdf4415b2e6b1048b82e5c2cae8fd0f358feac412be0cdf47e885a7bf563eab1067e877fd1fa2083ef558e8cc57e621eef04ef82f7c187e17df119ba0ac5f661a2b1b3309c584dcd582b1b92fb1cc4115e0a6f063caa2c42b9e165933309403ca3c208d10f2087b7c1752173304498274c408216f12a27ba2c6e2ca25e0d458c5a142e52a0b10b158246c19361d994128835a341631e5b0b12828142c0a4a76df98fbcc58461df31b05ba3f433e632b8140607bcc6105a16c30afe877f465322ac10afab4c842f9a59d105df71cc617c27faf04687ecc62d020c930ec982a4c17260d33042587f3470d2e2d10b0e828a42cb272b2d198c2d04180295317698b34c4113e15ff62987b4c63dde0bdf6298734c7ea621e1f47e87d4c61002c5310b6ea40c32a630c7f0ebfa3f4413bdc531d09885f2419828931392f87d44ff5e9fd10f2c9c7e31263fe3140989c97d1fa21f513fd7a00c34263ae31061fa04c62fbede30ff18c7964e3f2d830ef18c7b7c100216f541e86b8c63ba2a8310b99832cc1126159304e98272c2da616cb2d5187d4411a229a531918344413c21f3105389e58cc2520b43064185ff5f862c231c7e8857d51a41fc31841685b0c3bfa0bfd0fb787ebc2bead321063c831c43ad60b6b0b15824ac2b36179b069c823141571d8318bb4879649a0a4bc4d418c76a42b5239ed0f2c83514168ae030c818ceb650181e031e5e8a7f451fa280318eb7876bc145e8151066767f46125e1ecf0fb7a05443f5d8fd19794a0303efa31fff05ff85ffc10ae0b1f0baf879fc3dfe09ff0fef9c97dc9a2fdd105a0a4f4397a37faf26518234411260bd9166464f4610021fff0adf87fd507a32b292a277f7461002082d0fff82dbdc5a2aad10b99832cc112615930adf85d4c13a609cb0b6985b2c3fea6e6b3cb187d4411a20b4304488278417c217fd5a289513c2de20baf045d832ec1576162b049582cac14561d6b0f4d82bac17d61d9b0f6d8310418e208e50f4685814122a0af125db833b43d4209c8d568c7ffdf8a21da90ad4879642cb21e4970a878b463f9a16810f898324c98d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c706638265c2b2e1f77060f8287c14be165f0bdf87efc3f4e1fd70444bb0643f8a2901067d827ec2c560cab0ed5859ac11d6301d0ae8827447a663de8f60cf99a41a6a16350eef824fdc7d2301d1a12bdfa4118a8819420cc31c43ad6176b6c0cc58ac1656166b0695b206671b209d0c40cebfa42d2216c304e8859ac3cd6096b0b15824ac16560cfb0ad585eac41f616a2d7f4cd48c2c5616eb14917dfa70fd2162553f4858ac2cd63f82d3f4c75ac74d60c70c3f4c796c1ab6162b0595875ac12d63402d5f4c28ac1a56162b05958796c2ed66a130b1278fa614e21fb9180e82174684a95e8def4c9b8c14421f1304c98224c2b260d530f39859cc3fc2ee68caf4e7ba46a9616050608859ac3cd6096b1061858ac12560b2b048d87a6c19f60beb0ecd831ec3bf617ab06ad858942d7e88e913d9952db3dd3082d04d7bcba4120a0cf105b8857442cd61e6b0b15824ac12360cfb0f1d831edbed2d5690b5f889ec9f421eed04da7cba785d2df69067d85afc2c560a11146170ba64dc60a210f898264c1126159306a9879cc2ce616bf0ff082845dcd215d10fa7859ac12d61ea112e1858ac1656091b16b188a8b51d31dab0b358962b11d316c34b3485a8c3b0a098505b482765ed420d390f1c85c0c1391df698ee8826bc71c62f250b5f828442ba2096b05958356c2c4a1f051d5187d3c3cb21df906248feb4902217330f99822cce2c24fb7044982a4c3d2635013cb1831cc105609730bb987d143de216d9123287f642d7a0c430b71755a64dc60a210f898264c1126159306a9879cc2ce616bf0ff0828442ba21e6b04b5824ac16561dfb06adb39a4135eee690fa787a84120a22a312e17b9a63bf20c491332739a62d8616050b12a59a46b4a16a2cb34c2c0d4a51e669980e8aa94876e3704c334c20b42d861fff042885ee519521609051285b143b8a08255654b66a43efe08ff067f82bfc2dfe08c704cb8565c3eee08f7060f8287c14be165f0bdf87efc3f4e0d090b84831c43ad60b6b0bb587dac11d6162b049582cac3e560cab0b8d879ec3fd60a9b0bcd85fec3b760b1b04fdbd4a4cfee1e9d15c08777c2c420af533f5b47c45dc6093f55d4a6ea42d460b3d2a0b85df3375317bd0ba68869357531fcd06b487d3d6d921e5938fc820bca4a240110fa8855bce2c20b4106008e7b41a2249730b99832cc2d4a08930ac98762c2d96606905568320c2fda08a92edb766a63ffe0a89058487c24184e0a270f138249c194e0aa70b5387a9c174e17a704338319c14ce16670f3387fec18e21d6b05b585dac11d6162b049582cac195608bb0f3d85fec3b7609fb7954878d4fe42e52904d37caa62d869f3104d385885a3e21da70ad385bd42c9a09cd0b4685a8c2f7a21a4d654c201c15120cc6c654c20043ffe8f290ec082e043c421fb104388201c140e0b0705c38311c3e8e0cc70f638271c3b8e1fc7041398ab4c74e5e970b89a03043b561e9d0b15826ed3e621e470b10a24a31e531fff559487fec180e1d870ba38231c2d8e15c70be382b64166a924136e18351b56531fff5b1487dfc11fe0cff057f85bfc132e1f77047b8307c143e0a5f0b2f85efc3f7e1fa72bb3b14a5ea530d350b1a8777c127ee5298b10b47c34a53158d04b1714a7f25216215c947e4a75252b9298eef8c0c452022f2933fb6a4a613ca085d4494c2bd43f9a084352c0b47c4cb2e8e292f95becc43d4a41ab044987c4c12660cf304e5941ab1c530b4106009bc9b6c5316c30fffbbf24141a0d0d058685c343e1a0a970ebb85ddc3fde1f9f062f829fc2cfe097f05bf85dfc2f4e1713059a82b6446b608bb065d858ac12560bdb049d826ec3c76a4290b108577c2bea9fc8d214df29d3f9215df041682bd54b02085d68f8b02243c7e0abf0f5795a043f9e6661046887d4413c20d110b5a825d42e062b62cfe4cae056c01efc98400820b43ffed9c90f1285c943e4a0a170f0b85edc19de16ef042f8357c16be1f5f056f85b7c3d4e1713059a82b656b92c3c941e4857d43d3dc3c9af2482e7b0793d1f12b537f7262d86168d0431832d33b9316c30f2687b8c3ce9cdc98f0282c0df211f5c9d2e4878536b9316210f4f857d4122aa5c98b6d87b6c2c560b2b055d9ee3bb39316c30fffb532411f216f90f7c85f9c102e15b705db82bbc103e091f068f85c7c193e0a9f05539a99c2e260b356b6485bd42fddb6c9843e87e63ad93a6c90b10ab32413dda6c9d16487a75a592172f65648bca413de0af526849371b95933b610ebc826ec7afe2804e964f022415ea2f2904f768b27f992085d26db827bbf9934db704f7b332410de1e7921886b3265e524db6e664c2bd581124dc7268485cbba9930801041687ffdcd1216890ec482e242f121f890bb38239c3b6e1fb705bb85bdc3dee15f70bfb87fdc2b5a0bad04939499c2e260b357ba48588418ee15f536e1825dbee93d7490b7a825dbae93eb4904bb65d2610f60c7b0b15824ac19767b8efda4c5c6c117616190f509523bd69316c32a27822ec197616bb0f5d858ac12561f2b06558326c17360a7b067d87c6c3b360c7b0efd87eac3af6175b782487a75fc9289490bbe82cf42d46c9490b0c87a8474c627a305c187adb92930a1904b0625262d860a7d0f0c82714118a0d050b5187b8c19721eb6ff24c5cdc3cb2ea490bbe90e04107a4fa15324822dc44720b99055b833141271a649af2098584b5461eb76a4082adc18f20938f524c5b0c14faa8490b8c97904c2c25aa3722485ef4f21216a30f4682c1412c60b03055b8feb42e6608b3044987a4c139617733cb1bb423c89316c3063e8849c1ac60be30f5b832e418f22465055b6a126116e1eb70b4287663e09316c3047e87df4107afd8975c4822dc3f7a16a30b318218c167a17370f2cb6e24156e1df90624888e4c32e1d8b0bc58224c3d2609b30f598bf63b7130939066287663d71316c3064a85c642cb28389113d93e843e7a17370b91a0e05d3118389cec485b0bfb1316c352c0b56253b130b3d0b5182f8c3dc6468b0f5b85e441371) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b0595875ac15d61dfb06ad858943d0a0985063885a8c64420a714b3487a8c15e20811041e82a343e421ea50f2a775e62e26a17905138249c154e1ea70bd38219c3ccea5793b2bb15e34af386690693715e619520cd94cbcb1e04639208a6ccbceaae42faa7f21061aaf9e312f3866923907c5e63ffe09ff047fa85e418cde179a12e890eb42f30a89059aaaae302f31f7f212e7f9e6160a2b78df3cc77454732e4791172830842f821f13064985a4c3b260893054987a4c172608a705298354c11a61ef3040582a2c19961e0b04658774c3b96084b18e496a8c84ba501126d09d10cc2520c710538820443e620b517a3cc27c49c861f21244185a83c8f31dd1056187ffcc5cadeb9212e82e74133a1d8b05c585e2c90c60893054987a4c1aa608d30519826cc10e61d7305b987bcc10160ccb0fa9834cc3f661e0b04658774c3d661dcb2d519e58c11a208a7269787c9df372d5b90b409e8f4185208910f52947841482176904f8857c43fca1e693fe587d1412b2099905aa85af418aa08550bd182c8bab73080105a08300410220a7155f483103f3730ac30afc8281498fa40510600831942e8276e3040887f9415423de30b1e85a5416460cd5057182353bd73424b06009fc9bdd7316c3050d8586c12560b2b0efd8356c2c4a1e8504c2831c42d460a714b3482cf410220c01263e6aae63ffeb4b90b6e87b1c2f2e16f7048f8357c14fe1eff0aff87dfc10ce0ad90b89bd2e519720a79402c632e699961ebefa5ce19a43d1db4b9c45c8309452020cfb0b15876adb17184b98fff85ffc2e2616feec5cea2e42e262688f45ce19a42d1da8b98fff8358414cd88b98fffa02e42ffe09ff067f8299d833208d95bcc602e7a272866905478243c15ce088706938263c161e23110b4782e3c1a6e1d8f057a8210c111e93392b9588b943b260b930b078212c84ba50110b7aba2c4d4619339ca9c88b943e2616930ec98224c3d260b9321098332c3b96084b3cb1909741a86fd7105a1654e6cb2e16f52a27a81641176162b2109bc4e43d3a425d39cb995dc82267a3cf89ce38a484965316e89cc336410860af5661c829e418defe398fe682b0c10deaa39067e82bf42dfa1efd0f2b85fdc16fe1dff057f8599def321f3f0feaba8e42f82471b26767a8e6cd465f16d51cc561d24721fbf0b3f85dfd00b217a6c91cc7adc3ede08a76e1c823fc2b2e2b9b327b770e63bce805904df85bd51a41cc398b61ae0e42df21ef90bc38205c176e16ef068f82a7c47920aa6dc1ce40e4144e09270f5385e9c3f4e0c670f338201d1b32fb80c81cc2004105a0c95536c85c943e4a0ca505238785c18be165f05af82b7c2dbe098104d6876b4173ed1d90f4e909743b16178b04258224c3d260b9304698774c3b265aa311728234413c2680f2b53981243e5e09552a279166d52329749502c9087c11760cbb0f5d82ad411fa1f3d0b15824ac19561e8d0502875ac14f60cfb0ad585d6c18e299990b1274767b8b256a730249513c8b36a919045d858ac3ad6093b4b6c88b9416c2386913d08320c47b21e74cb6cd092c18027b66d36cc2004105ac8d90baeb1365f9b21d8905c48239c2eee08f70f7b87fdc12ee16f52a2782aec1656161b0fd47f367b9b2177f18bd7736719b215970fcb8255dd9123ce0c66cc20b42d86a4d904fe857f43bfae258d26cded0c5735c4d984008760410e20cc704e38209c79c2f08905a3723661002af590ec08271c104e5e970ed585eac10d6162b0595832ac1376161b05bd95b5b5eb3e7590f4b85ddc3f7e167f0bbf9d92c46b5e7598400aa9659cb21781067082b843dc215970fcb8795c3d62089761ac9225ccb2e565b0b8ba38a48495c359917287c4c192616930ec98224c15261e9305c987bcc10160ccb04658772c10967963212e8350db8b20b43064185ff5fae216f522cd9e26c2d6a1eb526fa85c5c111a0aa50bf2936843caa17a5043287c8413060d63337e7396774b208f70f7b920b41836161b04bb858ac16560cfb055d9b4ab74b3082d0b618c7d417ba2330d52cc20b42d8609fd0afe877f412ae1ead712cc5bfc177e2ac10b7ab4c850e4279d0ee2cd965c98d622e4f62cc8b94184217c10f898324c2d261d93044982a4c3d260b9306a98234c146609b30f798202c15160ccb0f058232c3ba61eb30ee58212cda45a0598f3da24643af5805984b7835843b561fab0b1587cac19f616bb3695879bbef332b9b244b6de663ffe1dc7062b85c7c12fe0a671835b8463f7330cf10b126ee663ffe0a7905b766e663eba375af5ccc20b42d8683990afe877f5a6421e66e9ccc2e3d273386696a4cb54634733087966cc9965b07331fff45508249c3d4e0a675ccca36645dd5cd99b8b19db031b3308bb055d85aec2c560b2b0f95826ec2c361d7b7ccccf384adadb9998693a19a5433199998b618325474c615850b518258418fa1da1059e85df3c333c19950ccf8265aa31c1998fffa19a42b1dfe99aa2782e7b7d3308bb065d82aec2d76162b049582cac3e56093b067d878ec3db61fbb0ebdaea64122a1e9edd4cc279415ba1f7d047e85b0c173efdc94ee485a8b6533fc990b35825ac2c560b2b067d82aecda49fc999c18857442d761d710f9587eac16c1cc9985cf87a348b360a11055a752662d861fff704c8328c1546082704ab85ffc3cce171305fa82efc5e72329905e690edc5582309917e8782663ffeef190fd8821c4100e1dc72f4b85c4c9655ef198fffadc645202171318188299b6e331fff638cbec642e3e41e1055371c662f4e329911ad7ec663ffedd1905138299c3b4e080d458c72c66192a6f24c58cf560411760abb0b1582cac3ad6096b43408271466f243b6de8ccc2e43da1dd198fff82fd59a323825062b734676a323a89105c90edb6a33358519c2754663ffe0a370beb82b5c3c6e1e0706b38589c166a65c136e18775b52331dab0fd5a24662c561f2b0b5d9ee3ba2330c8905448589bc233329941d868466653217cd17e88ab046dd23f050638678663ffe1f7f067f82bfc2dfe) (ReplayFast.packedGroup 6 0x9d6fb52c2bfc2dfe08c704cb8565c3eee08f7060f8287c14be17bf0fdf87e9c4692a4a50feb62a96520284b9067d858ac3b5626890fff85c4c17fe15c7042b8315c13ee15f7058f85c7c2ebe1e7f04bf8299c46920a375252c21e5a709c4a5840087ffc3eeab2255312b4294108217070afb87fdc124e17137312742963ffe87250bff8771c18ae171f0faf825fc14ceb79911a48a404146e0cfb0b7d82bd42c560b2b0b6d834ac3b76ae04c392c2004105a1713469285c943e4a0a470f0b85bbc18be16df0f53a8c954b0a1e9ed192e0c9415ea1ed6c192c2de56532eb996e92c31c43ad6162b045d9da3c173d8d25f89287ec410e20807041397a5c3b561fab0435858ac3e560cab04dd833ec2d760b7b1e70b5a23e24b9e25051382a9c2f4e1e672f9b8269c15ea162705bca3665ab019e25841685b0dcc4a15fd0efe8328c154609575b786589616f2a118f312eaf157789a6258b7f8331c2b2e08f7050f8597c3f7e1fa711a487f5c74620af576026c897bf8aa225745cb88973c32168ed112fd0942e26ac2505238785c2dde0c5f4a1287a9b584b939906938221d0049f4258fff85ffc3ebee198ca12c2004105a80250b9287c94194a16df04d6876b4161e86690f6bb3265fd3208bb0b15875ac18e2eb996012c7de57d318025c9cc82e3d578ae7c4efe2c7ffc2e0e08e705db85ddc11ee15f70ffb8249c2e26e118f3e2e4e64151e090f0b8782b9cf345bbc5af9ba0815440a0d17708c6af1613ca93c5047c87f9c3fde414f708c64f17fb8a1617057787e7d240a1d9efee2e47142ec217670bf382a5da38af7995ae285bd43e2db5c596a08f384c96e89c5066287c5d938a413734e09a8c41176162b1c9491703938b08b1240762716b1da764b39a78c7d3a38b93990673647161002082d696285a243b120b8906838239c176e0b770bbb85bdd2d898ec58b6182cf414323dc10b5165b17158a0d374334b2b1416ad86c58b618325414c61f3ced62c28143c321e390b08bed23958b0bf5708c62b17658a0b79126d6cb17698a0b56e962ff314180e82c51fd8829e4130d82c5c9cc87c1bf98bd4c549cc87a3c126e0c8f20f0bd313998b0bf54662eca646e09f4c5ea8cad31610f280b8ea62c32a5f18a1f6706b08eec414f216b6fc62e83143eeaa8c51bfc82bd41acda8c5857aa431416f23fc93b2588d6c68e190c5856b85f5dc231a0c5cfa2a9d14102e081f1fe4a151415ad9f45850687a5c14fe235b3b258210c2b720b79053cbf8e42fada7458ee882b0d4a8a1e0d048685a5c10fe157f2cb188d2410f2f7990b1f87f54573664b705a7bb164f47a9d4505a0822f4a26d9d45b1729e8f418ca1f550b058782c11260a930f7982e2dc2f1a545d5228ae6df2898545843caaae3f28b64b71fd8825e4912e08010b61835843b560bab0bd5821ad5232162b049582cac195616f50515820ec127609bb053d833ec17d6161b05bd87cd43efa2ce51093831044dca09c12b928570418fa1de30bba6a91610020ce1057085e5dd88a0d6705bc8fd0415a2166b0ab5858ac3e5609bb0f0dbe663d88b0851043cad2e3988b082d0fffb61142f5a09c704ff823fc18ce1713059a97cdde2f217deec22c20043ffec04569c287e042b2e0c57051385c4c166a5f375a028345b808b08010fff8760417020b210fd8821c4100e0cc70ee3ab2a4c55a171304b0876ac3f56086b0b1587cac195609bb067d85aec16f63ce16b44857d542f21e46e9c2c56d5c70993858f1a8269bc70b0801041687ffd8b0a17250f9285bbc18be165f0faf87a9c166a0a890b89b9615baf21e9ef2c2c57d54b0b08dd7ae4716163ffef185047b857dc124e0b35054485c4cbe6eaab9063b7c6163ffea90504f2ad0143efe0cff050f87efc3f4e16bf4282a5a15117267f7068485c2479c2b68586388998c3b7596858bea858d4127e156f053caca15d50a0d090b849ef2bd50b8a850f4e85d746cfd8a8597bf8c725e909b285c9429984dbd7192859172830842f821f130b498764c11261e9305c98332c3b96084b40bc9d10be90b1dd104d78c3fde60a22e5061085f043e260c930b498764c11260a930f4982e4c14a60d530469828cc13661ef3040582a2c19961f530f058232c3ba61eb30ee58212cb546796340bc8350c9b42ab0505a88204414e2167106389588c3d0a231320286ac163ba2089105e8bd1e3e60bdeb9212e82e74133a1d8b05c585e2c90c60893054987a4c1aa608d30519826cc3de61e0b0ee987acc3b965aa30468be6e5dd7185058fe2828945202aab90ebe8bdfc2adda905f3028289452020cfb0b7d858ac16561dab0b6d834ac3b76ae050b8987e9c3bbe0d3506b06b8163ffe0cff053387f7c52b615f54dcc970dbcc0b1fff7602a0815340a0a6705448a56d6f319a05d102a2814134e1e352f9b628161512295b2f9b87b7d240b0d610b7aaa463440b17a74e028577b040b1fff0b8f82a9c13de9c0594ad97cdbd80b1fff067f87e9c3bbe0d3538bb6d0163ffedd790bff8315c2bee171f0faf825fc3dfe0a6760cc82a2411b20ca9555c85f54fe420a355dccb0013c00b15cd5002c2e1444d1c0058fffa8e642b7e16f567fcb07e452022f7f16b973fe63ba21fcd041687ffc3d3adeb91172830842f822e7f280887c4c192616931c348982c4816166d0576823b411260a930f4993684155a32e706a98234c3de61f530f058232c3ba60a831d1e96a8c175ef1f905e8829c49d42089106389014416a21d6b0502827842c56159b0f9c7c7e63ba21f310408959f416a209f12721707e6105a1fff064aa33e445ca0c210be087c4c2d261d93044987a4c17260b6f06658772c10967963212e82d0ce88650110bfe82ebc61fe0c1b050d858ac12561d6b0f4d8766c11b61e3b0638878443d1a160504da92edc17da1da4c67cc5b0c3ffedeb9317290974173a099d0ec582e2c2f164863044982a4c3d260d530469828cc13661ef3040582a2c3c161dd30f598772cb5460b6f046882784d01e0baf7cdc8c3fc5efe0c1b050d8586c2c56))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa110ae8859ac3cd6096b0ab5858ac12560b2b0f95828ac15560a5b04dd833ec15d60d5b055d8786c2b9a1e4d0b6185a8c160a0af11c6c8fa45bbaa81951148829a3bbab2151049488a43dbab16c30fff8563c3f7294d50b35879ac12d6162b049582cac14560aab0eb585bac19f60aeb063d877ec1ab60abb2b2b9fc8452b6085d6a6a829c43d1a0a110ae6879342d4625c30f5182c14159e0af10f2cbb3843e420a611c6c858947d221f0505a09e5c515aa0baf5ef4bcb54ff9d8ad5aa5bb3723e5ab0ac338b0979049f6e291f171085a04164617330bd087a942d7a08931ec085ecc2f4a1e9905e487703a9abe0d506386535790320a2b0f15834ac2c56092b059587d6c2c7608bb0f7585dac2df6fdb1049ab8355b0aa0c70f06ac5b0c129a16910ae6a80141411bf558fff8309c3c4e0ca70b5382e9c14ce16670ffdacd557aaadd95066c8f385362a1dbb05dd879f42afa0b2b06558839c2ed608ab4f4a6cd562c4ea579043c832a419b2cc454d8a82bd52709bd558b61b765419b29b15061a878d50caa166b0f35825ac2ad6162b049582cac3e560a2b0eb585bac13760a7b067d856ac15d60c7b06ad82aec2af61e1b0534859a47fce8e550f46828442b9ace557f3c82bc39cab0c950ad063956105a0c71174f88e7c2b9a0a6d43628327416f986558400a295413a29e950eb5831042c5609c122726295614561e2b069585cac1156162b049582cac3e560cab04d58306c2e36159b042d8796c3eb6163b045d879ec2ff6176b068d85bec13360bbb602ab61563d1a0a110ae687b443c9a16c3064a85a8d4e2a16750ed28240c2d69c0558b618325418e209a157ca82e141812b714d7cac5b0c2c4aab954bca85a8c129a343ecbcac5b0c2e4636930b8285c0c2c221ec90f6882ce4152209d8d5cac20b42d860d050b5182d35072a1fe305be834f410324e96c1cac20b42b7a2cdf4b8a776575d2a0ac50ae287d65ae2a1e8d0508b66542c560a2b5cca879ac125615ab0575b4653732bbd1904007665613560ceb658c7a65614560d2b0b1582cac2cd6176b1a01746561422cb18c8cac2b64166a9b14d0cad8e9cc55a9b14c0cac22c4160a1625195d85e133d2b3ce304007ba56c55a0cc6d74ac5b0c3b4ea0950f4682845552a15d10b35825ac2c560b2b067d8356c157616257f3c85733552b08c50400820b42d860c950ae8859ac3cd6096b0b15824ac16560a2b05558246c13760cfb0ad582bac17d61f1b0efd82aec15e215cd0bf185a8c71b20c410ad082cf52cd209630481829b42b9216e50f0c82da42b321dc0d04af5c547f0616c30b35825ac2c560b2b0eb5833ec15760c7104a6b80136e2b22690ae675c567a7e8418cb8ac59f43f7af1f0d38ac33342cea0ab4c38ac7ffc13fe08ff059a8319b362b1fff598a827fc11fe0c670b89902db662be1150512ab2a56a2a16ff0acb823dc143e165f0fdf87e9d902a67f712f5834242e12b684da8ac7ffc15120c89688c8309c3c4e0ca70b5387a9c174e0a670b338799c3ff6a5792f9b8269c15ea08796ebc78457894a9ae5640aa4795dfcab0150b89ae855ec2a0bb70b77a4e64121df615f30ab18543c2eea150f537985611ceea150493718572732b9990573ba853742b1777062fa4e64151dea158400be055042a084155e2be794181ac21575cc833148d85c215b3d8b4053042b08010416a90542e4a1f250652826b43b5ad41505fab3265ba49d41585fabae65804afe98d20aeaf14704a0c0d7cf27e057102ad519433482c3d578a79a37cf272057d1728fe4c40ac34dd0cd20b56d80aeff941001d0158400821451fca91e577f285c4d5fcabfe58ec082e0527320886f7f2c7ffd2fc9afe5c67285765efc98fe5847bb8893efcb1fff48f2b9f952fcb15f77a1279f961002082d72f2878942e4a1f2504238285c2f6e0cef06af82b7c161e2de10f4fad794140af8e50638875ac11d6162b0655876ac2e361e5b045d827ededca0b60daf2c793c3cb21fb93cc779797578ad9e57cf283034fb61f9e5863ba4e642e1dd9e5d8f2858ac3ad60c71594c8303418eeccc4d8f2c5c6c2b36c1e4c8f2c20b410da0c6d69cc70797578abee549cc9d58b7dcb08010416876242f121f89063b83035b589f6e58400820b5b5caabc516a482f35198a8ec50ec485e243c31dae585fabfa6335cb1fff0654b63943c4a084705238285c3c2e17b7067785bbc10be0c5f0b2f87d7c15be16df0f5385c4d958ab8e4c672fe39418e21d6b0b15831ac2cd608bb05fa9da3c7905f8e585faaca6371cba4a50f6b7639610021fff49b2876043c421fb104388201c140e0b0705c38311c3e8e0cc70f638771c104e5e970b89876ac2f561fab0435858ac16561f2b0655826ec19f6161b0b5d82dec79c208fd6b44857d43c8e4d570adc82de501721e06c9b2c7ffd154af6a55bd28309c144e1e2704938329c154e16a705d385e9c10ce0a670b338799c3ff65f3704d3b3e955f4ab06550b287a7479c209bb0edda36642c560b2b0b3585dac17eadb80d0b2f5994666608fd7b32858ac183608bb26ab876ec165616fb77d27d99619f68d9977d275996105a16ad7432858ac13760a7b067da69951b328264cd32c20042af60b7b0595832ac12d6161b0435829a4188209c11fc48274304cb16c3064a823f43efa67b36b449355c127a2ce5063e820341436161b0ef182f8c12560b2b0ee687cec1ab6fb990ec67a196105a0c1b0f3d859a413da08fcd832c28ac1a5608ab0b1582cac195608bb0f3d85bec17763ce177d2c2fd5ad11afa5ded28589b9f4b15b905bca02e42c4db7a5841685b0c3ffef1a50afe877f419460aa30be38595c12ae0bf7044f8337c3afe15ff0f5685ffdbb4ac3a50afa830fb874b09e55ed282fd43c6dbda58428ad313bb4b96250f1bb369413cab4c4e6d2c30fc11ba2ac1194c85f354b4ad321063869696192a08f10f4682d84175617ab049582cac11b61edb05d285c53e34bb7992f9baaf1413be1647043b87bbc122e083f0b4f8345c2bbe09ef063b88d25494a) (ReplayFast.packedGroup 5 0x1ffb643ab89d417eab354ea7ae25e417ead518f27af83d5a1ea98f5640ab21d5232aca75713a663d7c0eae0f5487ab43d41952a0f50512a81d3a1eb96350acb643d764ea08f6f07ae54d42dfda0f5eb3aa46541a6a0aff04638265c3eee0c1f050f8297c2f7e1fbf0eefabcd41002e075573aa35d43d3a1d7d12f5855f42eba1e7d1073826ec3b76285b0b1582cac13561dab060d85c6c2ed60d1b0b7d87ea55aea897506386b5d7c0ea08b11a3d635d76cea2901067d827ec2c560cab0ed5831ac2cd60c1b0475829a552ea917558ba6a5d61002e07544bacf4cc4bc60ad0d8bac31c42d222a6ac8bac3255c0ea1669053487b24159232930b15826ac3b562512d73ac34ac165616fb1480ad9d6603aebb4eb3ac7ffc17fe15c7042b827dc163e175f0f3f833fc52b6e27505fabe1d394eb1fff60cc89ce5aa31b2758fff857dd232a0926f13ac7ffdc0eaebb5061285c4d362a0bff0ae38215c13ee15f7058f85c7c2ebe1e7f04bf827fc14ce295b5c9abe1d63ffe0a3744bc821e415ea0ca96622721d7c0ea0a25041282a25362a0c67503a781d7866a165ed03ac7ffd1f6a9535054483224d6420c270f138329c2d4ec534c7dac2bfc2dfe08c704cb87ddc183e0a5f0bdf87e9d902aec050444832a55e69ebb58fffbdcd411fe0cff057f85bfc118e0cc704cb8565c3eee08f7060f8287c14be165f0bdf87efc3f4e5767640abb015362a0ca90b1a9a9ed5e6abab56f5a828ac1a5608ab0b1582cac195609ab0ed5859ac18361e5b0bb582eec13a20c711e7087fc462bddeb5fb5a879ac12d63fe7049582cac7525f6b584e8a1ad56c6a0c1b0b15875ac5c460c70c35ac97ac42461dbadd5af4ad44bd6157d0f3e826ec41ce162b0ae8876ac7a65d2b5d474858ac1456083b049d829ed90321e6b04b5855ac12560b2b0f95878ec2f561e1b0b34829a47a66a8b50f9a820b465260bed0ef68598411e209b4d45af20642ad61f2b0f0d859a414d2b6350400820b4188232930ae0878a413da1d7510938839b5e6b1fd7043c82bd59889f7358fffa86552c6a9535619aaf4d4178a9b15438abacd5232a097f459a7acd7a26a16273b2ba25e3166b1fff48ca857dc2e3ea3355c9a828db466bbb9960cc70cd63ffe1f5f48ca87a9b7a6bcd35049382a9c2f4e0c67771a734d63ffe91950afb85c7c13feae34ca9ac7ffc2ffe91950f33714d614ce16670ffdacd53726b1fff0adf87ffc16de1679631a8a40419f6d8190b7d744d63ffe0927055387a9c2f4e0c6705338799c2e2640a1771af18d43b4dae358fffa465412fec6350adf6d8d6100225e30534658d63ffe0c5748ca8289b8c6b1fff5faaa465417fe15c7042b827dc163e175f0f3f87bfdb86a0a3760cc821e4195208d96622a6c5415ea295aee1ac2145dbaa08d94feaba6541002082d541aa7a5413a21d6b0b1583104183609c1053487ea43d3a0aed173f6a0d62d86166b04b5858ac16561d6b067d82aec18e2094d0ae685a342d460b85185f67f563d1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23112bb3baed41952866948ca8b5fb93eb9b15438abba55a5ea15b90be287f15d76a1f755f7ab53d59029bef5f07a832a416f2a6f5057f8231c132e1f77060f8297c2f7ecc450feb69bd63ffe6b216d7aa4655466a0a36ed7af83d4184e1e27065385a9c2cce1ffb66228589ba5eb1fff707ab43d5c9ea0c270f138329c2d4e0ba70fd38299c2cce) (ReplayFast.packedGroup 0 0x193ea0825061288c44aeceebb50654a19a577021fff64fa82094184a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.upC 0 0 [16, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 63] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [57, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 18 0 4 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 23 0 0 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 29 0 0 (by decide))⟩⟩, ⟨(m.bitC 31 0 0 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 34 0 1 (by decide)), ⟨(m.bitC 34 0 4 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 2 1 0 (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.bitC 2 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 18 1 2 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 2 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 2 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 1 22 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩, ⟨(m.pairC 4 1 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩, ⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 41 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 52 1 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩, ⟨(m.pairC 25 0 41 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 1 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 54, 65, 77, 84, 96, 121, 132, 136, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 136 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h54, h65, h77, h84, h96, h121, h132, h136, h142, h155, h193, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b48 b60 b66 b68 b71 b77 b96 b107
