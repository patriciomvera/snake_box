import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109411541508227)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (leaf 94018647187587))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))))) (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42334217805837) (leaf 81000834017453136196747268))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 113811198828687)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (.fork (leaf 118209782145159) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (.fork (leaf 106113677893785) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 131403384938639) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 192)) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 98531217821735768226848834)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127008023044231) (leaf 1646665)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)) (.fork (leaf 128106595147913) (leaf 128107132035209))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 130306960662733) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 121510330785941))) (.fork (.fork (leaf 134704470319301) (leaf 134705007206597)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 135804116164807)) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 1843297) (leaf 53332690018385))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 112434676557187077582389332) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 113039213253971786519593046)) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16846315739)) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4276551))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4243797) (leaf 4276565)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4211039) (leaf 4260191))) (.fork (.fork (leaf 4292959) (leaf 4325727)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (leaf 4211055))) (.fork (.fork (leaf 4260207) (leaf 4309359)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (leaf 4243829))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4211071))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 4505993)) (.fork (leaf 4424077) (leaf 4440461))) (.fork (.fork (leaf 4440469) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4538779))) (.fork (.fork (leaf 4424093) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (leaf 4407723))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4555191) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4506053))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (leaf 4489675))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4424145)) (.fork (leaf 4489681) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4456935) (leaf 4473319))) (.fork (.fork (leaf 4424169) (leaf 4506089)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (leaf 4456959))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (leaf 1925259))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (leaf 1204259))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 483347) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13691543628) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (.fork (leaf 16308830248) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 14698250284) (leaf 15771992108))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x25d0166c8be8852a03a181d8c0f1c0f1f03e881f600fbb136e8bde8f2f03ce814080975146e0802849362d9a1054111c044a0225812900e6a073903a203a3c0ea007560757014080974059b2174a10d88b68c5b507372152587fc0529039e24f4424e8b4db2292a196d197c8662495b81d310e9c8523032e032fc0cc6073d62db239fd0d8c0d9f035e840790a70062156ef81c690c1a073e436b0140c0dea13ce87fce37a08821cf289e913e68b568e8e03c801f400fcc07eb02810166dc9a417410c7cc3fe22cea17600bb20622032301d500a0404ba02cd90ba5086d0f8e8af6050202cd812e88b18840042e830ff8081a097e04bf813041cde075903ad81e340f2d102685d2843622c221d180ecc0f9f03f21117c3bed16088a7f15fe0e6cc2e94220873ba2bea1f72270514890ee714ba090a4574439a01d6c1d9e0ede03bac52a82a4a174518fc852922a4a1898189c064903aa81dcc0f3807dc03f501ff40a040549425d0166c85d2b8bc421b02d7c502607ac493a24f448a4a865b465f219890a420523032e032fc0cc60f9e486421b181b3e06bd16ef81ee50a8850ae0a04454443cb012e80b37138a8a5a453e229ba12e80b3644de85d307a4425d0166c85d28443021b113ec7df4166c0924c52e424e012e885d28436227d913d039dc12ea293c16f01d3e07e50281012e80b36427c421b44e082cd909f127a2c4ae87fc059b1c9a109f188be043603c2c3d6825e81ce00e74075a03ae03c780f22079803cf03c398a00450261ff0c3e10c0010dd435ea198c0cc4450342cc81e550f2885b95a7b127485d307934302b0f8851f8166c0a928529222c8eeea1ff02bddbe4d13a00f4c859a039e01eb22704140489de874942cd0110e174d13a50e6a076303b981da50b35138289cc87d442cd44db82cd8e0a80e9407f189c10e6f03c6b879a1ff10f8e13e43a780f2c07e485df0493463f214b814bc053003a281d940fa407de221822d7c89508600028101e8d5a06844302a4b0ff80fa8901e493a21c690e36865b465f21989256e06d606d781970197e066307afa1bd40df4066a03630367c0d7a062143102b77c0c1a0c2e03db2140c09e684fe42260116022f512950a0436840f4707d6624f81f510a04427c422187a383d1a12490a92c3fe0280910f488f28494213e23eb924e893d11c6a2196d0cba8cbe433124adc0e12865c032f032fc0cc60f5f46d7819a80d8c0ccf06cf81af40dec062156ef818340f6cae67428181130279c152587fc427c47d7249d127a238d4432da32f9256e34da438421970197e0f5f422c01b580cca066a0363019e00df20620575a030b823b41eda090a443c42808149488b287d188af442622288bec121ba86bd433181988250909f2080085d061ff02afc0ac00562074783b3c0f2207e503f501018081205d405d703ef988588b5f02d88e885086d09f2886607a403d183c380f58073c2217a10d80a0509f2884c85b203e881409c6b50ff80a04432d85d343fe074781d981d9e07e503f538b7857b910088810441f0777a1e900f0cd2ae0a024417425e81ce00eb40f1e03c88d8147774e1e8080085d061ff0e2e912fc097f0260839bc0e72075903ad81e340f200f2e84fb05b2039b03abc0efa0eef4280b82a83cb01f903efe42de0f0305d1463f217840bc4064b032601d480ea6077003b881e640fb20fcf07fb03ffc0b360502025d10fa585ba84430f550fdf610721ea924e893d1176f34aaa1b110f5908c0076e21ee10cbd08850d620a928441022183abd0ed285296f93054961b22110408861274432da1975197c8662432e01978197e0663033501a6c0d8c0ccf06cf81af48770876403ba01da90eb09e9b1b42014a43c4a14234f1c076b82e8218f9875c86240312832380ffc064303f8251a9bc14124d18fc90dd031021885185c060d21c8a16f816fc0b7f02e003ebc1fbc87824f4d8da100fe68fef42ce02bb80b2ab1a3470fa2b7c0dac34e7038404079c6a50e350fa6944a451fb7c982a4a7a6c6d082ddf087610dbd6f928a3f02ac81558149c052903bc23bd9381898904307029f83810ae6742630113009ea86f5437b21b581b5e071a038484079b1e415251dfc87ed43d8a14a4167c1ce34291814840f7cb1180f91432f422143578200a17450ac6056402b283b380ed007d007e701fadc93c1d744c4a865b432ea32f90cc4865c032f032fc0cc606b6036301acc0cf00d9f035e81d780f56155c19dfa188116be07a902a4a1e881ddeaddf08760d0bc0a520f3f479f2703d1e9c8f4f5fb6ae3e87ece899f083602679fc5c1d740f56040142e8b0c910ac6056402b281da00fa00fce724f075e03d1012490a9285d0431f21ea4718287a645af8df25147e055902a9814a077ca852903d023bbd4bfc126e4487021b808782fb0432da1975197c900e4300019700cbc0cbf053f01a6c0d8c067d034a01b501b3e05515885a14d01e9e845802590116c191e8aee0f5e03cfd280eb02d42c9076d081ea1ad90cb8065b093a07a8a16ea3a780eda079603f201ff0207a86b6432e01ae85a7e1ea20b64cefe080084926159a10280816088e024e01cd00e700743074703a7c0ea4075403aa8100c101c31264335219ad0cd8866e432e01978197e0663035081ae819fc0685035301b240e769222086e840d834b68749451f814940a4605216a61054942e8218f9851a85d802ec81888191c075603b901dd00f3a07dd03f581ff81ffe064313d1a1ead0c0a07f0614d214a416ee2c646f1f049243c2297f80a4a261f45af816c4851c093e4677219700d6cdd32095cfcbe080085d0613e21034097a097e04bf813040e72075903ad81e340f1c0790079701e640f38f18a84ca852a03a201d880ec80f1e07cf81f401f5e07d903ee01e895a602d3f43e9a1ae90cb8069b0a25228fc0a4a05210291b533820021249841c840c023001cd40eb40763076701db80ee0077302020203c092a092e210883abd0eba854942949093116be0b771c5d0769a06581da53eb0422f09218696c117c85d0610b232fc19fe0685034901a8c0d4c0d770273213958468b55a426409f100bb689af0ec3422a081b211710d8c865c199d31404290853010ec2a7563a4b42260b9203afd4f881d86842c8cbf067f81a140d4606a606bb8139909ca9036426501b193290865c026b0333822e419a01b1e0d9f022e2d0d4310412140ebab7cd4509049242a4b00f081d2419d451f9067883fe8f0e569fa35dd197e0529033c0b56877741525726841f745af8b5000a52077c207b38c182a4a14a40a500a4e20f7907c081ec3bbe69e307aa0924878543d6297f83814b71683c8878343d52bec1613636843e53049260d583bbd0f5207a143d021e8c5f60a5fe184d81e990c00093e4677233bd0cf08679433d219700cbc0cbf03308198c0cd4069b035581ad80d8c06c4065f01aa80da008be60db83d390c7c8f4f57d583cf90a642fd043088911d5b780c7f5b57040042e8218f9296c040e42c4010b0680a140751f5a17d469464d460924ad30169fab40d0d748d775c0aa1970197e06b0033c024f94bf816ce81ec1cf208028493600d9065516be38d31c9a0e359ff3c174518fcc190431303139ffdd063981ec1e8e09248493463f22cf882c285be02e003b7c0f300fce07fb81ea55a602d3f5b4203f790d748d77489d81fcd1fde865c065f81ec90adc059c1feb819a80cf008bf449f211304728059243c121c310e1a870e436b036bc0db206d5038d01c241b7e74a20802c14a441781d700f340f0e42492b4c05a7eb684035d235dd22760794432e032fc1e1e86b6033c0fd1c127ca3901b778eee9c9a103d80ebc414042428bec14bf81f7b03d321ea9faac1ea8716e8eef609d2e3b082703d3a7eb89ce46f7d05494fbd878801e9eb477079f2d1441e7e85031c7d0d21581ee84a61167822f9117e84580226011340b9cc119432e034fc0d4806c6031021885458eb459435aa1984334c10010a9285d042e8a18f918fc865b035901ae80d7c040e4871a8b1c085a042c0329019500c9ab47c45fb014f01cbc873142eda1b580db605e6037401bcc0df2071a06f78c45c695c1796686e124a5a7eb6841681a1ae91aec913b0302019700cbc06b6036081b180d66cffe080085d0455f815800ac20562074783b3c0f2207d103f283f3c0fd40406020481750175c38b743d222d7c8048405a206783ef9819240cb0efb0605080ca1a914b921a9a15ee14be6e7b04924292816c81f7cba215d98214c40a9440af4254014d4117e866a4335a19b50cdc865c032f019840cc606b2035601b080d7006c9086b33ff8249224f9200a8cef433c219e50cf4865c032f032fc0cc206630332819a80d200d2e035581ad80d8c06ca066781a340d660d1e034481b40117c88bf42261023408a6853602768703061fc18f918fc845103d8227380b9c858d42e281834193e36bc422e28b1c171cb6bb0537a18a813ec865209c0854ec141e395d0269813801f1c8505063781439119e405d6032a1b581c5c072a1423041b00c9a85c3031634bf8200a1bd40e4c2a12584b018b809ea8422320125c14a8e04db52cbc12490a928a3f0294814a0149c077d43de23e390b640fbe5d10aecc10a6405340299824f9200a8cef433d219700cbc0663033501b040d8c0ccf0368022f972bae0e2092484ae024a10079157e0e8f076781e440fa207e507e781fa8716e87a445af900907fc83f264292814840a46077d47c729f103de415250b6005b107df21df50a52e092080284936002a1050082a04a3025201d4c1d5c401145af8d09c0b721d2a800c074a439e2b4fd6d082d0343a7244ec0e98860017d5873d9698073c82e8a31f97ff0862606270fff87fc8ffee16be342702dc87f183d62b40d0c007d467ea039341ff4a1e8d5a7eb684035d235dd2276065c065f819940cd40678189413b09ff2a2d7c684e0b6e71893fe3451fbf3e859f0fcf90926bfd9425101d795a7e85250291844ed5ffcff510f52ad3f4292844ed7ddcff410f54ad301b421f2f9c5bafd640a92b0a51fae2b4c03ef632291c7603bbd1e7c8f4e5a3b83d3d68a20f3f42818e3e820d834855fbd2fe787f50853813e20317c08e80513437f237f91bfe86d606d781b640de60732152521c181bdc07305f35049343d0214800f428c6f024009d58583404a54238acd38200a15250ba285f002110fe2c0f4084d2429001bc10de287a1436b036bc0900054406fb81c081c9c5ed608028549429c09f1018be0474166c8fdf50dac06d5037401061298008ff123d0726072f0e99831d415257eda853813e20317c08e82cd91fb3a247d2ec4899e047f812f1625c1e810a4007a14bb9a31bc0900b06a0a92853813e20317c08e82cd90289a5d890dfc84bc036b2a4a83d323bf97c98b40e15ee3f555681afd45bc7cdf2539c80eef57d82180114141d701e3e079803cd0e34d16be3f3e451f83c390a92852502908148c1ddcabd043c621e290978563a167c3f2f45af82dd84c26077c03bf01e080eec078403c2839b80eb00eee03c1b8b79f95a1e641f9e0fff7e193f26425e81e440f3a3f2171a73f1d43c701f440fba38d64b2a8f4740aa2bf0a7dc3040142e8afc41157e056302b2015940e90076803c803f380fd607ec724f3e99479701f940ffc3ee45309a16c808008492431f259547a3a3e5242a8a19a90cd6866c4336a19b97b028534032e01978197e06610331831fc7ad00680068781a300d7406c3036601b3819be0675035c01b240b9c84b01e9ba12290804237a2caa3d1d02a8a18f97d8c8c7f064f814d87da0866c4336a19b9197e0661033181ac40d7006c905cfaf928310c1249117c965f0259017390d708661036408fac67c030fe08008492431f2f604117c88bf4b2f812c808b6045909d784ec1329a85ce5a6f01970197e0d6e491f0196c19dc0680034701a4c0d7406ce034901a580cbc2e1002072323d0ccc0d2f020f0fa856920f8560ba0863e596ca18810c4285d20329817a9731c12490a9285d1463f2f9350c44062606270313c0c500eae03ba81e700fd405dd0b2a8f4740aa285311f2b81e150a5238bc54098f9d47b0208be4b2f812c8329a85ce465f848f80d6205b34fbdb4778200a124d0a68053603e221ed508e80511437f237f91bfe87004380a1b581b5e06d9036d81b740daa06e8037301bb41c1e07160252a7b55169ea9e108d30108c2ba4f9490cd4865c035d0b4fc3d641249117c965f02590f465eb44f695f24c18005b90529a3ef616ce0924863e4b2a8f4740aa2bdf15f00022f9117e84b2022d811640b9c86b646b721ae10cb8065e03308196c19dc0680034701a4c0d7406c303670337c1a5e06c819fd0f82470f23e211f11048f814deb633064fbd719f0d054982a4a18f90a6805320647ad2407c2a8e8f076781df55fa21aa61f7d040042e8218f93c7a040e569f8176d083c0bce05e7830fd0ca6cfda0ba0863e42ec017640ba605d603200190c3c7a7e8e0cd4866c4336a1970197e0661035d01ac40d700b9f42d9a2bdc0c0a07ab1c3c9f5a831f29e8c593638791eeb8f7990cdcbd8143318327c0d9218860924863e445f222fd096405ce46b721ae10cbc0661069781b200c428c9f02768a6f8249217410c7c853402990f604117c88bf42590116c0b9c86b646b7235bd0d70865c032f032fc0cc2065b067701a000d1c0693035d01b3819be06a603640323d67f406204310a194c185e3dae0d57a17500bd805ea169fb3f68200217412cbe858c02b083a3c1d9e0afe02d9b8b78200217414c2685b21eba218004f46387917d8215800ac40e8f076781018081205d405d703ef90f48ba2142c1040790fc4bb1e02c181c6d0e3887e046d781b6430a407100385816247af820994335219b50cb80661093c93ad82492116009640b2e42e7230b80d7090800c413d0c42c58f4a1eb848facb74459547a3a05515eb4082657ab0866d42e313ae824922578096405ce46b7235bd0d70865e065f8198419be0675033681229117ea03111bd04004249282650cd4866b4336219b50cdc865c032f032fc0cc2066303400343c0d1806ba036181b300d9c0cdf033a81ae00d9205ce42580122911bc84020202810187a6ebd2c0fe1063e4647ab4fc193e2db811f5830fd139c0631030d2d074ba5415250f8687f942942d3d8249259547a3a05515e8ca14d00a6404b2178e219707a3849e67700124a0fe087b457d587f98249259540b9c855146b721ae10a64065e0330819980cda2e3d578008bf82002124d0a9285d042e8a31f977a6893f02500f1a50ac0056202ed01fa4080c040902ea02eb81f7cb08b43f021e91766087e242988152815dc3cbf42ac8156c0aa60528052701ef11f1c8534023c8f1b10ca405c61810a116008b60f6e42e721ad91adc8d6f432e01978197e06930356019d4289c848a430681424145c94db4269818c060703cc302f2a18b80c728726472721b581b5e072a1a05b258830e02ffd13fc95400e47153b0f238f298794a3caf1e36218400b1a8c3f4355a1ab10cb8065e0361819ac2488186a0b8c165502e7235b90cbc0d2f03560d8cd0c24513a0a68f2860d8c8d8e46c7af2643644f1b10ca405c61e48a19a90cd6866c4336a19700cbc0cbf03308337c0cea069e035c300d8249222f912bc045b07b7283c50cb806d3063f217391adc8d6f432f032fc0d580675034281635091488cf02850139909c48c3e0269832bd0c603c7043170f1b9542485c30e26072682e8aee102f2c15c00c5c16a20c7c8c8f5da086ce82002174178c2897e04bf813040f3605d570d1054942e8218f977ee86230312018940ba605d603200190c0fe087f553d1aeed429b807ce452701ead6ef694b81e1f85c157766865c06a78597d0b10066b432f034bc0d580a6f4309162282002124978563b2857d4a19700962095f032d819900d4220994335a19780d22050c42ba8132409c00430081d053102a5014c80f6884004200a15257766865c032d81a4c1a9e14db02c401f3918de165f4335a19b10cbc0cbf066f81a440d4006ac033a81a1477f6048a4235814280ad8040e4271216350b1c884e0269813540c1a044c020c21ee10844050302a2013d5347a536a08008486023c09a342874bec177de0f4e49218b4fd5b84913b032e33fb9b42077ac2e0abb961dcea15280f4cbbe41df288a09be4cb6f42a4c174108f2303e1814a197019dc067c034001a4c0d7406ce1a480c4450bb6845b05e70bea061fcef3470f23bb207df01fb56d081e9a0926854942e8218f90bb005d90312018940eac077403faa12950dd086eb436b01b740e4c072e08360bec5149c07ce423c85dc50d26865c0335165f8249a152570f23b881dd423a3c1d9e07bc4252a14a1612415255f60bb861dcfada101efc876b02940b0909d0c3d392e0a9deb1dc70ee5814de8d2f432f019acb2fc184047d6165f4a03a19a90cd6865c032f340882e8244ec0c24045111f584ed9a084ee0d1d1e074c5b42073c830e14f39dbe812495f5284b10259851c504cc124d0a9285d0431f215280a6805321dad0bec16052865c033e01a001a1e068c034981ae80d9c12791a48027385a7e05db4647ad2f00bcc06521daea156c2822875e031815178249a506c0ebc1296092685494767812950dd086e9437521bad0dac0daf036c81b740e4c06fa038e01cb8612c106c17d8a154c149c0f8e423c8c0f87680865c6053063e4677019f00d2606ce0369849e462228c8f422d819481edc93f04318032bd185cd3120924baf0425701250763c07e05d9421971d92412490cd4069b1a0008be83618bea50a842fc642a0018689b5c162c0adc3b1002a4ae8980f6087e245770b1950a500a4e03de23e392caac3ee0926860002c1040790b06071a438da1c710e3c86d606d781b640dba070c0389839780e200e2f037501c2c0e5806dc0252a170875e207bc561e81399131c07b057af2c62862fbad382a4a31f9757607bc42940317c75a407e05d6aa40790e34871c438ea51e90dac06d9036d819200a7406f0037f01c981cbc072c037e8a849578ad73267a81f3c0fc504754e9f3acd486b211400d5890de117f0492449f2401519de865c032f019a819bc0673033f01a0c0d360672045fa23780aa284510d0120779d55015450d36869c434f234f90cb8065e03308198c0d6410054361019b40d9006b91c9ab9858249218f90a7a3a9d03f02e4d4127c90054677a19700cbc06b60359a29b82492162c751284691cc0024f9200a8cef432e019780cca066a034181a04117e88be4229a263809c489ef09b7063e5d28a31fc0c9c3a5a42530e8c80f60ba61432e01ac874f88b8e275f0493463f2e8990c00101e4607818810e34871b438e230b80dac0daf036c839780e6606ea03960e998094a906c1311864d82e8a18d80c6805e54f3db47c835b01b180b9cba5c43003a26831025a19163c12497300093e4802a33bd0cb8065e0339819c8ab5c124974743a43049f240150cf0867a432e032fc0cc606900365034780da08c9e0c7cba3203d82e895744c865c030001b385a0818820d8c8d8e432e019780d1c06ce034881b2d193c227c131c08bf4335219ad0cd8865c032f032fc0d1c06910342a09897d587e283608184c187eb4f03819049242a4a18f96f1e855902ad0156c0aa605560294029380f788f8e42208e5900fc0856e1cc1a1250094c053302348e6480aa2853e053f8e7fc191e86ce432e019cc0d2006ca0315254a8327093b50898089f03d82e76d0d8c8d8e46c7a1b25275e865c032f032fc0cc605c5033881a380d2206750342819b83404209852a521229117c84e54263018a411de045803000e67d48fe86d67363063e5ce38e7290cb80673034181a400914a54a428b018a4193c04e2461fa1318185c39bf733f0671034701b0dce041800203c8621588321c690c1a04c6461939aa2dd1049342e8a31f90c2a39b1436b01ba00e34072a0252a17950c9a85c9031b1c7c838401c4c0e4c0b0f42c3218e50b204fe20c7c860d064f0e67d098c33f84348a19780ce806840d0104e282e8a13d50dea86f646f721b581b5e06d9038d01c240e4005864ef113e3834da1a710d3c8d3e432e019780cc20663035901b080cda06c8035c822fd113ecffe72e03980453f2fa98249224f9200a865c0332819a80d14069b045fa154508a6853e053f826385fa086112693054a029a014c872d01005432e019940cd4bcea6d3286000be30b19cc45c12496d6a395d424a0da650c0018526d6d0492431f2e5090a940533029a014c8127c90054677a19e50cf4865c032f019840cc6066a066781a340d1206d0045f22738191ea014022e213504fb41249726a093e4802a33bd0cb8065e033501a6c199e08be42a8a14f822e411a5277410050ba28abf02b1815900aca0748076701da00fa40fce03f6012e871d68b5f03d2ae3f81f7eb91142428bec15b8aadc2486ea97f8197e065c035ea19e01ade066319e1a19882508113b6d19368403f0a1f8d0b3838ff43000437527a20584435d21c210cb806d6033501ad81c3e08be422c1f359c7e2d0382d90b4e10efc843664a70493439521cad0e5c86d606d781b740dd80ddf03758530053c204a5423f34869a1b342f9c748e2edc6ecbec169562d88575e018001f7e8a3f029102e790b7205c54b07059c6a2f3427039e01eb00f4a07aa03af01ea5c5041e8d6c0ae2ee0b38d46e0802882f039d03c7c0f300f0e5b0283bb96d0838c81a92aeae886ea4f4422763653626b076a07ef81fc5c5ec1eb00f54075e03d4b8a287ef38b783d62e2e5c5c418159dfc4f45c4b44de169fce2890f4885011c3d03ef9712684361c5281df50a4a2fe905cfa12491ade86b8465f819844730bfb20a92852905bb94ab9a13814080a92b88d1c4981e996c0a0efe42948e2590c001e9b6afd29e75b4204ae1758415256f928a3f0294014a4149ce086086c387b03d32e2185f6005b516320eef83000e1f9090a25fe175e0b501147e05b944b505494777a7ac0e60ce055681cbf45a44410010ba0840d025e825f812fe04c1039c81d640eb6078e03c803cb80f32079c02ea8140870728b5f03c32e14d086c2d0356e42b190092487764292897f85a8c86834342a1970197e0cee0336035bc2c9c24fa0a92b83d03bb216c40b64052503c92df250a500a4e12ff01e250f16b4ad432e01a0c0d2006ca16a32243c0a1c943f0c55054942948e0a86e7a1e4a706c1e1a0c7ca53a191f050102cd8e08c0eecb829451f814840a46078b43c4abac40f2484435a6125a0480f818140f248b77163237c9824281495b08ce04c0f020eef4a3503bdc1d5e077d039b014040b3636841c0a24de086ecd5b9758412490c7cb8081c00a16f41d3c076d03f201ff00f50850169f1074203b103e7c0fb607a242808d484a25412490ba0863e5bf3a17600c48062503aa01dc80f5687ce43e1a14040b3625fe1bf80bfa449f4100119de8678569721978197e046b034a032f8a9b4df790e76850102cd8c9b0173cb134430101811691c14080800859b1bea21d98080c040903d22bfa40882b5360800849256c421010092a075d59312d7fc6e5a86735a8c313c9a8a8de3c0f480786039d81d740f4407ab05b70def90972ded20b3605021bdb2ded15f60860019ea078847a7c3d396f6635801ddf2fb0430001001080285d042e8a18780b94153b0f238cf505a622d4a5ba50167515dc2c604567015c00ae205e5420c217cc109c140745e70de44081c865b465f21970197e06ab0354b406821e02279a08417410c7c85011b9ea17600bb206240312832380ea8077203218166c16dc377b03faa12e84f46860019ea26298200a17450c3c05ca02c58dcfc4f46860013398d6000f08b3d41698811044bfc153b16a52791c6e94059d45770b1810ae005710eff017950830affa03dc2dd650d70971143308116d3064dd310b9c849242e2812c04b5e20344b2fa12100cd487ce432e01a4cbb8c40a15d5433be0e228712436b01b640e540e4f08360a0f13958863c42d2b082825c8d6003c24166c6c4e3635025d010010924b67f1b410dc650818049902020125416dc37241ac003abd08822284433a219d50cbc0cbf0333019b179d4dc806278371a5b7584938300043750d74865c03398d5f86c003abe0800b702420582db86e20074b5893219a96a30d2da0adc31264335219700d7410dd0d2da1d350882059c039b2d00834b085780b0b040042e82da5d0ac00562020301024175c0b6e1b7701f810adc07e242ce0d45d203c871a436b01c20e2841214ea94124d167c36e95abf2d8c080f41df5088236b50200a12490fc48aee1b5d854ec67a82d3116302da644b80857002b8812983bfc04184802a24f90cb80cef433ca19a80d56065e0330822f9199e068d035981a2408b889ce1b5e251390b9c8c3e02e282e395b0a84d407c7212112d846149a6ac180030a404925a6aa12505f58be6e092486b646b7235bd0d7086b9432e01978197e066103318337c0d5806750342819b41a7c10d6045f240150962095e1b4ca154509148600046f21428273412490928c22e0924b68b42428b7095b8a865c065f81ad80cf025fe049f2da119fdc7a6c6d08358003c023bfd0b3836836a2f1d6369b706006257074203b103e7daa0414940a4205231a920d4c06a583676477bad8d07bb415256cac8600080f2b40d0e368daf03818d95569b6127445af8196d197c8662432e032fc0cc62c9703630367c0d7a0ef6477fa1e015bbe059c03bca151018de0aee1647afc59b1f8d94c69b6baea0c0810dd427081ae91aec8d77435ea7b090cb8065e065f8198c0cd406c103630b4540d6606780331075659ff42d7c6afe33d41b1d0d36d9f0c43750d748d77435ea757d9f0cd89020042dddaab418f918fe054228fb071a438e21b580db206e50375053000922a7210921040042748d841081a0e6f03ac81e340974361d1ac0877682428149408822d464341a1a150cb80cbf0677019b01ade29e95b0f04415ab1353b1ac2212140972360643a101d881f3e144a48702dc285b7360498552fb082002d7e1081835ff02209a008339a19d50cb80cbf035d01b381b1e445a080084925af8a102c111e04480911045e82492d784223a354616e12bec10cb80602030201a6c4bfc093e5af18bf182a8c14d858ce685a080085d04203010240ba80bae1adb81ef1513a35c3480f21c690e3a86d6036d81bc00dfc0726037e8317c5424840142a4a51e918de053a0507014410a228425204335bf02208bfa43d66bfb20b62153b19ea011046b58066a045fa1145ac6c14c8131c359043000d29d0b6213810a9d8cf50088235a6432e0d6a00fc48aee4b7904a6183f10058249219a80d06068a034d822fd117c84e242a8a227c600c09ef049f233bd0cf2865e033081a040d1204db44e78b6097e84d62c67a810d503f027cac3f1440790e3486d60384043540fc0b4250fc535441abe21df516ee1aa317ee05498e9285300ba14d5186a9a355e1abaa3abd3d5435566ab5356c0f4d8d5c10e6cb5561cfd10f81ab384adc24e8b1260a64098e1ab1043e06ab890dd435ea198c0cc412742277040042492223c089213ba0d14b54b0d1712b7093a2c3182002124908c2046362851f23544e840790e34871c436b01b640dca06ea3e6106904348a19700cbc06ba03670363888b419e15b8c43d60e84076207cf812e82894869b432e01ae821bab446153e052502908148c6a48352c1a980d4a10f8a8ef757588f768f5781cd90e80a8a81cfd0eaf475fa1d853d54a2a26a4a90dd4270913b895bb19483bea1ef15d623e3a0d36869d432e032fc0d7410dd695f0b0f458722b79a11c417c86ec16e467a848220924863e42de83a780eda079603f201ff00f5085011a7ca40790e34871c436b01b640e1006ea1a8001e0516ee9c8a097234fc16e12420c81ec16641fdcb4250fe534f569bd34df42e6a436086ec14940a460781568287c08281347a831f21b391b3c865c032f01a6c0d6c06b3101685518200a1c6d0e3c8daf036e838bc0db8155f0b5904b9611f04ba02cd869742e74bb798ca4b40d24e8865b495b8197178e4d3280c40b4cf486b2d3314b3c1aae200a865c035b34bb886b24e082e741b191b1c865c032f040150d58435a0924845804af027f909a6cfaa0ca285a84e738730822d93a38249224f90c7cadaa0c6934878335219b90cb80663035d01b380d92bb56197cb42e395c174619dc06932a9d2dbf677f05d1463f2182592a42afc1f9e07ea03002ff68249229fc6934093e56c50a7a53d78926e4ae986d48200233bd0cf0865e065f81a50197c33ea4937011e8fbd412490c7c8cee036701b4c24f2093e59f58c8f8f002d8089cc063e82e43431863f241b068fa064d5a3e218b01cbe936c0c7b061d5f47054959348c7e82d8849ac2416cfa60d6c8d6e46b7a1ae10d72865c032f032fc0cc20663032d833b80d1c0693034c81a840d7406c303670199819be0cf7067f01a440d0a06960353019b40d900d3e63b5040042e82a7a408b88402021682bf90bd615b6688c343f432da32f90cc4865c065f8198c0d8c0d9f035eaddf8335219b90cb80663035d01b380d92b77e0800849259e02b49508b4045b0207211345f1e24fa0af87dee5bbe8d76432f0c9542e741525151c72363c142ede19e6898946288b41603352619976accefd678855720adc05b438a105d14577815e00bcab41a0865071a834701a4c0a081462080285d1456f82b7883241ae91aee865c065f819a80cf0c512117e866a4335a19700cbcd02a0b8619361a9e06ac20ef0d4f0356016200ba08bce02f4058d8384271e56e5412c42a8c17390c7c8b8e51639f5c8e94af1c82002b838237428795c54287e1adc8d6f435ca1978197e0663033301a441a5e0696069f2e6382a11ebc8290051a8249218f94bfc2ebc093702e795af89e33413333d51dff06b646b721ae10cb8065e0330833b80d86066603368bad030d478843c041c210e1486d6036d81ca80e50106c612f0cee433c219e90cb80cbf033181b181aee06d05dab04ba26f10492474703b3849f4989445fc124966888a3f054f02a7c676c849d19360c4d05cf410010924b38c42300118408c4049a024d81cd40eb4076303b701dc00ee6040404970ce781d5eb3a20221339986c7a32fc0cea04420917075d42908148c0ec2b1181d7f05d0431f218850c409dfa196f0ce3d0ba427af09cd32e782e829ea165ae792a0ba0b35219bda40f55a3686b646b7a1ae10cb80cbf03308196c0d4c06c80310217e04c4a2bfe0924b37259ba212604c4a865b5304065d8f9d0b73196c4cda466de2de665b1049242e8218f90930064519b1b35c8249218f93e74849803228cd750d8c86c8432e019840d6406b820e105d043102ca2c173c86b646b7a1970197e06ba0353079282edc17410ba427b04efd817410c4285eb1312a196d0cba865c032f01a900d44b6060924863e5996a16f41d3c076d02e621ad91ade86b8432e032fc0cc2065b035d01a980d90050202e8218814c4a0aff53d7903e8249218f965d0852a0295814b00e84074403b101f401f5e07dc024c01914662a8500025d015450d368d3e432e0198c0d7215ba173d05d047af2140865fe0ef743d12699065e433015979876c40bb6862042fc017e465de0aff4d38a173164ac19760faa8b3e3aa504b902a8a1a6d0d3a865c065f8196c0cea06a612ff8123964ce12363b624e660d7ab25d4331ad0a8352235390cb80663032d8343834e213960a04cb6a0ba0863e596f0323d342c86ce42f5819700d4816026572060e05cfa78b995842cf9966448d8d57cbec1757417410c7c86a4435321970197e06ba03670363c0bb6ac66191f04004249218f965128c7f195321010125c32b9195d818850d8c86c8432e019840d6406b83521060e030832b2835221a990cb80cbf06b78363c654a173209740b9f435b235b90d70865c032f019840d7406a003640c998310412e995241ac92e24b79865402fb00f9d2eae8200212490806092f194582e790d6c8d6e46b7a1ae10cb8065e065f819840d7406a0035301b200c4286204307326685cfa56ec35b4ca150d908661035c1a768310a188109741dfa193da1ae91aee865c065f8367ce06417410c7c9df20647a43b00caa0c2f175c26535173c85eb065f8a1210d4606a65b0306b84330819b5893419350a78bc765a7810020ba085db42b6817e02bec100109248461023101230757c1ae90d7a865c033181989688431f90e56b68a0cbc06b3458f05dc5d5b040142e8a2afc0ac6056402b2815981d1c0ece03c801fa00fd8050202a4a14a40b70322744b7053010dd086e94375a166c0dac0daf036e81c200e260e2f03970c8c4645607e1576f31958300016181f7e9f7b4aae24261312c31f963fe1f8e3c4092b74c4b059b190821800097407e3463f2b1801f7e955c435d219700d6c3158437421ba50dd686d606d781b740e4c0e2f03970c534a1a4c6640fc284ba18e60c7f00fc68c7e58ac21ba10dd286eb436b036bc0dba0713071781cb8629a064d431630ac835b235b91ade86b8435ca48d80cb8065e065f819840cc62eae432d833b80d1c0693034c81a840d7406c303670199819be0cf7067f01a440d0a0696035301ac40cda06c8069f016cd0c428620565b010010ba0ad255714898945cac1aaf42e9017ac15fc842d0aed31c8435b219700cb6c65618fcb1b8432702e7d0b9c85b002e283efd0fc6859c02c2a1c210dac0e2e039504fc42d5c18f9634e0c8f4367219700d8c0620461702e7d0b9c85b002e283efd0fc6859c02caa48dc2c2c18f96342865c036318d382c2a49c42c8cc6781f7eb19d0fc705b0173f059c17dea129824f2173a0b162dd718910c64c3f1c1e9524e8b40e0c7cb158437421ba50dac0daf037281c4c0e320e2f024821245598608ef023a011c41f1e87bd42900c58862e88a7f02e7219540c4086c64364219700cc21279434f158782e8218f9191e982f0367236790cb8065e036301a500d6606214310230780bb685f905f786bd028d418f90b940c7f0327018400a6805c40310a515d0c52169a18fcb1434372a1b990dac0daf071701ca80e28314b0326a2e3c0c6816ae0926862c02d32170c0b9c84a542e2afb98f1e88bf881d0493875fa14c97e3c14840a4607614ac70ebf8339a19d50cb80cbf035d01b381b1ebb560f3cb0d20924892f1893219a90cdc865c033181ac80d9297125a069a5d1160927482492bae449f410010924888f0224045e887c233b90cf0867a432e032fc0cc606c606bb81b4186cc2dd93e24124d0a9284a55863a2a380c2c5fca092485514299814d0127c92790969063e453f0c3e90aa285c65f5504e6434221a150d0c865e065f819840d22069d033b0951c285c29f8a40429f808f212d2080285d1441781308098804c503ad03c780f220f2f03ce81e780a92b0e744b702abc0ab8c35e61c08a3f054f814940a420eee5860878c825d0166c5f602d034777249d1256eb0d20b3230ab2715059b17d80b40d1ddc92744a602196d256e06e8432e03c3d0dac06c6037a818850c1a13c609268549463f21ba00e541c98094b054942cd8b40d086c0443093a21e4d0cb68cbe433121970197e066303630367c0d7a06204310ab2d8598085440f1105c10b4d2de10c4310dd429287ce50d7a909725090a9e029281e900f4407ab03c301ea00f4c859a17d8216680c0a07ab03c32dbf97f5863d82a4a17450aba0559031e218f50c6c4ee66118ad0e06b785cd835b05cd820023a3c0fa207e503f4810180b68059b17f8b07e8eff215c027ee85a958c10549583ca29f81f1c8a4e60f130761810211043d2412490a92855902ad8154c0a500a4e03d221ef11f1c8441023c8c18d09641655104ca15450cd48534271b05d1431f2c08508b0045b07b721f8915dc303e02a8a14d06052865c034981b380da60c8f43290c0b4195e8630181c017391ade8cbf033a812290a120a2e42698c0c50c3805e542b8018b80b0c93e20c73069e469f219840cc6066d035ca9e9863f21c690e3886d6036c81c980e584fa613fc8df64a77a1b65811418f9185c06531814051a833520f18269827f91bec94ef436c818d80e462ffe5b7282660924ad310a9d896b8600c20994335219ad0cd8866d432e01978197e0661066f819d40d3c06b80bf7012490aa285ce493ca12c00a6808de0915040142e8a116c1edc87e24577016190ae0057102f2a77f8083084de030e054d50dac51165fc084b917f5014085fe085250f4923a1424921104473a2d160925062c5b8705025fd104414c270b9f46b7a32fc1afe2fe11309a11043034149430341df5203e054945bb8bf4d0abc14c0437421bad0dac06dd039301cb97d8c17453de231fa0c0a1e920c7c8cee433d219700cc6069b03680520114fe323e131c142e2fdc124a0802871a438f21b580dba0708036e044442c2c2bb85f7016160a4605215589047e0b590493438421c290dac06db0374037389704995863f412145b408b5f02d92f8589c685ce85772f30829a0c8f8b2a8551831f249e4191e86530617941e82a4a31f90c90063405c782a3c0c78936d38f9066a53d30549429d811585e3a84f056ef218d0171e04e842aa0187432c433b919de865c032f019940cd406c603598b8f54c4418825d8c07a303d601ea40e7807a503af03c380f4c87aa176383cf95e70901e438d21c6d0e38871e436b036bc0db206dd038401c301cbc0710071781ba80e5806dc179c83d390adc25fe07a7a2bb80b380585421b012490926af4f0252a12b80b90093e4677219700cca066a03630b8f50c4084584bf5040142a4a14ec0b840456178ea16510c680b8f030682d790c42843106c721b250830865e0331810640ccc066e022988bf96ebaee092ff03d3d5e348aee021b0bcc01e9cadd75da705495632a96f50ab6055302ab01c210e12870a436b036bc0db6071a039501cc81cbe0728178ea2e3d772cbb9c63f419940cd4b8f609248f4f45770bbf90d6c8d6e435c2b75c0cb8065e033083d390cb60cee0359019980cda06c81632a49b8127cae3d445fa1881147e1e8604af080c4229c152518fcaee007a72788558ca87084384a1c290ab6055302ab01b581b5e06db038d01ca80e640e5f0394017390b8a2ee50326a18b15e2c17450c680658431ca186c9dccbb4d24dc865b465f219890cb80cbf033181b181b3e06bd0310ab784310418f93bd605ce4310a18810caa06100647a367926a0865e03599e86895baebd96e1214945b8a865c065f81ad80d8c0678035a22b889371e20835b255856cf4b681758412c971ec18f918fe06550d578b9e8249224f908b6b8f616eea2a25d4eade55c430b3e5d4f05d1463f21829754c1978b374182c0c18b17e173e9394035b235b91ade86b8435ca18850c40865c032f032fc0cc20663032d8333819dc0680034701a4c0d3206ba036181b380ccc0cdf067b833f80d220d2f034281a580cda0d3e165b0b8a40800849242e8218f95cac1aad4647a17480bd805ea032a8194c0cac1ea01731a12505cce84a8022681545081cae2b02932b8b40a08051b4216010a445f4100108bc88bf4427845c8249224f95c7a9ea9022c813645cb20551428d0b45c537c15345c5cae2a143d04004249217410c7c8c7f030703278193e061a42fc82fbc3d4a2e3c049f2b8f508b204b104af010390aa2ae2e429001414143c841c3d432e12080104004249212500952844d0207213305c5a2e3002a8a287c25bc150e0a962e2b0282144f8200210a114d47e090a4014160800849257118103908dc894e25ff040042012e10970f8b84d6fbcb84c173e9394035b235b90c42865c032f01b381abc2e0c0f411aad92d18b9f822f2b49045f41001081c841b020e88bf8200218f9173e9394035b235b91ade86214310219700cbc0cbf0307032780d7406a006af01a983d328b3f420d856b831f2b7bd173e939406b7218850cbc0c9e2abb139402e821885173e8d6e4d57a19780bd605ea51032dd7173f05b00f1822e7d2cae98960ba09dbd0c7d2dcb0c430549463f213c109ea8abe4274218589dbc17410c7c86b6435c219700cc206ba036701b200c429dbd0c4113943bf52cb60c41070a494dadc7830020ee8f5b84918d0a10dd865f035dd6e0418b89f04196c0d7410dd5b7d05b23f2f12845a070a4e0f4304925693ab65087ac5684335414d80c222dad0f09082653c40a3eb0335a501d0cbc06d2273d126e4244958591f5861a831f233b90cf4865c033181b180da02d84191f0e5f0328864d8ff782e7d0d6c8d6f435c21970197e0661032d819d40cda126e5ac10cee432e01a280d3606c602a8a30fd47d609ee0f5d14078249217196ad498816a0412495a6e24fa0a8227da13fe06190c4105003d6326280afb040042e8215800ac215f65ab28a9e029282e7d0ba086b646b7a1ae10cb80cbf03308196c19dc06750353035fc0cda06c80310230fd179c2d6445d70b4d4303417415ac08baf169b0606820021249403c2099445fa806c49f497f049f4b550092485021309897f168b410010ba085da0203010240a04261305cfa1ad93fd6550e08028b0e4587a15e8a94410010ba0897e04bf81e190a02138a0a04b44a0a0210dd5a070aee58cb0580457fa20fc10bc103a0a02b4be0a0497f20a04804a080085d042b0015842bf416e4a5c416680c0ab40e19dc8678432e032fc0ce60cbe0942048e849f215002a8c989504cc1068229c1001092485d042058223c089005db4e86045e82e821f90207a90d80bb705050a1d1fef127d0492433501ad8fd24809530fc166d684c1a0c0d489bbe0cb80cbf032d84a11365c1988d38c12e82894ad034d22069b85bb9f23832b0c8f8249218f953ce8b5f1678212780a54074403b201e341e3c0faf03ec81f700c84064514ee2a26d147ea2160a92a9fe166f216f00ea00ede079781f601fec07fd081eaa0fd248685290291814840f80a7c40f972c2d161b215340a4a0523598306e5437321b581b5e0df706ff143e82a4a31f92b12891e431601b951b9e9737436b01b740c700df7038101ca80e5226242f6b0480063785ae8f102cbe940324ec4843c12495962093e4677219700d6c06c6165a062082e8249f831f418f90b9c86552ce72c8c0a38810010ba0a099445fa116408b605ce435b235bd0d70865c065f819840cb60680034281b20081c8620420f2c8d8358a32fc0cd80d6f53d3280f07bfa1ee918de0aee1632012005834b17a090804dc147d113c3d410492425908265080085d0431f219a90cd6866c4337219700cbc0cbf033181ab40d741279467f035780da40685035301ac40d92059e031021885273c102e464f0176d0bf205f80272257e4107c0afe267905c60b9d0c2f0c4125ae4b7b0549429494ab82c5011582c9496b82c34743c3fa417452eb4101e09c087b8d0dca8dce46e7a51990dac06db036e81ca80e1407290836016190c7885f127c90401480b8493831f2b040225884e6432e013200d8c1b3d03102188520360611587106834342a1970197e29f1329b1a16432b186f89218696d617c3c3d167c1d523bbf098e160804e6824929d6d4f541249092804a61502228fc0a9a0525029181485608c1ba10dd486eb436b01b640dba0726038e01cb8203c7c120a9285540a6021ba50dd48daf036c81c0c0df85c4a3c40b0260d068685432e032fc0d7406ce06c790ec95620affc57a02be5077b21f181f3c074103dd2317d52dc100509268549420b020b808c80466025081dc40eea0410020981d811d7c8538062f814450dfc8dfe436b036bc0dc006e607270508d5078111a09268c7e55e80af750a5c0a5e052f8a0343be41005092685d155e7a158c0e9007bd43bf2317c08e82a404389a9ed038a49f08777415255698078503c1839b80ef0877a462f814e018deaf120c2ca8560802849342a4a1745541c2a0815d1a15780ab8063a4393239390dac0daf036a81ba00e340dfe0252a12d456a8247b4289a233c08ec24ee020c23bfd09b809be0274017950c2a13c60802849342a4a174556da2b83436b01bf80e4c063a431da15540aba065a0836297a03c90147a0396212952a7e86d902fe81b600bca899f05ef0144d09e2847602742137020c4100509268549436a81ba00e34072a12e0a129520d8054502418ad500c748e4e46d7837f80a268476020c210d0503e91fe08028493544e8a8490e4c8e4e439421b581b5e06db037401c681bfc070a0252a40780f00ab540289a233c08ec24ee020c23bfd0af096f6080285d144cf826780bca84184240826f923dc15250ba28c7e559ba1898189c0628075701774177e07c443daaa04c0a7004740288aab791bfc86d606d781b995684acc556640c5f031601f09540c317c73fc1005092685495586a112808960753040f810481cfe873d423a014e018de143215040ac410e5086db03708ac4915ee158e42a4a157009e6860d0310a363d197e068551e104800223091f82a4a18e90abc563a18de0549558001eb50f84143214098ab4154f806d6151da1c980aba18ea0802849342a4a174555b285dc05df01ecd50260474029c0ab790dac06d503740ab41094a86e642a2811f41b5e247b46ff0134c0a2684c604cf0139108308685421a032fc48fe8d6f3e69061e037281c900e4c2a9c348b05495409850c855a086d60393018e90ab00480552f04014249a15250daa06e8038109899094a8545023e828f93484aa0a0802849342a4a174518fc85be05bf81d441dbe079807e703fdc1ffc078243e0a1f310f648c5f029c011d0169c8713438a21c590dac0daf036e81b540e04071a072701c040a26899f04cf0179508308c6e047f026f945cc124d123c8491423e840588d3410050a92943214098124134842a85436b01c980c74855502ae841b13c90072c451f21b64086458fe080286d512e0a10c820c4a9e954f894c0437526948e92c73bd2b5aa90a092685494637812002f862a650252a15142e34aa6d436b037dc0a0c79fe0a9286e5039201c98348425f915322156031e497a0e92c10050a92a5f902a2895e40c78841842ae810c8acac124d0a9287ae43dd214e008e82a4a436b01b940dfc0511450721bf10db206ea0252a5300d1fc124d0dd00df70252a5300141c047e0ab205118e7204fa0d1e410050ba2856603dea11d05a7c124d0a92943214098a8990e4c8e4f436b01b640dd00df7038101ca81c1c04a548360151408fa0abe428ea14e02834124d0a92863b431d297a00aaa05580836212953c90072c423e81b64123c851d437e011d0283431f920d813b50c9b063a431da41b13cf6407a0de686f4436b01b6c0e4c072d285906f5437b21b581b5e681224861a5b14ffa32fc197c6d2a0d689716080085d044bf025fc0f2c04e44341a1a150cb80cbf0677019b01adea7ba092492794259989082492a7ad0928972e0924893e42492593504cc10010ba0a9e044bf025fc4b3e139208ac725e53bc8a3f3c93291a02daa9d7831f219080c8a0ef74292a89b94b92124d0a9285d1463f279250a46052114d922df816fe079807e703fdc1ffc07c143e6231bc090005ad4717238bd0e3086d606d781b740dca0726038d81c102306855e02aa018e93dee8a3e462f17b18200a17450c3c299844178130c098a0f1f03cd01e780bbc05e003c521e3152d40c6f0240014790e048703436b036bc0e480726039581820f824124d0a928c7e54c30a45d14bc0a5f07bba1f19500c8c6f024001c090dac06e503930460d0abc51020ba28c7e42f181898189c064a075702efc0f888f9e54b50a04c0900118346e72373d0db606dd039281ca4d25ca5ac52d8296d148ba7cec3c2c7cec77747cec3be47cec3c14124d0a928c7e54ac22df816fe075103cc03fdc1ffc1e49429081f3118de048002d6a38b9524638be0ba28c7e54a3a17900c4c0c4e0627818a00c940eae1409879250a46052103e223e790900a06a080285d15499a130c098a073a078f81e683c928523029081e290f188c6f0240014790e068daf037485300ac74124d0a928c7e54882297814be074503ed079250a4207c6463781200500c87024381a1b581b5e06e50393036b80e3611a6080f04e0c24841d901dbc1e7a3c93291043f4079250a4a0523029089f1c3bf4a20151ee875007fb040f50d6c8d6f435c2490d0cb80cbf03308148c0a4206ba034281a980d9007c043e5a1881515007ee42c02a2d857fca2a83c92852302908a2dd15ee259f0200a124d0a92a8d20d52a112808960741473fa31bc090027e94ac72317c3c400546055781570503c873d4393239390dac0daf038101bd8147c84f0426981318272415250ba2875302ee02ef80f9a87c2462f811d018de04801401aa04c0a72091e4ad5a1b951b9e84c6036b01b7409c8870203948134c0c748555147d1394515f040042e8241610bf0085f02eda17b827244de051580fdf51572848173f074a4f95074403eca88e944e846983e46901e438d21c710dac06d9037281ba82980989a0db894a83e0d05d04a2521a6d0d3a869e432e032fc0cc206ba0c3d01a140d901b3a0bb71aa503e9aa2142894869b434ea1970197e065b4de30523029083dd94f881f161abc1686507e2876477ba14942894869b434ea1970197e065b4d971e4942928148c0f060e6e03bd2317c0a928b9f435b235bd0d709243488e81970197e06610291814840ef086ba034281b200ef48ef6429c0188118de0c2e142403bf9503ca83943932393908ea06d606d781c681bfc101e0289a1318133e04e44269944582e829ebd402410050ba2857002b88179508308af6287b0781481ea1494921c1c680e54101e20f104014249a1525503c8726472721b581b5e06d50374038b80e3425c146ff01295203c04d302a28120c09c884c6140f82d794b34857a0557a52182e4078082a4a18e90c76865a2ac10474048f21b95217886d602bd038b82d7415250abc14c049c6063a8a5586a8cf91c3ddd18be04740288a1bf90dac070206378120028ec78102edc124d0a92861e0637812002f86091e4372a37391b9e86d6036d81b740dd00df70381091ed0e4a07290252a134c0c76a5cd4272218210ab056b23c4004014249a152518fca7c713e52112808960741473fa1cf518de0c5f0ac7214e00abc055c031d21c991c9c86d606d781ca80dec064d4279a18340c2c06214ef5874c8d5281ef94f881f220e900f8f43dea12002f86563a0802849342e8a1308098a073a078f81e310f148c5f023a014490dfc8dfe436b036bc0dd006e64df90b9f42e8235bd0d708cbf033081a980d9079e60ba09df102eda188121101aea0ba0863e42ec017640c4406230312018940c8c0c8e03ab01dc80ee8079d03ee81fac0ffc0fff02e9817580c80064303d5a9c794e52277d45af89e114f0605b81358078493c1214953bf49dfc0b7027730f0926e302dc078493aa89ddd147e0549429489dd0a3549d48304a078452fe010010924893e4677219e14cf0065c065f85eb10ce60683069701a6c0d8c0cbe080d8139909ca85514a41029bd081c850a0217048a8677219e10cb80cbf065f272b8637a5e88249212b809289d3a0a4a05211396878482e105a8939881e110a4a0400424929be00b9c84b20258012cc2caa209942a8a19ad0cd8866e432f032fc0cc60cfe033a81a140d92048a427321885107c04eb028504ce82a4a14a42fe685211316260043e7419a80d066d26086c272045af811040f08946a0d51a71f8a60175a8e529a3c89359274822187f0935309bd1147e05250291814840f0887c343e729c49086c05b84ce726f902dc012492e6e2704435b21ae12e22065c033086abd19dc066d0926093e85cf29c00205095b919df049342530749408e814c00252a11f448f42e7d0d70923e033089bb4d57c9b980f08a6e94dd906850353013994dd413960cda597e28d405b8304b1a750801043605bb09980e73412494d8084944c4304004249298084d86865c032d81b0c4d968cbf034c01a741ade0d8f02a8a2e790c4084b0030d212350cec86610343013992d18139608008675034281239091a84e64272a20f8ab6412490ce606b6241b04411358040a119dca678032e019cc0d060d2e034d81b182f58848e427321545203655b60800a013465f832f80cea068502472123509ca84682ad9040042a4a2d7c4cfa8a3f0a35214a0149c052903e1a1f394d1825fc0814233b919de8678432e01978197e0683034a032f829e214244264840e853f011e429b68693434a219700cbc0673034181a6c0cba05514942050910a14122a4ca426731337a529808821e1219dc865c034181399344813960a4a052303c227c8c3e1c99a54cd485b203f8283dd31ac99883c24152518fca665132f878482d901fc141ee992a090a17b04e9294c08bd821578298086e84375a1b580dba07260397018f50c78863409b7941b821b098bc0f0885b2029281fc141ee263503fca2bb84b7a07f54ef58406c2e220620531f098fd2d0c6bd24bf6574a0a9415d2432e01a0c0d5623820273213952bc640a20924849403fca2bb84b7a16a70feb1d250a60060950a4605210ac787c38f1087f98200210a82bb467ec200c77f020041518326c172432c47a182e74987d24d649ba0924a613049f233b90cf0865c065f819a80ce60cbe045fa88e504cc12494c160b9e4d09a1ae112bc06610336a0998249212c00964858e0cb8065e035b01b180d6625c4173d049242598257cd09c41bc20041249092804a64a8b10e00aa30c2e0b3105d1463f2187817be062c0304217f40bf8153f4381a1c111b5e06dd039581c600c9a85c916bd054942e8a31f90c3c06e84374a1ba90dd686d606d781b640dba0724039301c0c0df8072e0836018e918be0bdf0316014180c10864d42fe8151828e41525149c970e0d068685432e032fc0d640d6f06c7a2c99163862082a28120cbdac9670249c4e042a7620f74b79059c3e6f04014249a78840b0c955602b8015c4094a9dfe020c217200904203443162567863f21c210e1486d6036d81ca80e50106c031e218f50c684eee0d6c859e432e06ad8271a77fc342c19700d648b1e0dd007022b07255d4a93a13f123fc124d0a9285d1431da18f10c5c055802ae8157820d885e54a0d879200e5684a546d78120c2a7e8e2f05ff0b5e8200a17450ac8056603f403e3d18de05ab471728060717c124d0a9286d546d721b610db486d606d781b640db60726038181ba80dfa063c4252a14180aaa4e1e0ba2862e0eff017950af214bb42c321b740b4807180b57049342e8a31bc2a281527436b01c980c76863c4317041b1283605e54395a12950af20daf0241838bc5af411a40a66050d4245214542a8c18f9476c8a3f02a6814940a4405241241a190c0ca424814a710613100a0c3f9290294d10f5807a34a6307d403f8816d5298416d00f4c854943d501e941e1c07a043d0a407918de071a51fda1b5818be065a0393063a925b851383d18124d0a9285d1463f294290c4c0c4e0314019241d5c077503f8a3e7916dc063b439321b580dd007020252a15149c3c124d18fca48845af81220091224ee127ba16f816fe0fde43e0a1f310fe6856e062f831bc0b4c943c0c7724e902e8a93c10bc4075303b881e64f8043c3849ae1e9a08a008bf4254a19ad0cbc33de0802849342e8a15900acc074803b401ef51f1e8c5f0637818ed0e4c86d60374038b8094a84830b5d04014249a4e04496ca4ce4232023380ec0a30b0ed707a1463783d393c8e056e039e0100509268c7e43d02317c0c768726436b01ba00e04072a0252a19352a7e85c10219016a108ec1062490e8c6f1257a15e441ee058642b70f4e8200a124d0a9285d1463f218780b94153b0f23883dc0bca862e02b8018ed0b0c8b0f4393239391c9e8aee036b036bc0db2072a0372038fc1cbe07120836019350b3a85c1030a019450b5085f2429d01190084a23ba0f0c91c60f948f8f03e4a83dcf10c3c3848e085b2022124758249a1ba01bbc04b6094b049342a4a1ba00e0404a542a28a3e85cfa100147d084083fd723e8173f07a30249a17410c7c8c7e51f0a1758175e05f302e9091390d6c8d6e51f4219700cbc0b5f0367033dc191ea027432701140489e244845bf01eb00f4c87aa03d283d391e9ea0f73e7923fc0f4d0b9f42e722d7c091205c50adda42083d6244583088784861fc124d0a9285d143d321ea80ebc07a9039e01e940f4087a14a5c04f1418de0c5f02f2a54700c768726472721b581b5e06e806ef01c082a4e8dfe0252a54510906153f49e7a13f008ec04d0025b22abc289c17450cd406c6045fa227c08a023eb4e4a21938480006204300090100f4c87aa03d481e941e9c87a043d0a3cf90adc13c506378317c0bca863b49f09f3382e8a31f90c4c0c4e3ea30c2e030c01e9947ec87ac03d501ea40f4a07a0462f956082a4a1eb00f54075e03d481cf00f4a07a043d0a3cfd3e0c55ee0ba08c3f42fa0621835b21ae10cb80661032d819b424dc807a0f56063e51dda8f4d0d6c8d6e435c219700cbc0661036701b480d90139e191f23ca02e728f380c4095bb0d8d05d045e702f3c28ae30fe0c7ca3c24bfd219701afc06d102e724ced1de45fec0c7c86c60310a18380b9c9e9c191f05d043c30176d0d7496711aed04004249217414728897e04bf81e19088204e24341a1a150d0c865c065f819840ce206b2033601a741ade0676455b0b9f46b7a32fc1afe181a173e8d6f435c232fc0cc20675033681239129c22fe46c0236e0f9b08e311ab4110445a490dd484c230882e8218f90c46062502e9817580c86236a422085fec080084924335019cc0cfc0683034801a6c117ea09942268227c129c04a80286812290aa284ce0215868b027141ad9452a865c032d926e8f9b0181846cc126e45a3065b432ea19700cbc06c60359a2c986bf235fd0d80865c065f819840cb6066c033b049b9162c17414622926e4220810f00cb6865d465f21981251c065c032f032fc0cc2066a033f01a280d20069b069f81aac0d6c06c1036301b280da206b3033c01a200d520d9f068f88add462c0c3f45e7015b0465e10d74645063e4234814cc0aa2a327464f018440998287e0c7c8c8f4315029fc0a0a1436099a231a444f814d43d6a845e42a8a13d84e7c18f90c2685ce463f8b8e82e8217d0280e9c0c4537139e824928a54222a22d2515b23088d1e84f5862f815b83c8e2d3e0924863e515408b150cd4866b4336219b50cdc865c032f032fc0cc20663033881a380d260d4f035901ae80d9c06a0035601b081afe069e0364843740b9ca2e802452253cfbbc1001092485d0431f28a78453a850402a5012a00a6a0a6e0647a19540ca80c3f42c402f380c0c9eae45f701639145e545a458222a81162a19a90cdc865c033181ac80d92062042e7218f90caa2e3a092488bf514d025382454196d0cba8cbe432e01978197e06c60359819e01b3e1c0f0c41065b432ea19700cbc066a033981a6c0ce406b3045fa8265129c04a8101610e38249218f90ce68675432e032fc0d64066c034e87de445fc14cc0aa2863e4fbb05ce8200222fd4132844d0215840e8200212490d6c8d6f435c21970197e0661032d819d40cda08bf504ca1134129c040e4215848a8757a1494d00410010924a25a435b235bd0d70865c065f819840cb60cee035d019d40cda093e486e8166c413288bf44af01164081c889e020e83d3d1e9c859c0f8183bbd09148522029201e850f40856e0577031bc18be058449f1063b8249284004308a160049f233b919de8678433ca19e90cb8065e065f819840cc6066a033981a6c0d8206c6034681a500d660cbe06bb81a240da0059b104ca22fd08b0044c09c0a235820021235091c842b3c73063e5026217143c8e153b10dc0885c43f41c5d4200217410ba2863e4f4302e39187e8c7f05e7013b40bb69eae42f9852d80bca900e4317015c0085605a84467848a8200217410ba2863e50fd815451e9e9e8605c722bb8187e8c7f032a02f3809da05db4f57217cc17dc14b602f2a40390c5c042b028d01e8518de048340691c5c0c7d063e4e2e010010ba0863e42a8a14c443c886300637877f90f4285e602eda17d017dc0c3f49b22327c09da042b0fbd06138200a15250ba085d1431f287100f408532029a03cf9139c0c8f432a830fd0c1a0bce02eda184d0be60bee0a5b0179513ec100e431703cfd109c063b4281810611c9c8422275904014249a317c0c768726472721b581b5e06e806ff012950b8486820802849342a4a14880a4807a143d0231bc18be063b4393239390dac0daf0374037780e040e2e06ff08635433204a542e1014e408ea0f4e4289a52d80844100e442704188200a1525090605450a9fa16b5096c843202d182abc083084220a27040150c12120c2a7ea034421901604083084210b51138108d30eef8200a124d0ba085d149c081e850f408c6f062f8791c2a76063b439321b580dd004a5423a816a10adc042302b803d39083085e54ef5810c80be614454a03a30b8179c30fe4132848d491f866c824928131096604b0025901718425813810200217410c7c91a60777a166c4132965509a8019a90cd6866c43372482c0aa28c8f432e01978197e0663064f814d80a680680068781a300d1c0693036181b3019be06750364830fd139c05040245217d00c3488de4318813e9080414db09b5054d024921714096004b202e304e040800840142e8218f9234c0f4f4777a2bb80a44052402cd882650f4287a049a8019a90cd6866e46378323d0cb8065e03318196c0cc806ba036901b2418be139e101a2176d08620bee02fb01061086053a2092490dd435d235dd0cb80cbf0335019e0414624fa0e10870a436b01b6c0e5407283c830492504ca12c89d84100509268549425d07e2d0c080602030281fc00e9207d307df03f7c0f2607ee03ea01e480ed210dd435d235d91aee86bc435ea19700cbc0cbf03308198c0cca066a066f019cc0d06069b069f81aac0d6c06c10363019c80d2806b30366819e00d520d9f068f81988412c0efe4294882950a46052103df21f213e0c173702cd844ec3ab208bf4e92811d02980091e4218811f4083084a5420c81298229c82843eb0849242cd964e824921250413a84a84139209b0aa3059b117f063e4fbb204c82cd88be8271249e8285c10010a928525103ea14a0149c07be43e4282103eb084690299812290aa2847a0d01010390992138a08f20a7e0245215450a12046b084f0a2e89c088141409885c5031f281d8e2ec1338271410050924863e44a7814cc09500535053701229091c87be43d8a323d11de05b102e581954187e8588062f818340c26858e4567015b1083204184219880d13bfc899f02f9238f91c7e86d606d781ca81c9c7c123eb0924a0a5c0812c0b36173a08028492431f21714096604b002e30154509148c8f4318814d00f7c8504046f2317c2ee2041903e42106118de04310219818ed16bc93e50e4d0400420e81229329c19d638b8173a0800848a42a8a10ac14fe23de0a9a048809530b9f435b21ae10cb80661032d819b4117c88bf4aad9e8c84af011643c72122e0dac0daf039301cac83cc186422e435bc5cfc7f7c3fde0b9f435b235b91ade86b8432e01978197e0661032d81a840d740cdf033a81a980cda08be445fa7fc83ff6878d2ab904004249224f93f2c095e0d09a122d0a48041d11bd04004ff721020f46449a86774124909280b9f424921ad91ade86b8432e032fc0cc20671033a819b4117e894e2ab304004249217413f54897e026001e34080a0408088aa1ad91adc8d6f435c219700cbc0cbf0330819c419dc0693035081b300d9c06d3033301a2c0cea06a60336822f9117e9fbc424a011a8aacc12490c7c893e4aa7012c80962095e03190684d0aec054d02bf22b3c08a69eb104ef2323d187c32be0924863e4fbaa12600c8a10762ab91e3a173d0d6e435c248f80cbc06610361019b40d900613045f230fd08b6186a26f0557208008492449f212c0091a848b4292023790804083f02bb057e83d321eac0f4407a8039d81d740f0c07a402cd1f7b8249225380950287a0fc807ee481ea4360aae4180cfbac52d8207412a00b9c855146570b8e824924d852ab886ba46bb235dd2276065c032f032fc0cd406b6036081b180d660678045fa59340924863e449f211400b9c9e8605c7230fd18fe184e0f4c87a42ab906040301018140fe0074903c901da4e7747d380fe286050f5907ac486ea1ae91aee86bd431da1970197e06630394219a80cf00662036d81c283ab207f643fd21670f9c41494f24c48d85cfc1404f24c2bb80adc16120b642e7e0b2c85c50b9d0c5e04cf818542f945300f6ac31f90c98075203a99f2582ce02bb8587431f90c96064c03a901dc03a381fd20a9285d14f8b21578298086e8437521bad0dac06d9036e81c980e387b223dc4106c0f6787b640ba286e5039307b550c7a86ea4375a31780c5a06d9036e81c70b74c1b61212c7b3e20d87bda3e0007a643d194ab82e8a31f90c12060a0305818300c9805dc0e8807f48f6385d1863f218f10c7a86340316864d8bad04e043dc686e546e7a51990dac06dd039501ca420d8063c431a018d89b845cac200c1ca90e58872e436b01b640dba06e5036c01bacf6ac1b580dd0071a0f6201005092684904248a11c808e049be0ba286d5436e21b580dba0726038f079d431ec18f10c7a86362e430dcf436e9e77835d235dd0cb80cbf035b019e09cdc17410be84d8a0ba08bce02f489de8239811c496e414d4113e13ba113e1103117f0611267b0b771ddf0b770e6d05d042eda184c0be830fe16ee3abe0924895e04af856dc45f4100124e8102e42722107845fc100128c092740f269a5d8adc8d9e82dc02db877f410010ba0863e482107a080bb68c2f0647a1840193c0b3f42d0220fc2b5c10010924844d04a7010390856122e0924863e432a812c85c7417410bd605ea167f0c7e438101ca8214a147620ca1cb23ce62e7e0b0085eb0c4305d14a33218b418bc5ba6080085d0435b235b91ade86b8491b019700cbc0cbf033081a000d7406ce067f01a140cda06c80310a18813cae860e02eda17e4117e875e427221078817417410c7c8c8f430c830bc3be285ec0200222f90ebc84e44290810b026dc17e057fc490c5cfc4ea82a4c1c4d0e2886d606d781ca81c9c106c031e218f50c5c77fa092484500b2f893e825908be820e840e83b6216701b9c8aee036d97228259019542e4c24fa0b600b9f435b235bd0d70865c065f819840d7406a603641043821b0110c284695ad0ed5056e347d04004249244ec3c2410ec43672367d0da0865c065f8198c0cd40cbe033d11308200212490d8c86c9432e0198c0cb60cee228f04004363277ad0cb8043e021c10ab82e8218810bf00aff4353243385cfc17452a764f92087c4d4e22041b220c7c8621431024e640c201df146178323d30cc49a60ba0863e42eda68590d748655270b0400424921b190d92865c03318196c19dc066e3acb061502b9818b82f9410050ba284c20261813100eb80f1e03c881e511e5e079a0208876ec3b9890dd46bba32fc3ac6867821f105d0431f2767d21f0938a4677219e10cf4865c065f8198c0d8c0d77036801885183c061021cd0549455781570097814c0437421b580dc406f5045784f08200217410d8c8d8f432e032fc0cb606ba034281a9834e204e54db90176d09b005fa0207215a080cc17410c7c9d8b4226075ad0cb8066a0363022fd0c428620493a230780c200cbe4331232fc0cc60d9f035e90e68ec421b190cb875ae09268549463f218850c40860d060f01840185c110108d3a1e210dea8def428181b580db606e8037c81ca80ddc04fd42a902a38151e04a54326a11c40b8612b608008492432d833b824e81a5b045fa755045f443750d748d77435ea1970197e06630335019e00cc40400424924f4428c088bf4a5b0114086d410050a9285d042e8a162c0b6c1ce34300018140c0806020e8e074bd098404c403ae01e440bb686ba435ea74350cb8066304b702abc0ab814c04335019880dd09274036b022fd0dea044c09e105d04e93a3b3c3a1485db44b71cfd8b26849288d31c5b8e9285300e86c1ba10dd486eb436b01b640dba0726038e01cb8e754174518fc85e20304818280c16060c03b881f641f9e0ff602ee03f7d266e859c0ff11d0a3a0506ba432e066a8200a124d0a9284160232011940a5216f2123d05d0425d073d839f20fbe39e91a5d035d219700d60437e0a9285290a5594a682e821e440bb686ba432e01ac00d6c437e39c8739a0ba08fbe081224a002edc15250ba285292ded06d90e2b0549429497428e6085498249a174135769ac90e20a2bdc0adc1c4b0e4723b3c0f220fcf05d7012e83972843608d321b551b5c86d8436b036bc0db206ec06ef81ba829801cba045fa22f9089804580e4b87300252c14a4a5f4152508fc07e24cfc217200aa612da389c19b2203e1ca44a6021ba10dd486d6036c81b780e1006d8038e1c9985fb817f44ff41745203c0586431ea18f10c5c05fe0bcb047120b3175a0bb121b950dcc8dce436b036bc0db606d506df01c2838b61f8a0a9019360a92853b02389c8f831f2323d0c2686ce432e06c182e104ad825d1c8c822e84b68e39a19700d0606b60363018850c409c78493a21975197c865e065f81acc0cf00d9f381f0c7e439501cc89fcc416ca6041741367a04e64d93017b0d644196c19dc06b2093a0490c34b604004249218f928c088bf42e7212c8127c844d025401039085804e54342a32fc0d3a055146571a998200a17450b3805854587a2bbc0af005e5420c217c008aa42b215dc059c0b0b0cbf035885b3836b1446831f23e7c0c840645025d051290d369582432e0690cc3d412490a9285d042e8a18f937341bf94dfd06fec0c4286204dfea110034c41a71432da1975197c865c032f032fc19bc0690034d81b040d66067806cf8703d0a56052d03b203c780fb2049603210512908dc061344b7014a42eb405e602f505d890bca850d031b03dd918be50ca0c7c90f80df0818f937fe323e197e0678127d05d0432da19890cb80663034181af409c685f90bb7063e432a93b08d2201ac02d9c69103634110c7df410010ba0863e4defa15800ac20f9f02ea03ef9203286a44352a1a990cb8065e065f833b80d6406c206b78363c21f006214309a31fc35e862420ba0863e49218696c37520621431026f290ba41b3d42fc8197009ca8cee035901a110cbc06c20309a190821f06e020924854942e8218f9364c1ac842f6017a809cc86834342219700cbc0671067701a4c0d9806910db5a25b812de054c02a7043e10a5a07d90322814300c620f764ac6014a42b1c1f160d8c8d8f432e032fc0cb60cee03428139909ca9a0844b7812e020489adb0db91948820021741086c1b920db3a3c780f221b8d0f27040042e821d901d9e076a492186df10ba41b380d9ea19700cb606b20dc02363d197e068503531ad082e8218850c409b4435c705d04d9306b2136e406214db5a17b021f084e64d168cee83632363d0cb80cbf032d81a140d4c6b2e0c7c8621431026348d19410010a9285d04dac215800ac20f9f05d703ef9203286a442948197019dc10f833f105d049218696c366685d20d2886ce0367a865c032d81ac8368e8d8f465f81a1409cc9a0809cb05d0431026bb1185e05f902e7213950d0a8cbf0d4c989082e821a0c0d8c04e542fc862082e8243e127148cee42fc9a4d8d9306b2109741aec43632363d0cb80cbf032d81a140d4c04e64d7984e5831f231fc0c841b0b0310a1b191b1c8d8f432e01978197e065b067701a640d5a06ba066f833dc1abc0685035301ac421f004e64272a62910a9468460ba0863e43070327c0bb686ba46bb235dd0d7a865c032f032fc0cc60cf6034181a6c0d34067803310139909ca90f80d0885518d4c85ce82a4a17410ba404ca0d6101ef9149e67e20ba0863e4310a188135c685d20d19219140cac649a0c7c95820d642184d28940c2f0360a6198647c10010ba086c646c7a1970197e065b067701a140d4c10244a14a13950bf404d80d3910198a14a6b08272c1f90d5ec17410bb69948035d218850cb86966080085d04265817b821c4103a09741a5d207b0492431f26ad50b7a07e40d2e85cc8d3c06a791d9e079107e786a9c7df435b92b001ae2173e939406b7218850cbc06c20c2705494294852f8294c901e438e25d690db206ea2981063e4d47a31fc0c841a98350510e40925096f087c233b919de865c032f01ad80d660b8e0b99063e4d4086a09271490f84677219e90cb80663035b01b40191e86550b991a5d173f0492431f214ac0a5804ba02a8a34f90cc606b9173f1a700d32012e85cfc160115fe885f0210040e8b0a84008200217410ac0056107cf815f50d4886a6432e032fc19dc0d6f271d12434220010010d6c9243432e010ec855c1ad93488490e0cd4905f22cd06c10c271a3c42ce015b8297c14c048568b0f8832901e831f219082b0404ba2895065c034184e582e8a31f90c3c06260627017740c1018ee0cb8065b24e9040142482108448f411f848f41670587c1b5837ac1005297c1742480f21c690e3c86d6036e81b940db842420ba085ec03070139930f4865c0d07040042072196d0cba865c032f019cc0ce4680a08008cee4677a19e10cb8065e065f819cc0ce4069a065f051c0081c883e340505d0487e863e865f8d778246a55685cf41001092485ce4259824f928e0040e441f01078254c1001117e88be420f1687839503938a16412290a2c23de0800849242308118809143abe0920908e047f04188249217410c7c99c442960152833ba19e446c7a1b2132908cbf033081a140d7004e6481e817b00bda10f928af0492431f218810cac167f0b43040f4ce9c10010924863e43f20102433a40620432b059fc2d0c10e40b9d049243632363d0d92865c065f8198c199c0685033701395117c84b104f7845c8200217410c7c98d14322019140ca40c7f0c932162c334a901b430901b191b1c8d8f4364219700cbc0cbf033081ab00d0a069e02732154512fc04ea0896215800ac42c7a080085d04cab22afc0ac0056102ed03a3c0fa207e507e781fa8080c040902ea01ec132b604e64272a131833168d8f465f81a98203214be1f7d049342a4a18f918fc86214310218340ca60655030c83db90a06194d465f833fc0d04069503530133909b6901907df21114234c86d5436c21b580db206e2037281bd40dd4072c0a60019350a7804f54226022bd117e84ab0336a24790cc208ef034f014610a1015460c7c8685465f835bc1b1e634e0c7c993e0ca4018810caa194c027321a15197e0d6f0b9d040042e8225f82486173a080085d043632363d0cb80cbf035d01a140bb6897e09cd049242e8230780c4286c646c72363d0d90865c032f032fc0cc20d4f069781ab00d0a069e02c4013990aa285ee026502c79095029be0800849242e8263b031fa85d50921863510d8c8d8e46c7a1b210cb8065e065f819840cb606ad0896034bc1abc0685035301ac40d3c04e64272a1545099605ee0265017b4081c8a6f442f8253c20321891173f06f0037a8134827ac10010ba0986f44bf013990d088685432f032fc0d84066c034e8363c0aa286214309a13b445fc1001092485d04203017502f8c18d446c72363d0d9086c9432f032fc0cc20663033301a140d3c066e027321545117e84a802750453831f218810caa173a0800863e4c328622d0c8206420c48232fc197c0670034281a980d5c0d5f0358835dc09cc84e5425f06291080c18b10310a1881193e0551434da1a790cb806610361819b4c2a436390d9086c9432f019840cc60666034f019b80aa288bf429b029b8229c10010ba085db43070132c0bdc04ca02f681885081c86c8442f819842032069e02a8a29b82728846d0a2c85b3831f21a741b1e0551464f862182e8218f930da188443c681e580baa61a20ba09243081e861bd30f4865c034181b1809cc85ec0c4305d0431f21ae80d9c0c8f4a25255090d3a85ec065f81a142734174120c05eb20ba0863e47cf81f900ba80c8f4bd621970367418f9309e184247cf81f9030a40c8f4367236790cb8065e033501a0c0d8c06c40272a18810c3484f9117d06100310a5160a27410010ba0863e44bf01e340f2c04e64341a1a150cb80cbf03670363cc13417412486103d0c178176d183c06214363236391b1e865c032f032fc1a9e06ac03428162009cc85ee0b1b063e435d235dd0cb80cbf034d81b181b3e144a09a8862182e8218f90bb005d903110188c0c4806250323032380eac07dd03f581ff81ffe05d302eb019000c8617f60c01840a119dc8cef432e019780d0606ab03630600809cc84e543102578cbd645a28bff41b10c0041200be1c1a101b1c59da2ff217ac4be3019700d64438e2cda15d24228110e8249212b8092816a72fe304e809e704924bf6a59fc0966173a2f58865c032d81a4c0d8617b603e72120018de17c30ac701f0d2f92865e0348834bc0d8417cb0ac10184c0aa286214b260363d123c8cbf0372a1a140dac04e546fb81c0809a605060a3d098e0299050c820021a101b1c5ace1adc86b84abc958082a4a15780aa814c0437421ba50dd486d606d781b640e4c0703037e17b58bbe84928637814750c748c5f0a0d05fd0bcb17060a53218002f481eae0d06069b036081b1809cc85514310a13ac309c124d2ec486e5437321b581b5e06e806ef037dc0e540dfe0bb8219700ce20cee034981b0c0ff29785081421298094a847e0ba4817202e3404b643e7211742b18853e0f7104924249a12b8094a84710bbc01f3914fc17714ba1812c00c3413af0c410549463f25c692b1285462777054942a2171a853f0518834181a400d8206c6027321885098c061344c7013ac0f8697090ac70317c833c1005092684914248211cc08e2047e047f90178200a124d0e34871c438f21b580db206dd037281ba80db804914248211f811fe1727094b04da09f50549429e82a380a8a07b843e721350517c1005092685d14a5c05bc8092284904239811c40830847c2e0105d14372a373d0dac06dd038d01ca80e52106c031e242a818dc179609228490447f85c8111be106219dc907419df04d4030284e583850b0e862f05e58200a124d08fc08ff0252a5c3c20c4120018de158e024821b950dac0df703810141828ec1ad92ad41ae20dd086eb4a0da1b580dba057228bf08cf023a014343e1c5578b73c12492cbe96550336a59842a8c12950dd086ea4375a1b580db206dd039301c700e5c106c031ea18b80c585ba60ba286e546e7a51990dac06dd0317018b00e3414bb0bcb061a187f07ab424925a2d092816d60b6ea1ae52cfe0663069f055182492173909660551434da19700d265ab60800853102a5058ac0f6896c2432e01a0c1a5c06b602732139514de96ad4a410283c0d28865e0acf81974207410010cb60693036185ab51adc8d6f435c21978197e0661069781a140d900a6f4273213950c4084c9030d21354207412490b9c84b0028c01f392b1c58fa080084924b2fa59540cd4866b4336219b50cdc865c032f032fc0cc20663032d81b0c1a5e0685035c01b2409cc84e542e7218810966061a42a8a1354ac3458852cfe05ce4b430b8e8216040e835921ad50cb80661034181b180d8a59da0d6c8d6f435c21970197e0661036181a140d9004e54310213e030d433b919de865c032f01ad80d66438e0c24101b4363236390cb8065e06770353c0d58102842c40114858fc198409664eb6080084924a5b022f90964045902e7210390d6c865c0cb70492434f234f90cc20663033681ae4117c84b20b9d04004200a124d119e0473023881439094a94820375210390db2084e036c041882492152518fc84b0028c01f3909000c6f024821b95286486d60316037dc0e04072a0326a14180a8c14760c24101b4363236390cb8065e06a781ab00b100451163f161603da2406d0d8c86c8432e0198419dc069e0814214d42a8c13a4b0a410eca12c12492bf605ce435b235b91ade86b9432e01978197e066306770353c19fc06ac0342834f82050858802a8a12a00a66058e4afc813983d5c1ead2b7657de08008420099d04004249219f80d06069b035581b1809cc84e542a8a18812bc610284254014cc099c842002c7216212b721aa208008cef433c219e50cbc0cbf033081b10197c06aa030d2162009aa040e4210010782c74197832ec10010cb60cee06a7840a10b100450045fa19ad0cd8866d432f032fc0cc20cfe035601a140d3c058e427321545084005332b25065c03590b8e832f01acc5c7410010d6c86b8432e019840cf8066d025a21179085049fe20ba407a098c0474062f8144d0dfc8dfe436b036bc0daa06e608d30491825a2197033e4152509a604d504d701ee10f9c85030240031bc0a880549451f24ea4a61c1001081c84ce2ac507ce423a0317cac4c28bd0a3089ae11ed04800637947e829985518a41040e82a8a438032dc54fc252c1a710d3c865e033081b080d9006130c430c6f02a2151486b7a1ae10d728cbf03308198c0d0a06c8069f013990c4284eb0aa3050a14df042e081d08f70915065c0330833b80cda1028422808bf86ff2492c48f4433420041970677451e880f423fc20c41800a53435782d044f4c2e842e7d219c19d60916848e429108f783742506d0dac0570038401c4c0e320726280505220200212490ba0897f026081e340f2c093e453f011e451741970802c512921ba420a0db237da0a928c6f02a28120c51f415250e3493c5436b019689fa453c4207410050ba287080393018ed29ce862c031704f140bca8579026f016190ae21062092686e8037901c081c5c04a54241828f916bc857902bd09bf8249a15250aaa054602a284fc0252c15b1080423de0802849342a4a174518fc94d04393239390dac0daf0374037dc0e04071a039501cc81bfc04a54836019600906064d451f214750c5804dd026e014190bca8418429d0134008ec144e29ce936d288b09ae023d051982e8a1be50df486d606d781c200e364fda0832103a0ba2863b431e218b00c5c106c49e281cad0bca8daf02bc94c4853f011e428c410050e0414c3451f2283c11de04840245210610832237a0ba2863b431e218b00c5c106c49e281cad0bca8daf02bc813740e442ffe1bee07020283051c8249a495c2a4c46990db894a829710c7e439481cb89eb41525296a1746113c22fe0daa86dc4a1da41fd0dac06dd032c818cc0e4c071e277511a6436e24e050dba071e203d054942e8a52550976047e0a3e212410c5c062c0372a373d278a06d6036e817950e54072927cd049342a4a1745290e862e03160506c278a04a542f2a12f008e20636085204918249a152528f8855e025e146884c781324537c14800a6415462864247a14de154628cc105e28db0c7e438d21c710dac06d9039301cb020d8146e0c9b13ae0cdb09ae026a8543831a063a8200a4e0428cc42420a9285290f09063d49c604a58372a373d0dac06dd039501ca483c449d045f41c200e4c072e02c3241b00b5418f20b3c168a21b6363a0c7c86c646c7219700cbc06ce036901940647c146c293410010ba0856002b1058d8249218f90a56052c0aa3072a0c9b05d1438d01c840bca857917ff0c5f0c7505340a170a0e0a23048416bd136c0e290c7e436aa1b610dac06d9039301cb00c9a906c27e506e546e7a1b580dba072a0394841b031d4137011fc4ece080084e64271a10a40880103a2508139a08028493423201194123e1d6208008a7e0291140b82e8a1ba10dd486eb436b01b640dba0726038e01cb89f3c10010a928a3f052701e8514fc0479028d212d1085813660ba085db430321ae90cb835fa0b0c854942e5018b80c7a863b432d016a40b884fde0cb019360b52169a0c5c169a0bca85700b0d062c0393063d8316063d831a064d863f21ba10dd686d6036e81c980e5c13bb0c7308fe092105e5483613b8836b0e2e831b05e582bc85e589b7070a89da0e4e82e8a31f90e10870a436b01b6c0e34072a0394017950c9a906c0319863c8301818042edc4375213049d208028c7e436a838b80e5404184326a15e80904063416bd0c7e438d21c710dac06d9039301cb020d8064d431a063c8316064d831ea18b82f2c18d831e42a3c326c17a02edc1704328c36bc71fc1241147c93a40dcb06b60b9d06c8433081ae02e7436bc0dec13d60e048703436b036bc0e0a072b20db06d60e05061902a089f78249a1fcc0fac12960ba0860e09c20621887c0b9e832a8b9e860f138b830d2323d0d88865e1b3d06c64364219700cc20cee035c043e05cfc197093cc4db43744180c310c154021f093860c4104830a3b108819dd1083173d0bcf0ca1055e0c7910db1add06d5436c21b710dac06d9036e81c980e58071e26ef126a0d7505d1463f241fd20d80636031a018f50bca862b0c9b06db0e5106d60e4d0daf1c9d063e435b21ae10cb80661036701b209a9415340a94146a0bea32be080085d043008180c0bb686ba435ea19700cc6066a033101179117c841a021c040e861fa1840647c1b391b3e865c065f819a8197c126e117d0492431f224f908a68679433d219840cc6068903680273c191e853613bd05a20b6705d0461f01941179e181a0a9291c00941a11302602855902ab0407c0f0684b9098c815b8264e845503d9a49388acc100509268549420c21b550dac06e2037801bd40e1805914256022b9260413c60802881e02da04ba90a9287084384a1b581b5e0e1f037881bd823b0045e4335219b90cb80663035d01b380d9212910809a14a026944a6825fc1e0e255c22fe0802849342a4a2dbc25be07b3422a8115825d884bb0252a1ba10dd486d6036c81c200db012ea083112dc0974a15e896ec100509268418436aa1b610dac06d9037281ba82112124209d24b4a0a0814660adc161608028493438421c290dac06db036a81ba01b9c105a0831049342a4a4b24255a84aa025d822b9094a905b0dc504014249a152515be0424022a04af5097604a5437421b580e104ae609228dce436d81c2821c2161624e8865b465f219890cb80cbf033181b181b3e06bd21d9084f08bd056e02dd04a991b5e06e6038484a942c2c4a20249c1005092684904248a10d409560418445721b550dac1b8a0db6373a0972124e045fa19a90cb806ba0949243743d5446083d5413a421d88600251b05b124d7049342b7048210e128daf037181c34115c84ac0b231085080104ba0926a4944934440186bbc1068207418600c3205db43070c8f828a05058249218f919dc06ce08a9893e8200221bc087a103a0e1a8daf0e13105908310400421e021b82074196d0cb806b6173f056e02c9a1c310e1a86d606d781b540dd006e6038484970249c1e0e0926854942dd0161524aa84bb025e04a58200a124109228435211f05494927014a43c1c11043d5448bc8894227c45fc36bc373410010b62048e4246a11b008f0103a08b622fa0d6c865c035d043748b6c32fc33ac10010d6c86b8432e019840cb6066d22af10c91c3f06b6435c219700cc206ba036701b2087641c310e1a8e1e436b036bc0dba06d5037401be41c3e06e6038481be090dc19a90cdc865c033181ae80d9c06c9222d120503d9a44ec242a08be422c12068335219b90cb80663036701b2421d886002411048d42580b9e8336a19840d7044560adc05b9161f11130ff1040142a4a469d098c11d903c1a1ea923e28a3f0291814840f8487cd44cf014e016ee04184279a23f80ab812420924854948e98437409cc91660341a1a15117c88bf432e032fc08b01174067701a74127c84a80226815452218053d07b7a140c27f447583d54116022281fe20a4a11d3086e91828200212490d748d77435ea1970197e0663033501a0c0cf00662045f222fd09c491740216024f9089a103a08028436025d045640f6691a3432e019a8117c88bf422c011302224870c470f21b580dba06d5070f81be0234e8422020c210cc165c1fe22220152608028445022204188200a124d0a9286ba03d52437423040783422281110083086d5436c21b580db206e5038601ba82224844c022b022fd094a9166425d828fc0a46052103e121f3508fa0b77023a091e829284598117c88bf422c011302224870c436b0387c22da05ce42e282cbc3fc4124d0a9284ae022d812951ede850321a105d046b7a1ae1197e0661034281b208afc17410cd8866e465f8198c0d0a06c90272a13990c42862042fc817b02edc44ec22a41eaa117c88bf422c8113820741718647c1001092490dd08a3219700cb60cee0367043b10d9286630337113082e8219a80d0606c6045fa18850c408c1f02760176d0bf2139208008492435d235dd0d7a865c065f8198c0cd406780331022f9117e844e044f90da8200217410cb606ba0367043b11b1e8cbf03428139909ca898f02640103909b0176e0d6c86b8432e019840d7406ce036404374876416c45cfc15e059742bb8597415b82c9c2b7c20c413d1155c13ca0cb8066a117f04004341a1a150cb80cbf032d819b0081c845a117d066d48678b9f82e8218f90c30061902eda323d1aee8cbf1b3f0cae0b9d049244b7812e049f433b90cf0867a432e032fc0cc606c606bb81b400ba0863e4310a1881183e061102eda30bc647c12cc5c742e382e74217c80cc2bb83fc4197034dc16cc5cfc1978335c17410c0442460cbc1ab2127c8459081d10830d7505880228058e83090406d08a20d8e483309df88658549833086b8865f8d6f8271a10a4273414ec279c2c3d0dac1c220802849342e8a31f90c4c0c4e031401f111f3c90bc024824250248c10050a9286e543732373d0dac0daf036e81b541bfc0729020c218e908e405580a231068203d0473084d065b081d0c7e4836018f50c78862b031a864d8372a373d0dac06dd039501ca483cc10010ba089af04d70176d081c86bd43318662836c81cb0836411f408e00472202f06040bb70491423984188249a12410922847d046f84a5823f04a5832e06c6824002dbc248410e410fc103a0cb81ada0d3c8621433086c8836aa1b610dac06d9039301cb020d818f220d818f60b102c7a0d748d76432e019780d6c06b305c70b9e821d021fc20742af90a928c7e432d01964326c405038e4283828941978345c1b6438e410610bca86dc436e871e82eda197035d423fc24841c690dac1b960dac1ba20920847c094b040042e82160115fe905002fc010390ad4176e0ba0865b4331219700cc606a4036301af415fe86204310a17e00bd6176e0c4085d042c022bfd0ad205f80bb70492431f216f42e7412410922847e023884a582e8214040c4086214817217480bd60576203305d042eda17e409c884e5429184ce8249218f90c8c0c8e127d049243f701f4c49f417450be013460a5215260ba28c0f060705e582cc81848310c16680c0a2bfa083084a5436c21b643754174518fc86090306013c43d9c1001092487a203d201ea0081c893e465f232fc33c410010924865b0677010390fc824fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13824 17919 == neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13824 17919 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 78, 86, 92, 97, 106, 113, 120, 128, 144, 168, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b84 b106 b107 b124
