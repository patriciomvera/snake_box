import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40134925950981) (.fork (leaf 79791760605869319544422404) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269272494218) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 44531361898509))) (.fork (leaf 44531361898505) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080595987) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025421) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 105015105904783)))) (.fork (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 66524816023607)))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59928551710733)))))) (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 130306155323533)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 121510330671253)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 103367511432038939215151174) (leaf 122609976631447))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 123709622509769) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345490649)) (.fork (leaf 141302345490641) (.fork (leaf 141302345474265) (leaf 141302345474257)))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 7718363235) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104664461525) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393817) (leaf 66528440393785)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4276567)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4555197)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4522431) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4522463) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4522485) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 38656098346)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 5538369) (leaf 5620389)) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 48995361355) (leaf 6062811)) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))) (.fork (leaf 54633194075) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff94f1109440e7703ac81e140f208f2603cb531f847da3ffca77484650240039bc0eb00ed643b681dc298fc3ffca75e8f0e03dc01ee41efe07c047c3144b9150c51551ddd5360457f1461408fcd3a8448b01d1a89d43ffca73e8e6e076303b5d0edc0771296ca2c3875754e750fd14c7a1ffe539847cfa3e980fad4c7e0b52863647ff94da8a70e8c0e0607818200c140b5703f634c5d136e0519028b028bc740618c21ffe537807eb01fb41f3c0fff04bd14de40fb2bfd1026e03ffc1df4d15ca49f0a8699b15338299014dcc09b80effa62f0b0e24e281f688be687dc297721978a2728a2f91890fff02f501f441fbc0fd7426e14b890efc8b0e02f10fb682d534c98a69c85ba05bb017a80ea40ede03e883f780efc84dc297122f1813de49c307db3470293254d311e3f4c7aa30a040169a1210541d8c076e03b89270c0ecad143a11d0fff299d03e781f3e0fff24e2942fda2b81f66a65c533743ea531f82d534c7d16ee0c0e03f701370938607dc68ddd0c183a301d440ea80755026e14c9ca5081d220ac54c621ffe087e0737039d80e9c875007538137298bc13701ffe074d03b503f390fd54c5e99f94c0aa6208f1e03e681f381f9e07e924e2d277820034c3108180788a5a305a9698122d7c0faa530624e28fb7854314c0d161c3bfa98e7423a0800d2fb420501d14938a0e8f68aa873882d4b4bd10b5c07d2077db2714a2aa1f6aa5e08a8626278178a971d4bb90ec54a9ea51052e5694201f209cf8c5f34d402197809e9230ea5c4d2840f9104f4a5450fff295094b5d08ca0e6e03ac83b5d1dbc52d824e187658543528487ff94b3d0f100f1e03c823c98938a51560f1505aa47ff94af90b7205ba03a801db41faed2c524e18fb68543146d489b00fbf695fa2c383bf5473e44dc3ffca56007ed03a703b581f3e4cdb454303ffca5448efa4279013d4a39f493ea554876903e701fa8a2728a86a4ef52a543b112714989e9e8aa231462824e194a128a0c197a94f411f9122c0e77a2750c5728db12714a510097a2949a3b781f6cd1cf03bf227be93ac3ffca52050fc0fb30fff294603b5c1f9d4a0e08fcd2894244c6a3a93bd28387ff83e7d1f4c51f10f9351cfa3ef0fff04bd1473ca11cd25628fb82bf80f820efa44f781610a47a3f1a0fd4524a0fb10fff2934149bd0bd40fcf28de0fd687ff949910e88076103dc03e790fa347de1ffe07e907ef146f03f6431b91ffe52562927a19100c8a075003b683e181fae84a00587146cd0cbd462e18dc8fff032103a9c0ee007c628fb87ed87ff94928a11c8b0e03e0d24783a601da41eff45821ffe508e457f02c380b08074e076b01f001f8c865e07ff81e81137c4ee207ff813d0184c48c30d42a6a000d5c8d5e46afb4599a3f299df03310331c0cca394167c0034180d620674033c01a141a2c06bc22678369c1b5e06da06f70389c1cbe07b44d1e9338c12dc050c2906025fd1b7c86b906eb01bb409c44978428f52078200a12a4095c04e54821882e823f231b91bac06ed02710277909dcbb9a06571019c99fc048c46473003514dc3ffca3643d5ea3e08b0e28f8946fca11c87cda36f0524a3750eff03be03bbc0ef20778039c83ab8a288508e432f02bf8160c45f343ba226f8a3b251db42791185109ec400062db04f4246245ea851f841f99a6e0da7436a21dd5a36486bc06bd82eea7a14e518a28651bb28e014724a3914572087c1de2a3745144275fb45808be6865e027a1231233cc10f83bf411f9122c07394587508e821f0eff874703b1c0fad45ce0fd5458218af19860a9c0561a22f44d8923505aa463723ffca3488b7702de01908190c079603ea01fb51dfed14948b3515582d5231b91ffe518a42dd02dd80bdc0bde02f8019100c8a0752076f03c980fa20fd743bf2459809400fb6458701978087c50b3248d2153a8645454d150c515b28a3946110f133472080085a947ff945dd0a480526052701f341f3c87784587142390863190a1ffe5171476383e7d9aba8b0e0ef3515d28b0141e1a2c6065e28b32153812f405601d1f2c951b38c3ffc0fbc8561a1cb0586032f013d235343ffc0ed450f71f9d0431747d0fff99cb0fff025101e201e3c0790477322c38087d423a0800d150420649c7a8a39452d18ae065e027a4661a68e0459a8a0c1f5022cc1f7208fc891603a35129a8a15102821f0eae82c34d5d87ff81f650f920fb603ec01d940fb944ca0ea544a6a26207c907db01f601e2c0e8f026e144b673e413700ac44011802549c51eef49c503ed049880cbd261e08028fff04130209c10fc0e6f074303a790ea8511c64e281d21161c1ce60ac04cfc03a42e51a84751fde847411f90cbc38e72887212241dbc0765475722c3a873431b9a1fad107432201d481f6c8586a1e5510568768748a880a1fa80fb085869d7f50ff286d50c182c302c3e489543ec0fb1261ea1da50f543f401fa80ef88b0e9d7f50f2457f013d1c28d42e8a1cc877e42501436a864411f9122c075203aa81ce5161c50daa0f150daa11d0fff076b01e441f3e065e266c2e39c1ffe0efa686c943290862f4321ffe0afe02c203f1970a28a26028a818d97398cf761fa601aa518ee8cc7035b3f4ba66da2a1a85fc16a918dcd0c142f702f780be050b61f6d4ebf684707dc87ff83f5c0fda0fce283c07d987ff81f050f880f8f9f9b08ba2658015868574157889b08ac602b2932c00efc89ef2855226f83d141e89979e07ad684ea2ee864a83f14027a134810d78509e1fff87b684b7102ca84d3426413ce1edaa1281e8a82c2850c04b701af00dd4135a99d407ad61891058564a83f149a4305aa463723ffca0f08c0e060b81834190e0ea703aa81dc00ee4079603e301f500fdc07ed683da128077fc3bfd13de44d189a10fff27cf141b509f40e86075f81f019a7c0c57199493d4c77743ffca0c2875403b883e380fd8cfd2435e0397c200c4f69666b0efe87ff941610ea2076e07c383f5918ae0efb5dfbcf77832f13f0409b80401423f23ffca0408412043f01108110c08870245039bc1cee0746074f22078090a504344f7873984bd01ce50940503a03a53409c0ac204f427614c39863721538a00886bc03750389c1c5c0e5f0889240180b24476605a7a32390ac03681168701964135e39fa118c8d8e46c7a1ae40d78071927f34fed87ff93f28a0240ed6076b81e400f820f9e062b9405509e9242e1ffe07de42b0ceeb8200a11f99fba84650234811a80eb20ec6280083b398bd64cef43673341036841b801bfc0e3691c54f8502b0932c01d5c8eb744f7811e99f0606ce436823ae90d720d7b1b138d8ac0e3206e11b2fb2cc874151a02741405aa46fb037f833cc8a9745cb853882d521b801bfc0e361d0502a59152e84c2429b3a0ba55813f349a7c4fd567eba148209e5332113de3b9a9fa2c13c44f7877886bbcfb8a6d921d99695e4d7399910ebe03c301eea75fc100111f68fff02048102810fe0440073712bc03a7413680a420a37028e825e8137c0e7a18dd01e027db437f81c6d3aba1e6e0eb727d7039ec09e80fff275f81f064884158418ae0eb7073d93ea09af53bae08fc8c6e47ff827f81d0e07c14242012180c7c06419cd90401423f23ffc0abc4f824232811a41cdc0759075f83b181dae876e03b882b181d9c84dc265813e201d748456267dcbcf84dd83add9f0884a01d5d0eae44f7ce8b862b813727bf41af9921b05661ffe4f6f427d03a180f80b3290777212827a9c1ac51acc8662033281aa00d441a8073990fff045d13d990ea80f8e03f623bf909403a709ea7040042d4a3ffc9ea48947025201ce81cee0eaf03c301e410f240ac6078bb331c0f0489bb269b83b9913df3cf6080088fb676b93d290814087f022003a7e575c3ffc9e5a876103dd03e79158c07ca67a08778871b46338250027bc9e7a852299f14c33480321cb91cbc8e5f4398a1ae41aec06bc06bf01b381b7c0dbb06bb838d80daaf7d21ffe4f1147c383f5977ee0efb4250027bc986690065f2901cb91cbc8e5f4398aa8d80d720d76035e035f87c4e86ce06df036ec1aee0e36036a82ee9ef9c3ffc9e0e8ebe076b2c6e80eac84a004f7930cd9bc8e7b61ffe4ebf03e0819789dd60efa44bd027bc09e834ff07ff83be99de4c0f446d3a1b510d780d7b071b0679974153b021ffe4ed826722c9500f40c0861b388f5787ff932c01df489ef1a7f813d01ffe07a0676e303d11b4e86d4435e035ec1c6d18d21ffe4ed82043112d87abc2eea078c100508fc8fff043f02218110e048a073781d181d3c8751266a82b180cbc074a661ca1ce5094009ef027a13b049d051d8a137c39ee89ac1e8208fc8c6e673e216200b12064603ec339f49d504d2f438aa38b90d7206bc035c01c641bfc3a0a269322a5d147c3a4e4537b1b982af01594158c0fbb665801df1094009ef027a019789d364e80274d4c3984df0f3fa7410e73175ec06a84354a3d597fda8662066383cfd0a240d06033c01a149d1008fa4367334c226ec100111ac3fff0d1e8c73034fe271a17744caf877b0660190c24452497c10f83be411f918dcce2144fd813f813fc04840243018f80c8207bc673621578157c0f7b63e9c8b484bd019789c4e07a644dd83bbd8fa604a004f7938a10a9c4e45272aa159489f8b254079b2be750d7806c603750391c862ecbb2684486bc06c3037380e404e4e045d4d2a82d522ffc65dc8bee4371217100b900d7e03800a9782d522ee83500b9f4435021af00cc406c603750391c0cd84e2b223b8e0f911f4c071054bb01d50d7086be435c835f81b7c0e3704c329e4267fc159465d8c3177a6f49191ef736271b1591f4c96680f7b456348b6832f136c90abc4dcd4563013d09c1c85210250041f91b4e86bc06bb825e868c80ef6669b930e5995e1dd69bce097a2703a27bc087c4cc8608fc4d9831b23bd998728431226ca6a010d4086a14351235190cc40cc70332819980d08068a035a8343c0ce40d660683932bc746c07756574ae8a9734c400824eb831dd6bb6861c759505200291040190e5c8e5e472fa1cc10e6286b906bb01af01af60d7e0367036f81b760d77071b01b5474143464248301309130cc4d61f420774a6da136d90a400660080321cb91cbe8731435c81af01afc06ce06bb81b540ef4c9874cc8823e908f88bbb1f290fcfc415c51020ef489ef9b6704a00ef512b099914dae451f812809a761dea9b224d9a07d721de969123652435e01b801c6c097a0cc88315c930e89ef26ce21488200cb9f197e94bf742b0411fa6cba10f86cee3bda91680ef644f7904f11376479f0f53097a062b935e8930e877a44f782ee8350086a043512351d0cc406650667819b00ce40cce02b08cd7508624b320958134e43d4415849aeccd734218cc39a69e8e9f99ac4e8da0c6c84f204f78e8a989b2bf0e0d40230980d4086a24331019940d5c06b506b3018c1745062aa74fcb6271b15932619664ef1e080285aa47ff814a00a520f7603e703e7d0f92865e03bca1280087c09ef26a6849ee66441980200c872e435c81b381bf6383e42a522ee87c4e858003e631e2511dc09e70f610a3f9a771006667334ae82908e9f6695d332165f8e7d2147e107e46d3a1af01aee0e361d0539f38f193a0a823f231b90b10058990410a4672030f3644cba1329095c227e080285aa4370037f81c6ce8860d7806c606d3837380dd505aa1ffe073c03ad03c3c1e3e079143ca03cbc938a0f1666879343913de3b9e161c3b9e9a0e8522065f832f8938a0f16661a3625862b91e786961324a0d720d7b038c81b841bff238a172e2dee08029fdb08fd07519389051809303328d9c3410010b528525029302938149e07d002020203da144100508fc84690235023dc757532bc7a18b38609304142a3c68e5f821f0efaa66cc910836721b410d720d7b035c01c640dc23a0a7d9d0fff227687d982af3d3087ff927143ecc13e59b0c16a50c6c855e05631332999608bd605eb81978178c3f2e180d0fbe05e34885862bcc92847da18d908ac0bfa1f3021a010d02868243310331c199e066c0354019c40d6406990930022fd0c08888e05f382a7c64ea120a0ac3283617f404561d7b3328c9630413b44c3819b119be866206678355e07d41450145c1260498e01ac91ace8cc7033301a0419fe098781fd04614230241ec088c088e045310d5a619a10c4986e4c7f43a081d780f0a07b803dc81f080f8a49c507bba137074fc855e056303de99870fb820800865e263c21030938a078a421f0ee682d4b31c916be49c507dba10f877f416a598c485ae074f81db00fa449c503ed2137074fc855e056304af91f7c8d5748b5c4d5a62612f80989e4c52262d21f2109b8056269db49c524aa26a010d4086620336013700ac113fa0800840a24e28e8f82002205c938a1d9209b84c49421f07798200223ed9884840a043f811008c6d2bae8fee3a7e42af0d3b47a609a804350219880cd913fa7a18bd373501078924e283c59087c3b9e080285aa660a21288094c094f073b01d601e1c0789079383cb8938a0f16426e025e8251cbd7f46df236fd0dc2855e1d5ea1ae41aec0d7b036901b980da04a5861c98ee78200216a597f2840c04a3812900f1008070407127140f14cbfa45dd02f188278855e026e03b99940407825f30211580d0086620334819b259f4c9cc77352f7897c008ba026e0197a5f942ee889fa261a97e0933b67dd49c503ed03a3c0ec80fb707bb81de9930e8bba05e3127658aae855e027a1141482841ea20a4849c50f930a86258492f350a48074503b101ee40fa407d507a7b1035136c0561032f128346c563627966908fb431b222e809b8065e25de227dc13f407b803e101f141ddcb2734d4021a85198e0681760f08fb42d4a18d9974c8bd602f683a7c0ed807ac5d8a104f11f7c855e095f21aa108ac455b4331022380ce006801daa8482820032e5d08140ea6191ca6a0117740bc603502d2680cc407494334819b00ac314e6080085a965c3a14940a4c0a4e052781d841f4e0404040781de164e68bba1a6221585a0e4100195644b4e476f81eb91dfcbb241939aec5093b28bba03f030ba50d780bfa022b0369c1b8e0dce026312d910cc40669033601aa0117ec4d543022111896b28a9f0437219c50852105e3d910cfb034010491130e3ca74268a123409640a0e0261240487b7423ed08fc8444044701209824884960331012310d500a066711040044bd0ec508278855e259ea2018080c075c5f67ad8ac08ac1a804350219880cd2086e08c14b3703d4a1dd564e68bba027a43129b158d89c6d02b65f5d7b223ed17760bbf0d4021a810d4286a243310331c0cca06b5033d01a0419fc0987209da28980a2a39ff4317103f923c28600022a019310b1c120a0c6c8cfb433f233f919fe86620663819940ccc06a8034081a881ace0604648c1d2e826692c0d0f720eee5939a2eea4f6d2bfd0ec4076c25578756a57e21f54954c1de60b52caf842d692a9877dc100111f6caaf077f12ba50814087f02200137095d6855e02b0922e03a4d0045828022fe0ef0065e026e12ac88278bb1402af03bd909e844e245dd06a0173e886a04350a1a891a8c86bc03310331c0cca066606d3837b80cd80684034501ad40cec067206b30341c7a6e8774656122238117e88a724ebb5db8200223ed08fc84825210a125808aa044602462d76d140c084f0523a1418143e332d125f04f505e344e282a748b882d4ac9cd952a8bba02d60d2680cbc0bc6254b455e82d4b2a550b5c0b5e079381f480fdc0c571939a1978938a0bba05e301f699236b49a24f2b9f482d5231b911744a8a45bb816f0182e060d075381dc00f2d271a080285aa6515a1058094404a604a7839d80eb00789040f810440b6a05b8026e128b1150c4a331ebfa4a390abc0ac61d5ea36f91b7e86e1437121ae41aec0d7b06bf01b481bee06e6037d01b400e580700047d211f111ac4a5842f40e73d0c6aca59029c0152915ec150a0ae1009e080088fb423f2197894308bbf0d4021a810d448d4646a3a19880cca06660667819b019de0684034501ad40ce40d660683833387a6e8781427a1275c081a84ad042712748117e848242220125873ca1232945c0bc6248701e31757b22860ac04a0d6c1749c31e2d040142d5328210a480528029481d140ec40788026e1287c93861f26150c440d42b092834942e0c57032f013d23acc2ee80a94870046bf01b880984896e03d82197813cf1016921c92c3435021a8993d6351e18ae327345dd1280893ec855e8aaf04004206127140f14b49a1cfa21af01b4e0dee070f838b893b01e0293dcb4261a6221f2112f439f464eca153a4f2d27396934097a93c1066203328333c0cd8067206673e5f835e0369c1bdc0e1f071749d89cfa21af01b4e0dee070f838b893b0065e8ae9415989c3040042230106808322421428001469138cc008347b491c04bd127140ec804dc032f114162ba527143c541f5226842a1a4e0c1372030413700ac50182080085a947ff8315c0cbc05e224d0a1288128c09470252012940e740e77075781d640f0a078603c403c780f208792079301e540f2c49a44250013700ac524b61dcca756027a457882d4a18d9932e8c0f0304018e81d4c0edf026e0158a493d265109b80562923f498a24c6926410e9926061ffe498703a7498187ff83dfc930e1f021ffe0769076b32551930084a0039c01d581ddc04dc89db4979427d01d081d7c04dc02b1013d203e413724ba4143065bc8a47450331c3a4b801ce00eac0eee89db496b24b4a11941cdc0ebf89db087e0737c4f0a4ad115dc92c2875e07c30158892ae27547c4f495e627c813d1cd5c2afc0b041c835ebd1cb5875381dc00f8d13b615fc0b0709ed07be83b203a3c0ef48fb603b283c580f9207dc03de01d201eee04a0026e124e02560493f027a1187115fc09ef227c327382af113e9086209ef1939a13d015fd18720a441006472fa1af01aee04f4230e22bf83322fcfe09400b0e169d05e2077303bf80ef00efb03ab401293aa831790d5c8d5f4b65219880cca0435807305a945af1018c3ed51400747d15d22bb5226c7dfc2b1a45a416a50bf81008430222e7816fc16c60ac240360ef50fff248587de82b0bf2786bf038ddd054ff4491f4c905429083ffe47a426edcf84d3fc91f6a66d1bde023e9918eba0a035c901c41b7d238a1ffe3bea1ffe0fc664620d3fc1ffe48f05a1121af01b4e40f41df50fff077d2def008f888fa44bd1231d0d720dbe06fd923891c6e8d7e035f48dc82d52e828152e8a964261214d1d05c10051ffe058006130677c73c886ae46af2357d0cc40cc7033281ac40ce80678034283458899e07b4423a8239d77cc1c648f5cba0a80e31a80435021a891a8c866203328199819de06840357035981a0f024e916a48a043dd48b483c348a0a450211f9122e04840777a128018ae065e240822ee813de37bc047d2d28c80e247ae454ba1ae414ce6c1e0cbd20a6913c8521709d489c1b10b83f8291384e82d5231b91ffe05ea02f702f7817be05f00322019140ea0076d079303e180fa20fde02db031fc1fae84dc1c30922103bf41582035c22e8910005601c3a87f18200a2ee869aa865e05e301a811a8c86620333027bc0d080d07027a12138152e8a96429a921590d7086ba435c835d80d9c0dbe038a81b141b7606e9023e223e96e96885e046b014700a44372c026122619097884a904e7068f4b9941005105c885e02b0011f16d02411f223bc1468200a37ed0dfc8dfe46ffa1c01906a86b906bb01af01af60d7e028e014880d700dba036801b8808f888fa42612de316d62042e047384bc823f237ed1bfc8dff435c81af01af6071207170d29c0da04029169f047e4637320790b10058903b503c7c0f9c361702d3229182d2d205d0a480ec603c481ee89022c7930ef14810425101d640f0c078823c811e29c1fd200509f40ebf078701ee49006b48a45230e4050d780d7706ff038d9d8d43bb90940e0fe080285aa63fc214a00a520ec707bb01de50940f56609e91fda087c1d5a0b52863663f3a18e41d4c0edf03b883cb81f1c0b57031c09dd98f168431026e3e46823f231b98f5084fe04ff01d081d7c0760078783e1c09080486032091f6109403bbe09b847d223e98158071001fc6087c3bbe734e04e01bde11eb10a403422435e01b181b1e0e2707170ad91118e844a23dc21ae40d920dfb23dca2c7c14ce05a642a4ae7208002117264023bbe080286b8038c91eb9105cba0a0380210b01afc06e2098506b8038cb46fa3d5227bc777ccb9d222ad08a09b8479d473b01d600eb4479e0773a10f86fe285606d0304a01dcf479823cca11940edd1a8e8c511e2e8f2c876e8f214791423281d5909403489632746a31a4522918720286bc06bbb464a27121485c214100508fcc75944130209c110c0887040f0241c0e7284a0021f11d890a9c0ac604f7815806d020e7e44dd91db50a380cbe0803239791aec06e9072332eca3b422c7c69429112493b3a0a9cc8ac81018dc8e2e072f8fcc488941d290ac23abb5de1027bc75ec3fff073f313b03a0410050b5485602375214a00a52052a05bd016d016de077942500f5650a9c3abb5de1010f80f3889be04f791cf40a928dfb46ff21ae40d78072e08033a7b823f2e73175ec06a84354a3d3d0cc40cc7068301a148e14c712239021af01b4e4728446f012317ffe3161203c87b0847d236791aec0e170392815c915ce8590185f0d9f0370011f111f488d6046f0fffc347a07b044b70bb6912fe89ff025489c6865f84019168e072e435c838580e480c2f0ae33991637da32f8200c85a20397239790d720d76036701c340e50047c457ba23b8314d1bb0707c86ce46cfa1ae40d7806d2038601cb81bdc0e2e1f9f2cbd531520506148f08ee1fff87b0a35faf4c1158c0431236d03b9c1decc4e25de10fba075ec0a3f083f21dd10eeac6351b4f04a0227121e3177843ee81d7b01e051e0c89ef0947236f90dc086e1435c81af01af606d20397037b80da01006023e223e97ffe0784428607e6cd10c1fc58d6884a0021f1138913de07815ec0226f8197c0cbf6c4b0ee7235483bd97576843103ba31389137c0a46051f91369a11415387a5e843170eb0b0e077f81ce633cc100508fc8414020a811a408d4090f0244039b80eb20772233e22bf81d5c84a004f7918dc11ec86ce436821ae41af607190370837fc7c8a043e1d05015800b54c68007672da04158c41431d753abb475bb021c75ec3aea1d5c84a0231bc632857f02c381d5c0738077781de41dce4662230e228fc20fc86d246d3a1b510d7206bc06bd836f81aee0e361a320e82889fe261a0a4319021ffe052403a201d180ec20ec603c481ee80f9a0f9e43e881f508ca684a00ef1464603e424cec8c3a8afe03bc3192013de4013192ca26ee02e4148089ecfcfe8c828afe03bc2d09e31041581a164d09e319518a08c7845de231c92b08200216a50945176e7c4e8b0e74a309be1d6f055e74fd06bc5f3b3a0a226b19e6a314a12881cec075a03c483b9d8bbc3e2745870f16a313a1582008d186c8c388524076301de18c3a8b0e04f7810f863ef15da2676c5468c2917aa080085a944a30251c094804a503acc5d7831b2e77c8bbc45eb1f13b17cd73c899df0357235791abe86b043310331c0cca0666035001ac40ce8067803428353c1a2c0cfa04f7917e018ee8c1f8beb06364637917b8575044cf745545f0458702c1c7d7c1de9160c3bde0b52861122cf05b184f78eaea2f321d640ac03a2b70a345dd1f13b17548bbc077a458383ebd7456e7920ac4ee6e080085a944a30251c094804a503c4115e0773410010b5286365f13ae77c161c0b0603bc81dd11deeaf1f0cef8e7910d5c8d5e46afa1988198e0665067d81a001a0c06a00358819a00ce8067803428353c1a2c098722ca2194418de3f3522cf016c58b42906042fe0142834aa8c064915822ec08a8045e02e081700081a91e6446b883f83bab16648b341dda0b528b5608dda68d0de94309a267c14308af486bc072f84018d10c18d918ee8c8f060f825e88b1a39a00eed08fb423f231b9139c457a4d1e81af01b4e0dee072f84018191c850e0523a27fc140c048c427221258f66435dc68c8fb3613de674e0ac50046087c0b0e64e70bba02f102eec8ade8b0e0f3b455e421f066450ec80e8f03e403edc0fb40f7706bba6a010d7806a05d3da19880abc066c8a05455742af03d1a2ac4115817f43f280c090f378a9504015d3daf9080d780d9f036f01b801c6c39f41c1f223e90984bece80d14533026e01e84350086a04350a1a890cc40cc70332819a40cd8067a0340833f88a72079a8a7145140801079844c383ad817f439ff827f047e42668e7d10d7806c606d38371c0dd406f007170391c0f3ac4db1a4d10965120c07a1020026a010d4086a246a3a19880cca0ccf0334819b00ce40cce026e114450804040504371106826e114300f34079e475b43bd84f381e680f3c8eb619aea1e65862e7826099a04f42202c46c82188137227f4178a008d13583ba501a4230513583cec13e81f1cf4c20ec9003e0b041d9233229a2a56050746076301ee00fa0133b201c4013874301d440e908562802509bb04b70e7b90dd086e9435c835d81b7c071a1d0504c29f90be27a26e823e965c6408f65b506ce61cb86d08250ba06835e39019f97be2787db22b187dfcf7a02d54118508c0888e022335b784df0f4782b044c8831b230f873400c77428408a3d0a0094e212f444b0426e022e888dac036032f112ec18ae04f4225ba1334880b12d6177405e8027a112d41ebcb62b82773fff07b7a25b8400c88ee732307e1445d0137088da8a861b0582b186d02065e03f8b051989428bba027a0e069c12ce1650d780da7223b8e0f909e8047e624381231091a44950d40381a847da1a810d44866203328335c0cd80672024121001484284550447a1060230411d00fccb94e42c00d3190d4086a246a3219880cca0666067781a100d5c0d660683c0f68200a1b390da086b906bd81ae00dc20dff026130011977d017c3ee411f918dcc44107d721ea56c16394160ac8d3190d7806a04351236180d8c0da7036d0371c1b9c06ea0378037b81c3e0e2707170391c1cbe073603310199483b2066c03391069034428a4760bea18f0140c065902462fcf92a6c2fe265c7047e5d8a01ea182c286bc06d3836bc1b9c0dee038101c141c4e0e5f073381534884e8a3605030281c0918b43a603c82c7c18ae0bbb18b2316c823f216a918dc8a47450f8287863aa8c8e42462c6ac5a1c914a42fb02278801c3b8c5336900f40ab284cc423702e5c16f68618528a235ec727410050b548528029481f381f4c0f965eab07c98200a11f90b54863646372153882a6c3bd4294014a41d1c07ce07d301f581e9e879c42a5237ed0dfc8dfe46ffa1c010d720d76035e035ec1afc0d97036901ba00e5c06e606f701b400dc410061c1f223e90984898644b710f30148e8506050f82878134c31d5464721231427e8b2e0647812440aea099742f8c386823f218d913fe0a3605030281c131c1a2142462d0e90ca20498058b026bd0bf10e6e0802847e431b231b986d2844204430221c122c075203aa812141cfc8e7b5ca0a1af01b9c06ea06f70389c1c5c0720072f84018872489ff051b06885135e865102fc01964169c8b1621c2031dd17ce315b0c0906b906bd81c640dc3021e11ac23ea0c6c8a4751ae8265d0a0c1f7545a7217c4191e0b2e1687215d487060c775b060d66847da16a517ee06044354235591aae866203330333c0cc206700346834b81adc0d17066f8cd750cac851a5d04817380a000a7b02412115455dc100108fc8c6e6189216200b1207e803f5024380c800f56479fae7d10d7806c606e701ba81c5c0e4705a7214700a3c1a80435021a850d448d475e9ba1988198e06650667819b00d1406a8035a835bc0ce40d66066710c5c82b2433a441790c85081a844426bf040142d5218d917fe082e44b787ad4098484d843f1236f90bf005fe435c818110bb006c005f3810c118ee8475061b82cbc1ecec0080cad04ae2103210050c6c884602662e8a00be20c7745fb86048228822d9117e8426022335db8200223ed08fcc28b03d683d780f30c2d0216b06a010d4086a25e9ba19880cca066c0673819c885c604c62174a1af01b0c0da706e701c8009188496024122238117e884e1aeda20bc0832089f2175227fc140e3eb70921235d430f040146bb8367c0dc019e64d7f383e86e32371d0dc886b9035e035ec0d9c06f5038701c541aee06d41971bf2588032f9440e5c86b9036706c1c47d411f9120c048d050310af5200cbe520397239791cbe86b906bb01af00d9c0dbe0366035dc7d9a244e707d04004200a6a010d4086a246a3a19880cca0ccf03540359848428cce022201118081a8426215390a69098ca1de577d8dc78200a1b950dcc8dcf435c835d81af606b80369036780dec07160388326b8200a18d9099289974257017c4105c8604435c22fdc0d720c7746df038f8191ecbba080088fb423f218d98280425103d103d1c73e8c11c035e01b181b4e0dc7037501bc01c5c0e47072f81314200c1a80435021a850d448d475e9ba1988198e0665066781a280d6a0d0f06b30333884b28906024681209484284460206a10980850084f045b0e7b80f328a0f8411047e4637212317e7cb2ce1633a2d39193e141611f6847e42d522ffc82c286bc06c301b181b4e06da06e3837380dd406f006f70387c1c4e0e2e03900391c1cbe073620c1904708408851c065f0401916dc1a80435021a850d448d4743310331c0cca0ccf034501ad41a1e0d6606670cd750bfc42180246212580904888e045fa114409b0896e07b7a14008010146a0800847e431b22418091a2421422301035084c04280427822d809b0896e07b7b002013aeb9a6315509865fa508fa8200211f9837cc1d94d4021a810d448d47433101994199e068a035a83598199c41e00523a1430143c09a6024621309091a0dbe4370a90850d720d7b022301ae00da0040d5c1f223e9084c1f493ed309ff0503026380a3489866004040487b7c100508fc8c6e609e3071834428a47431e02818131e098e1a1d2123158fe9ec504c3216801b7c95362191047e451b0287c143c3207424628779811eb43a08fc8c6e60ca8d46483481a214523b05f50c780a06032c82fec6874848c563fa54d85fc408fa5971b001480e20adf035d215291aec06fc0a8508fb423f231b9143e0a1e06472c81d09188b27168721234811e048255d8a11560b5c11f90b548c6e45ff82d9c16dc0c7a063f017f817dc1a8060beb05800d448a1e033281231091a90860b548c6e42f702f780be0411c82d50401423f226bd09ac8a4755b02114408580a06024c024d8117e847c45a7211100d9cac514f6290c8822208bf847da11f982c008bf422881154135e8482450f13158d5c0401847da1110111c09974241228d8092cad820d7086be435c835f81b7c0e37810f0bff03d423ed80fb007c903a401f7073e886bc07070397c200c056674f70e7e07af0dff43d4c9e418e044a80827eb6290cd936271b2fb04edb38cd2b9d3f4100108ac0bfa045fa1181111c04461aeda10a008524124433101a280d500604454f82f9c3d90b420434ca1448199e0682637b08fb4338033ec0d00403a090509bb04df1046d6c1819ca0f3085e20d402d8ac6cbe86a04350a1a890cc40cc7033281aa00d020cfe06b3023ed0c6c89871b3b303fd0a12050a0241231dd111c0be7045fa133830241158080088bf4804a1119e794115817f41a5545f38604831b2309a048411f9093a093e0919047e47ff819780bc41a8045df81f650d4086a14351235191a8e86620663819940ccc0ccf0336033bc0d08068a035701a040ce40cfe06b30341c199c40a207abad97d0f40898704df102c408f888fa6060902d10a120a0e0840a1ed1091a08e7024627f244b52369e080084b2021401309081a8dbe4417810600d7208bf5ffd21150091a42062012970e022a1081836721b410d720d7b035c01c640dc20fff02612fb38096407b445070405023c24106137639f4435e0369c812e08fa436721b410d720d7b035c3a9287ff81e81811e0fc6431b230980b001a916967266d2043a36f90dc286b906bd81ae00da07dba80f616aa0b548fff1cc8a99b480f807d95d050ffd90d720dbe80f70582773727900d27898684b70239c745cbf4408f90401454ba2a59108e7876080287005b28a35f8108c06e2130d3d305d4e1363822ac014881e39e8823f231b9195e049a0b3d2736032f0178927e500a2009430380fdc05e28025405647d3817880cbc0582027a3151a02130141809a876902f101609f13c3d580bc428b87c4f05a9431b24a14808a85ad05eb02f5c0bc44a96269e87e913aac03787ff83f580fd80ed609508f579437899b46420c87e130eed560cc2ecc28054401a0bc4f89e7e82929a435021a891a8e866203328333c0cd8067206670434d9aecc76472fcc81423e5007494d436f90dc086e1435c81af01af6072e071701cb069282d3a0d408d4743310333c0cd80cce086981181575208a76a1d043169db3d7a7a610e9f0753326887bbbd30846f3b988200a11f9113c044e0a9b848c831b21420734c31de3d8cc54a08028a9742120986853f0b3f8d231a809ce621aa5198e0c26035b3e5d8200a11f90d7006d2635106b8036901c64741439f04370a35ec0da01f6f732339cc455f06a6c7cb006a84354a35597e28325403310331c0ccc0675035001ab00d620d6e034a81a941a2e3fcc1fe1228fc7f9a8afe1fe8aff3d13de1df21ffe09ef1df53f2f04f7bf4d9d0c3a2682908ff1d7f903f457f8b09bb1ead0fff04dd8f579f13afcbc7e824ac61ffe051a5fcb8fd147f4ebfb4077d21dd50ef8107e46d3afd040d783acb0ef5047e47ff81280093a093e07e703d5d0918bf4106d3a1f650f4086bc7283047e431b231b97f02858902c501df10fc48501063bac8201ece88ee1068218680a0087b6080088fb42d4a18d97396bf4c063ba2f9c0a040649064b8120918be8598030e815d8125e85b14457010350a64329d0aa908fb423f218d91ffe3f515fa403d5d1f8ca86f13368fc540f68850c0477011f10d9c86b9036901b600dda3f5a10ef831dd7ec2065650f6a2cb8091a091e02462127108a222fe0b5285aa430d082a409e285b144bbb0ca831b231b918de0c8f03248323918be8c4e1054862187ff83be97c4ebf2f02c1077a861bb1fc85f3be5e8370a35ec3684f89d7e5e3f3f684b0afe70a306ce435c837582714f4316514434e7ca4ac0a08fc8da706e381ba81bdc0e1f07170391c58fe12320ac032541d4e04d8de9742d3d0b24495a150cfc860d508d5743310333c0cc20cdf7cb316671aaf328a09b1bd0c836481b3811f49f3008e10c57026e025e87dec056003f8afbf97e2cbf0e44f78d2b9e02cfc01f89cddf5ce64f40c31b4fc3913de38e85f2e0efddde4411f97e0a86bc06d3838b81cbe100605a7ad2718b7435dc1bfc0e361d050e2298b74e9c071d03bfa7df63efa5c3a87e09c3a8f7a9f7b8e1a071d03bda147cee2a0abc0ac61f4f8fb9d66523eeb07df01d980fc009bb1b3b07a99dfb8e9c063743bc77a193ee41f71afb7c77dcfb7c77f4fa8535363ede5e990eee84f7b2739ce621aa10d528d5643310331c0ccc0670067d81a000d0a06b6068b8fad87d92b2360ead3215130d06e0071b067997414c8567a60baf6191b01dd50ee8af9d435e037b86efa077642860291d344289ff05030281c0ca2315b458b343a8200223ed13de04f61f5222338119e0406075dafa9c7cb6862c030f069390a24c71a17f40456050710c99d152e698184cd20e1dec89ef795b05200291040190e5c8e5f439821ae40d780d7b06df035dc1c6c3e6c1f418fa2c7d0207661d050e7c06d021ea64eec8d5f5d050199473e006aa083c87ae9ef808fa82d52f9cc3cd4100111f6be71593002338119e19e65d050e7c00984875c42590c5ac219c3aee33ccba0a7bd13d305d7b0f9b475961dd650dee6460b52863642f6848a50d50ba0a03310e7c00984868003d6212c808acf29e26c6cd76162e45b67450d20e7c84f90218be86107c93136375290661466721988199e06a806a3bb03829032098290040190e5c8e5f4398a1ae40d780d7e665f0d0e03588c768832c1581dba41580753813636d070d77597e3bbc823f2f8d87c728d9f483c21af06938a8d611f4847c4fa4aa358369236990daa86b906bb035f80d9c0dfb036601bf00e6208fa423e2401870eca8d67b30865c029001488200c8660065f032fc0e5c8e5e472fa1cc50d720d76035e035f80d9c0dbe06fd836ec0e1a0d77071b01b540ac005a9431b2f7bd181e0608031c818e81dbe0f2e03ea82d5c0c700c5e46afa1ac10cca0666033701aa80d2004dc189d0edd11f6e8431077f2e82811f4b9f00261240f1cf5c100111f6bde64233011a00900076c638f04ae04af2bd382d4a18d97ba88bd605eb83c9c0fa406024355219941abe04dc1ddb01f691df6b19314378837d89ec13707b948f0e03dc83bb9332208fa5437813d011acbab67a6084311ed68f6d07af43dba49470f7001dec8ac668df286f106f8e3a1158c07b25ba60fba878b01de950de20df03d8a2799cc8c10050b548528029483e597aac1d500f9332b419450e39c26c636251d7b0f6885656077443bd2be743bac10050b54852902950e8ed0b4404f403192e72c0c34cbda080285aa445d0ec7d770e05601eb40f549129c094f03ac03c381e4e04dc1ebca10c47afcb2b4194504d8c75ec0f0644dd819795964d2c0353ae9ee7af40f165d5e8da05bf8cea70869cf4300f18bd755e2d3abd9aad0f5ad22cc3c5619258ca5575880f0642288f581ae0c3c596d02043e6fe3040142d5214a00a52076203dc81f4809b8f57a0bf01bd9784b1c4a1d4e0f55c0f92bd5507cb210f9eab4434dd51c2b19b1c413d00cbc1a9b735105a9431b2f1417a768bd605eb81db009b80c075ddb01aa11aae87da43310333c158c0661066f83ef97528843104f78efdde56c1370794c3c751e7e3d33835024c150cc408a733cf3d3047bba10f9e564f46864a8040042d4a1181114e04551a870f4750cc406a80302a6c050bf406b442d8a333c65200ce67a1b04004330819c1e86c100119761260520f01ac50d6886620667819b019cc04604453811547488103665143abb493021ac50d6886620667819b019cccd760ce08ce6590001988199e06a8035a1ae48218825e8795809ef1e580197879e292b045630da05dd2410a1aedc100508fc863646372c9cd5770360b07d72c8614a8e239618fd8c78c0d7808fa423e2123173ee1f4903d8a389c1c5c0e5f046b0126811cc39ca5a7582d39105c89e604ff83239162c082f03288f2f818ee8c271e600f309198e06a91d49a198819de06842d530678034296a98831217c98e7416a50d628d664331019941a6c06a80351018190c0a85fa02d8a2dfc0b8015ba0a9c3af61d1b0cb75939c3ddd13de079a44df0d465939c2fe82684100178e684310433010d478ea040d4330a33190cc88cce43310331c0cca0ccf034201aa00d020d0f06b30351c13de08fb423f216a50c6cb5b844fb027dc09f809fa1d83a26ec64e6abb811cb0c7ec63c6048c447d211f11ebe88d60238811d013cc31cc02752c5f83df423ed0900ef02080088fb5e36a119808d00480637d065e02d4aeb107864866203500eb211a3e86904332819980d5406b00303218150bf405b145bf813d06334f1587588324b0e253c25893021ac51acc8662033281991e1941fc509b83c0d42188f07c785685181e180f108784419915d5d8d224087c3eba0b52bac41e19219880d4006b11e110c92c784a8d1f4deca19940d5406064e5986f982d8c19b00d1cf0963322843e1a4481d9166581d9a7844065e04f78f08c33229a2a72950a8e5d9985469d1819918cc8a10f86912ea420b52863645eb02f5c18ec076c1ddb0301d0fb486a846abad1180cc40ccf07df219840ce00cdf66bb09ef1dde0eff10f843c0442a70ea41646e3329646d0f7a5b2921af01b3e08fa446b013d00cbc87e6777c3bf643ed2c8dc646c89be0f433bc01dea0ef990a9c328a04bd0197877ce32735df52e48575ece9de13763a5e5d7b07a898d2bbce9df183eb9646eef0e63183652435e0367c0db806e0072b823e90cbc386f1dcb8c9cd137607a849f339a8828c025e87798b1a51de70ee8c7d7415382560cb7664e692b05b178ef0d7576ba364266826f875ec1e626d02e0f27576b28a26c70400597c08fb9ddb013d1dd3c11f90d70939848fc21ae40934a1ae0b52863645eb02f5c0ed80c0743552355d2d9286650667810d41a3e0cdf0e770a8e8200223ed65f0ee6e13761ea663183652435e0367c0db806e0072b8ee5c47d41978db34239c0a1a13ba113cee32080285aa590a226f820e234e6431a216c8176c04c1442304b185930281824ac26f82560b62f0f3d05a9431b2303c0c10060a031c818e81dbe0f2e03ea82d5c0c7004dc1dae213c80a3005601db4031790d5c8d5e46afa1988198e06650330819c01a9e066e03550cd74868410c476ca3a70684b3b584869a10d40cc296c90331018191a9c3b530be93b514218827bc74dced5e764a3ede21a63b271f6f0bfa028484d182a70e9c196ec27bc76483b295d9ea19850cc886620332819b00d1c0d4e0354019c808c2846042a32ecf80ab405f4180f333811f73b30433281a181a3e0a8e42002e9150800841e041f04e582002118574cc11820800866e033901181114e040d55d4ba4487dba10f818ae3a70646d3a706a33055e02b0815880fc0ba5a1f6f3b13427903bf809b80560762f0f0e07bbad1bc7bd43bec1ddc065e457d0ac6707f0400447daea390abc3ac942188ec2508cc046802403a87877d83bb9d8241e95252c045609a30efe76051a940b5304dc077381de475381363086981de9158c0ef65d7b01dd509e8eba6080088fb45fd043bc22be0456045fa2238088c04825aeda142408506afe099a09bb032f011f962bc86a846ab219880ccc0689068b8e8a40eec850c1d67814690ee8af9d435e0369c1bdc1a214523a1944140c3113142f09ff0523a37b90d782f9d0ee93112080104dc758f39e70b530756077d83bf9d5741985199c8662066781a380d500d47466f0f164563078c831b2ca2875608662033601aa066ba860646732c80017ce46760ce006b174830eee1d4e071280c6cbaa303bd22b181decb3861d4a24981d1fc16a56528328e02a3211850a7411580cd906614332233393862866203328333c0d507132663210026d1e18160e3206e173e10f7759ab8f7a877383bb8080088fb5d42a119808d0076c076fb1c79d37a28bc1dfc07791d3f8e7e83bd4e94474f686bc06bbba6a86f7038b82224ba75169f09be1d1a3a36823f231b967069130465b193784df0f46877f3a6b8330a19880d5c18c61df6e9a668c8d08a0ef204dc032f3a65820e32aa9d2c0e77c74bc0ef65d2d01de90ac4e2920ac232f01a3004a559aecc6307414d3ba086239df086981de9707e0ef642b0ba5084df0774832f0e39dc28c10051aee06e006ff038d864b0082e5d050e734260ce6b4206c23ed0904856020f5063659aeac93494ac158008ac115f08c1040142d5214a00a5205490f9309be04dd87988879843bc22be335d0f3d06be499792d48473811f1245a13ba0ac06cde09ec1dda74303bda17ce0501428f3a23455f0e39dcd441ec913dc3bda152e8a965d0e21090172ed19a0802ba1102602217c4174e731157c1a9b035426c4118cc866273f305aa5d0502a5d152c84c0453782edc5bdc86e02d541001109c0429157705650270021eda1243579198e06780342b13785130279c09ea099f491584b6855f9cef830f01870d1c411f908f8abb873930d770370038d9cf8435ec3984130965e4261a0a1849760eda0770200d0401423e2837c085c12f20a8cb28e37e90a06099306364633218c962e88c1f622939db02d4a333923944b060b528661466721988199e06a803570351c0c648c664d1902dfc8d4417a009f018d210be2a5a157cc57a157cc3da09f0931e09321232737686b846bba1af90d7206bc06bf037ec1c0e0702071b84edc0a9a69c208028bff04172681108b00d8e46c7a1ae40d7806e80391037f8135e93b10bfd0abf053b05469cd482afdc28c2afcd9bc8a50633421ec3de423ed0c20050105f3819310b1c803e080088fb431b231bc0a02101445078120908d8058d0248268e92432883702f904ad847da3ffc64d0394e5c522ac090b002a3518b721e380f980768074b83f190fc807e203f303df809400ac607dd2ca2862bc86a846aba1988199e0670067d81a0019be335d4218827bc72ce07aa45fd01158117e8987044704820268c2ffc13763236428e032f8200c872e472f2397d0e6086b906bb01af01af60dbe0374839181aee0e361ca0867990dc8279002ff0cbc88b1c3ffc0fe2b94a1bc68fc69ca2ae2915604843e62dd043e0e7339421ca02de343b44de3474bc27bd7cece4c527cc385155812160062dc878e03e601f900fc407e607bf0128071d089be1e7d392f5bc687cc9c96ade343c74e4690a423929096639258200223ed08cc046863db391f5c90a160013761eaa70a2b8e76fcf2b021c64a26e80f3a95341e7d38f94523028fc0940316e1c28a1ab91abe86b04331019940ccc0661035001aa80d200605430321d581dde3901435e03bfc71f438ca7197047e46372369c1c5c107e42c4016242d2c1df9a114e3dd6f1a3dfa6f1c38be1c76a1da40fc485801a10a54d065e037b50fb138c61c660e35971bab16e44f7b69082d4a18d90d5c8d5f4331019940d4006b103550c9e0302ce1451abe866503550181965e0383c1ded2b021c28a357d0cca06aa03032cbc00ecc0fba4a3f8fae9c1fb8ab915f8faf8a9a077a83d421d702a681eaa0eda07e442c00d0852a680fb643bf2cbc1bd44e2ec715eb78d0fc9047e4637216200b120f5642d321c551c5e8f3f435c835ec0d706892205c86bc06ff0e2a85604e292150c389d1c5184018710c378d1f751b3770a3072e591501ae40f528d8e0f7407989c4d240196454e2327126060645f302f9c63d821b35c48316e978f83b3c1deeb42544f70c5796efabc820f54af1f62bd040142d522a5d632e2a5a0a9c3883475f38759c40a13e9c3ace1fc6d02df9e70ea84e0023f231b913f604fe0777a27bc2246d0765eae100609b8386e1c2723e181fbc04f41c34214840a440a3e04df0d8840f44d8be709c85ea03a801db41e4c07d11c30212803bf419780efc8c57045d0da040f5ab80f706b040146bb81b801bfc04c2454b22a5d10be89c218cc8c1f0308a1b3823f231b97084858802c48e1146c4285a6429036578523028fc6cae1696707e8a3f1b18907e9bd685aa8250027bc23e43eec0fc20fbf03d4a26ec13de34ae684b05aa46372da35137609ef02f702f7817be05f0032202d980b6c0c7b063f811f1202edca2080285aa46372305c0c18060d0321032181ebc89ef1bb5b79b82d5231b970208c17030681908190c0f5e44f78ddadbc7cdff50b548c6e5b46a26ec13de0bde02f8019106ff886b8435d21ae41aec0715036281ba46e96851c6e5907ad6d1b05aa46372da350bdc0bde05ef817c016cc05b6063d831fdb9443c3c1e3e0794079781e311dce8f065b29227bc13766a7608fc85aa46372ded513f604fe04ff01f101f1e0f7b4777a1e9913de09bb1a1121af01b9c06ea1bde011f111f4b7c7435c21af90d720d7e06df037ec1c6e279005bda2f3d8dfcdf001efc8401578f818150bf0173e6f7d0401423b020b9275c3cda0d9c86d0435c835ec0d70071906ffb46f9bd921fa86e901df20b54b7a803bf03bfc1decb6525b20a1af00bca0bcf2447040142d5231b96e908c170306018340c8407e147af227bc6ed6378f023e21b390d72070c1bc681f9915f68afa453f01670105c85356ef9378603f32160187b411f91b4c0704024622c9809221562080288ee023b011d01ede882e429a8ddf06ea2ddc6184cda1208fc86ce46cf21ae41aec06d2038081c1009188b2602269152847d2dc493e9286d446bd838182a6c11f90d7086ba46bba1ae41aec06bc03670381c0e2a06ee06d381c0808f888fa5ba5a147034060f6f5ba7211d00918854d0593012440ab08c2602f88da1030341f990b001b3727af047e45a7a12689cc416a918dcb69542f702f7817be05f0032202d980b6c0c7b063f83efd0f5a89ef04dd8dca10d7086ba435c835d80d9c06c50374811f16e58851c050f1398823f226bd2e7c0498116d370846aba333c19be3710428e0dc35080286ce46cf21ae41aec06e80382026bd09ac84510216022fd105c8444029a8aaf823e2dae047d4dc290d780d9f023e223e96d70dc26694e2f1f0fc9047e4302a18196dd486ce46cf2367d0d720d76035e01b480dd0070407170dbcc0b508b4f459301231126e0936135f0401428e026bd09ac842c0417214d4155e844e0f4505a9431b211f111f4b6a8428e0dac50d780dfe039301ca43c420c2e1b5c01f910c50058003f9279e40c648fe74357235791ffc06620663833ec0d220d4f0262015301fbe87f043fa21fd50fec8fee47f7a1fe10ff287fa47fb23fdd0ff88ffa47fda1ff81fcc8b7f032405f48200a11d83e92882e4369214d40840c88a08fc8da7037507d24135e973e026b2126012dc7da608fcb6a0435e0369c1c5c05a845a7a2c998cc41b341bf40dfe0200abc4817ee05fa04172742908ec05800fc9368d07dd81ea513de09bb1a573236835001ac4d80c11f918dc89ef1b17a16200b120f5642d3226edb2bcd1f1a41c197809ead5d26cec85ea03a881db81e4e0f8703e903f3c0fdc0fbe45633656832f0d89c6c56365f5b170100108ac0bfa045fa10606bb6842902140d7b809a08987467da33f90cc40665035401a883500181611f68460483d822980904b50e083d06a009024d08c7174d2246ca486bc06ff359e872fb6328200a16a91bf68dff438021ae41af60d7e035c01c640da006e20417211f1085c21b80985349a5a44840190e5c8e5f435c81af01bf60e3668d9054946fda37f90d7206bc039704019a1841b496954369e6912d84626c68cce49b010f383362457d0cc406a0350106725b0610ef863723c3c1e3e0f2f4015047e4637216200b120f1f03f401fa81f768b4e456301c551c5c86b9035e01ae00e32d836695c343058c601af01bfcd1be22f46a020cc035b51b00a3a1c0ec00f7603e203e3c1dde84a06a6f05aa5afba2ddc0b78075503b901f851dfe8ac60250357f9af3a2b181dec8ece03c601d281f2c0fbf0250353d8340a1a09198e0ccf034901a640a987b220b548c6e5aec217b80be00752076f02d9818f60fbf43bf21281aa9c1001081a92e210dd040142d52d7290a500529074703b1c1f2c877942500d0c10d780dfe021f05499ae1a12801d5c0ee7077b21ce46b4841fa6b3a35356b7f09ae451b84d98200a11f96a78874a440f0241c6b1e1ce6360270c608aa08a721ab047e4637216200b12074d03b503c7c0f9c07e803f503eed0ef88ac6027c816950e2ab5211c5d06d246d3a1ae40d780dfb06bb838d9a37c100508fc8414020a811a408d40488076f01dc81d9c8eae4563013e426bc23da09f2135e021f017a0694488fa5a5081af01c5c0e5f088922d3d24aa8e5646bb01b28238413e435f4872a472ba1ae40d7806b807170c64c0b508b2635f1040042d4ad4fc08c284605aa381154114e350e09618d5850bf41b0142d8a4c500d54840d4332819f0912c10010c0a9c310355210350cca0837347306e84374a1ae41aec071506d303979912413e4087c05e81a5081e89137c1ad40d7c018d569fa8619435e07268358a35990cc40665067b819900d4412c35751066c591ab233827cb51b9a9c83bd909f2c6a66318317569dd3530478781e311dce8ac6027c810f8998cd4a81dde0ef645630c63062ead41209f2351d47bda2b181e6cb52304df32e7837aa37b90d7206bc035c0c64da514cd81158c043e1a778c861498c31fb19458951c0d78047c447d2387c1c4e0e2e3e8b0400447da1a891a8e86650667819c8199c0482483d040d877781df81dce0ef6456334ee87ff826f83d0411f91b4e0e2e02d422d3d164c048c4d7c012680c6a847c430ca36791aec1c96137c1e7a6914d26a0800b4900b53047e4637218f00b243205169d040142d52367c0dbc06e0071b0395c64289e38423e22ded0c6a89bb05cb01305085c04ed09790fff1a63212880f0c0790479301e581e2e8ee642f101e29158c0b0e021f027bda5bcd2d835008fff03c481ee81f3c87d103ea01f290ef085e204f781f21158c043e1a57349a87ff86a0169643e7a33a818c20ef085e2678b09be0f0305200291040190e5c8e5f435c81af01bf6d07608fc8da707170c6482d4426f879b437f98c742c7c14ce05a8454ba495c71742cdc0b38c882158c318c1a182d2240d780dfe68d90c6e431aa18d10c2a49460a4a052605270293c0808080f68cb346446bba47e10d780da7072f8c6ac889418d90d5086aa4331019940d620d5f5df106a84354a1aa91aac86620663819940ccc067003428357c1a2e1ed318bf05aa5a32086e0080285aa454ba2a590a68053518d30b7b9a31b46199c504019a16026ec7a74d0e1a2ec19c134288662341708fb431b21de10cbc34425a2301f210a8a868e468f2347d37b286620663819940ce006b1069b819b80d54046142302d1043034c64d158c0d77435e34309a0e07ca85fb8115418ee8482432501920091c15b608fc8da764d5342803e52d0a508028ac61a1821af01aeece2a1b4e0e2e072f8c88c8894cd7d08ac19e81a5d05e20f91341c44df0f3782f10c8d992cc40b90d780dfe683b16d70c0d0636428d2483c8ab4c960cf34cf11086233eb062b8cfb9150c097a1a08a1a55198e066a10dd0f375a06a19880cd221ba0ce00d2e19af83d3911f6847e57cea1af01b4e0dc70375037b81c5c0e4719fa81209092c0455024622add140c0b2e0523a287d903c11f9091a088e024622a99143c0b16627707c842f10c9643bc42bf867c807c843bc22c1c1f2e85e2358b08fb458303e5d67a233cd4358a1ac90d68866206638333c0d280d2f06730cf480904845502cc0ab78447326c858b8307c6718923715ad0636463ba30dc165e2772457721a610cca1a76161c1f22670c0f3759de22bf8677c8b0e0ef107c842f1335599db01f2109e805e219c124a202a2c100511f6b38e4331019b00d2804604230a115408ac088e07a7212090ce28cc706978ce890d780d7719c52f9d823f218d918dc8da706f70397c67260c77464782f9c191c8552450f82c58670a291e0c6c865106378c81d165c9dca0ce004f467050be7058b8552821d021e84174265d0be21812668023ee436e0a0609193211226108fb599d223ed0c6c866c4336a33790cc40cc70333034b80d620695068b8498066d40482444702a99123e058e028d231dd0caa9dca11f68636422a8c9c9156e8be7049701549192e146a094012ea634b045605fd055c8200223ed08c084614223022389a841e140f70ccb2080085a959a3a14940a4c07b8054721a390cc406b10930013700c6cb3302445332c475781e1409b83337447da49810d6286b443310333c0cd80ce60230a1181111c499a14ae06364547247910d1c9bd945f39a6a8f0c9bd9836701b5597442cb9903ccbed0ebc04dc665109be0f35331645f3014b0664290d3432f048d4330c1001151c868e468fa19880cca066103370118508c08446255f05a95985a434d0cc28cce43310333c0d500d4702d8a1978d98413d00cbc326942d4a1a391a3e86904331019940ccc06a0035501ac00b6291bc0c0b1264200d0400447dacad108cc0468638f0af70f9906700358835b996241005642616aa17ccc3d612de20ba17fe2bb417dd0bff026aa26bd097017fa0b0ac8e208fc8c6e44fd813f8523c100508fc847c447d27cc190ec25b98ebcc8614a8e31fb6543047e46d38371c0dd40dee070f8389c1c5c0e4719652cb3409188a1e362f047e44830281989f431b9640e8b4e431e0287c642c165a11f6847e431b231b90af88afb42ce02cdc0c34048c464721234191e0482463ba2fdd0a44100109b8328a08698caa4650432954547215190a5a0856081b12604358a19880cd8068e0230a1519088c4426498c06bc070f838b994e420dc5c3c100508fc999119458aee008f89f306351324b08c1040045472151908384972483c85f238b50400454726f9c2a342c3d1cb4716917ce06364332296d93862866502fc9d0982d4a18d90d1c8d1f4deca19880cca06a0035881aa80c0c8be605f39b73855d2166863bcaee18b3418d91a5c06b1063ba166817ee2aea0b182a9a3e6020ba436e123214ae2a3a080088fb42048102810fe0440024081371920c34391a1e8662066381aa00d4206b236052bb862c105aa58dca2f3c172e2a5e0cd88cdf43310333c0d4006b106ab9b0285f38c7a063bc19b10cdc8cdf494aa19880cca0ccf03500347c1aae7286117e866c466fa1988199e06a003588355cd81cc8d839c4c7ac47d413e58d24aee1826419880d6249820cd8866e466fa19880cca0ccf0350019f01aae4d3a08028e5f4d3e21af010ec086f23ab05a858d58b4f835c8381c557cc844246418d1643818d611bcc6a20b548c6e4623018918b8435dc3322934e140c291e62d6130a0dc0c7ba12de04b862cf198318dd072a4396a1ae41afc06b8036901b44fb7ca1bc803418718eb4c755143c688609342cfe0d780d9606cf811c047d419c163c2866205f3198785fba55583692369d0d7206bc63e1100643972a1bc0d7206ce047d2235976bc36f80e540e36471b2a35637d2a353d51047e4d7a823782464337d25e48ccf02fc8355c302c8e58639411f20b5286704339219880cca06a803511b09828404ea835e035dccc8c14302774309862fc11f918dc8da707170397c09189238169d06a950f7064c82d4ac7044e3411f911ce11493c3104dc637d06790687012d4274414305d7cbb6a170c139216f68534152f056063770bfa022b04d2832f2b1584df0eb68200a16a91aee06e006ff038d816f693b142f282a5914fe0bb7041721090260c11f9630231ba087cc692091888e6105d0a7f105d3193023f24d78268a318e447d211f10d780da7071704449169e8926024d048c829f029f816f68a6f105d319008030b4f4593121a821c810f0417438d81caec5f608fc8c6e438ca38d90d7206bc038a8369c1cbe111245a7a2c980b241113091906200b6305aa58ba87b9d0c6a8a96454ba17680b942dee258a16aa0b52863246332187491cc2ded0c28323a0b003bde22a269ce56045102080285aa425d012e43f982dee6098056062c10474023e2c45436745c2023f419780ad4c4da0c0c860545f3a1df831b21aa10d528662066381ac40d6c0c7745f3a931882e84018200216a50c6c8525029301ee00fa007c842a226f650d1c8d1f4348219880cca0666035881aa80d60645a5a1c291e0f6a93d71f8f1b17169d04dc0b6527ab8302cbe78200416a50c6cb05e189122d7c0b600c0f030403a981f6ea755062f21ab90d6086620333019840d2004dc10a496ca8200216a509e8311644a30251c094804a5039d01e140f24275633a704dc622106b961130c3723bd04960919084f021409d78200216a50c6cb088187a0ac0861f08525029301f400f908f9742a225b5c0d1c86904303219880ccc06b10358031990c64864833a92b0c527e079e4f3fc2f9d0d9c10050b548c6e53368a1bc619011304d0d868a80d780d9f0370023e908f888ee023b07d25105c86d24210021180d7206e5038a816a1169e8b3706472323c193e0c9e0523a13300f420506073d03cdc619207b14613045904f1e85be16f7058239df04004200a11f90b52b089435c81b381b7c0e07038701c5411f4847c446b011d011dc04760246236991b4e86d446bb01af01af606fc0386835dc0e120e060417215a00840084704230c2850a4a0a4f03e4216091114c22d4e6c058202d521ec5184c1b37062fa18680c38061e1847a459016f6854115da04a3d0b402bde0c6caef647d72323cdbe47dd80fb4ad9a60fa11fa08fc874103dc01f081eeea7541839ac1e808f886ce435c81b480db030710919047e423a012310da486b903670c1c847d454d1586423590fcc10050b54847402ce011f1425886ce435c837dc0e10070c0727815a00af885da1830210b42a0c127121aeb212080088fb440b0205c08cc0468024001db01dbe076442c10c145145eac663b2e85160613031992e80693a080088fb57e7a2058102e048003b603b7c0cbc04f402b0015a8117404dc0d9b8c0d95ec28ac603b32c0581d76901260670ecf551a879e4319411f94cda286f0477011f10d9c8d9e46cfa1b410d720d76035e035ec0d7006c4036901b601b8c070803860393c0e6806c203730377c1c3c071c06f7038b97fbc11f95fc8a66d14378bfd408f886ce46cf2367d0da086b906bb01af01af606b8036201b480db00dc6038401c301c9e0734036101b981bbe0e1e038e037b81c5c06e106ff8b2f4246411f90c6c8474024621b490d72070e038a8bbd9191e21df0302a30980d508c5f433101870d0143b3d546a4f5e0d9c8d9e436821ae41aec0d7b035c037dc0e10070c038c8393c1c2e071c039281b841bfe2cbd02b4ac5982d4a18d95e588b5f02d80303c0c1006090305018e81d4c0b57032f015805f2284dc17cc22b1809e80400423f29dd90d5c8d5e46afa1ac10cc40cc70332819980cc206780342819b80d540cfa0302a17e017f407ae57aaa3d195e602f9d435e0369c0918ac6744ff86a1c4e3c16a90dc00e360cf329e40d27c44c10d780d7706cf837f811f4af1e08f904f4026e0100111f6a7764357235791abe86b043310331c0cca06660330819c00cea0d0e033c01a141a6e066e0355033e80c0a860642fc02fe80f5caf5557980bd580fcaaf61456301f815eca846c02368120926a8040d450781181109e13aa2db484e4422301401210c100522609a2a035e01b341b3e0dfa06ff023e908f8af123cbd05805e930f6e48090143012dc097f481621af01b8e06ea06f70135922de291e5e602f3b03f022b18226086bc06bb836580d9a0d9f06fd037f811f4af1308f908fb5799211b008da048249aa0283c0b300472125f16da4298856c820027b5126c6096625db2f08089821af01aee0d9603668367c1bf40dfe047d211f15e3cbc4e1ecc85802daf0401423f2237c35ea082e4246221780da48549435c82b7cd37411c10802840e042384ec40a928542423a023b83e929a3327110401423f21578158c05651686823e908f8aef4423a011d809188da7435e035dc3f9220ba18ee861c18bf0c6e42cb18a597102b9e15d542ed00d6f0bb680802847e46372bae9093208e610bca861d148e8c9e037aa1bd90d720d76035c01b080d94082e4d7102118266411f911ce050c23a1040042d4a1494149e0f97461301601110c28d80802847e575f0bae9093408e61757a1ae40d7006d204172211833cc86bc06f70387c1c5c7cc208fc88e704b7067ec2464100508fc848c4369236990d720d76036481b3008e0840e11df070e038aac7c83df219780b0087e6080288df174aa23985c14882e456f81ae10d7486be435c835d81afc0dbe06fd81bf01c6e05aa53c802ded0a849d8a0802847e424621b491b4c8da7436a21b550d720d76035e035ec1afc0dbe037a81c540d9806e90713035dc204c06e40398820b9427e0857173c845c4523cb99c637411f918dcae65570d0b19c091886d246d321b550d720d7606bf01bd40e2a0e2603988291d143e2d0e2deb047e42d5231b917fe2e43424d0126409302e4c56a682d390e2a8716435c835d81b8c06e803910377c098a04d54282a26bd0bb2063c0bfd05aa463722ffc148ea179437aa18f00d720dc635450401423f22ffc091886d246d321b510d720d7606bd836f80dea070e038a81b140d9806e906f3038981c8c06e402628b894148e850c050f823bd10ae21b153c805fe8637228d858a22b60492d8b4e826e0b194599a2d47451b0b81d6b9c31b95c269af5570521af0193e06f00a0b047e424621b491b4c86b906bb037780e2a0e265ac5047e424d077e4d7ac11f9140e2db2446f8b7a45bfc048c4d7aa1af10dbc10050b5486d246d3a1b510d7206bc06bd837ec1c2c072406bb81c241c6c082e42b48217857ae054a42b8a1714617c100508fc8c6e42d002b7c5b98048c4369236991b4e86d5435c835d80d780d7e06fd839180e50073506bb840980e62082e4647221785b6e054a465ba4518315410050b5488e7047306bd5105c86bc035c21ae91c8e07360d10a1ae41aec0dfb03940b6dc196e862a42ed045182a5416a917fe0bfe48a3017602a54100508fc85aa45ff8b65558a2870e470f2387d0e2086b906bb01af01af606d206e3037dc0dfc0d9606c38373c0e42048c4263011c135c408e604230211d6be4100508fc85aa45ff8b5e1093408e610dba2d390d780715438b235dc1bf40dfe035c835d8105c8dc60373038fc08400846042381318132c8bee42d90171161f411f9091886d2435c81b250dcc11f918dcad5e024621b491b4c86b906bb037780e1c071507130b58858a20b4e459fa18f0282c31b90a0a863c02c81275823f2126811cc2d554d7aa1af00de00e2e0b7a05058200ab534169c8715471721ae40d7806b85a750c6e464f8b1450a0a871146bf06f18200a11f935bc2d390523a1bd51bdc86b9035e01ae00da4048c447307eb0417411f918dc8506024c812310da48da6436a21b550d720d7606bd835f80d8206c9038a838f81c4c06e40398813185a1c0b4e458b0aeec0f42079a10dca1640191c8651032f0b4590a022c1c0f3d2d0f560e22f9c0c0c86a9466381ad9498c13d160ac7cdc637411f918dc86ce46cf2367d0da086b906bb01af01af606b8036201b480db00dc60374037580dda0df7038401c300e320722072781cb80e6806c203730377c1c2e0e1e038e038fc0e4a0dee071701b841bfe048c424b0b2f40ad204dc166d085e5148ea187450f03278098c2bc059a509ff051b0b34058a20b4e50dba6c5c140e0e7a16662c8396320b1945994873a03c28197958a423ed59068481074f81d250cbc2c12073d2b0603442a1b7432882c59619c10050b548c6e423a01670169cac8d5633a16402e000c8e4f65ab2752a6c082e446f829b8594a0b7b4dc7245b008a0aca342e2898688a3014f82a5416a916f69b8e425801320179e1732080285aa4263022dd081c1f8d453f0227c0c4c057c45bda2b780a948b8e02e202658282c31b90ad0212c5628816590af88a47431e014f80a1a18a60ad204dc02b50b1ed143c1b170523ab1445a7431b9098c2c651637085e5148ea187428683278578007a1162ea279c3ccc16a50c6cac5105a722cb856d804f458bb217942c82187832f294a863722878362e15360523a2d39193eb16657a489ff051b0af6962b41005105c88df5889065e16280b144436e8a0757731f2518dd040146372b04858300c8e50dba19440b3a0b16161ea54d8105c8a6e0573a30bd0b5485b202e2815082a54b095586607a955fa22fe808ac08e70b3721271084c22de0b54ac1c45f3818190d5086a943310331c0d6c064c4307068e115ce85cd4f7b0636560aab07818ee86b1433101a2828d42f9c23a6181a0c6c8c774358a7768d8f431b90c9c0c9f15cd07a945fd0474c302c10050b548c6e446f81388105c88e615f4814150c780c8f03270327c290a0b4e42b8a2cb8362e053605bda173457f42bee15f90fba831b2afd1363c0c774284014283d241ec9141c1ea657dc07b243d4a30f945d418d9363c0c774d368877d09ec100517fe0a070d10a6725436e859d022d010b408580adf02a5213b8228c062a3fcb07be47bd219795bf416a914dc0548029b094505bdc31b942f28a4750c3a323c0a1a0a1e064f0131857802bc243df23de91ebe865e02c02bbc951a019791814100546ba84ca4210889f8d4d93d791aea4eb844fca8d0d55411f9120c048d032f2ba182d5217100b92261a11f48d9e46cfa35d80d780dae0717062a424ac434c943416a54b509ed449b18259c12fc89560b63047e46372ac1d146c0492024a028180a0821c0047d21b391b3e86b9035e01b100dd0072e07170323956c684dc02b003d1856f68fff03c281ee00f8087c210cf262a4158c04f403df23de935360c2602c00c6682d4a18d918dcab6550cf262a4169c856505970196456c0294a073d0ac5056d28bd602f6041643d64a8d01d6c04f40d9ba29287ff87a08563846487ff8ad7d31521e82361e10061ffe07a0447da31b9433c8b4e42af0196456042b3f44db0289c145e079a07a303cf90f420e7a075b01e6133be0c26026b225b809048c66425901e6508e406ae461f045304ebc100111f68f37159b21020081204810753075fc747cac310f342b2942b203d180f002b2a0e7781f681f5c9a9b027a229283b62b198200a6c3c0b52ab1f42d803b7c1f6e87ae4a07a2978afdcac5049f82b190e7781ea109e85b8e080088fb4233011a009e8765e080085a944a30251c094804a5075781e48b9a41e341f5e87be03f283b3cfbb496914d502a311519aabfc560005821f5f0581274d058003c683e5c0f7c07e5026e0158008fcaaee4493023e90d9c8d9f435c81af00e5c0dee557b047e42d5231b917fe2ac445630ab2855780a47437aa1bd91bdc86f8435c835d80d780d7e06cb81b481b8c06e8038901b981c7e0d9f038c0837c11f4847c45a7223bd09220b3f432c818f02e7ca93a18dc872e50afa1ae40dea07153e6d21a502d42291d0e2a8506035c81cb955dc291d0a0c0401423f2a93011f4847c42370249811bc0491151a8a8d854c4253b421302178555485801d2d0c6e553ca287c191c8c8f02c0016a50b548f6646130279c4f1e8b5602df0aa0c1f748ac6097004449228605a8435e01c550e2c86cd06ff038d80e4c06b906bb02a5916f6861806e301ba01ccc05d408a5013150a3410010a600be612db01819081a86a942560331c0d4a717e0b000f6643d52309813ce120455358a96d1f748c8f029889e3d17cc04ac348f05aa4563044490d780dfe071b02a590a9285c624390c6e4813214380d780c8e4713838b8feec16a918dc8bff0647232d8169c8715438b21ae41aec0dc60373038fc098c138e5469047e463721b391b3c8d9f50d6a1ae41aec06bc0563037180e2406e6071f838b83fba0c8e4fbaa287c124e04c611aeaa3482c00fc782c00ecf82c00f3e87ff816007e343ffc4cda286f1490a11d811dc298714e48291d0a0c2a0507eb01fb00e9c0ed603c801f001f3c07b444f38a86c53189b0e0b548fff0237023e91b3c86d046bb035ec1afe0dff026e0a7910abc0abe02b101f790fb28535022684ec4152e96bd084b0c6e54f4a11b811f48d9e46cfa35d80d780dae070b838b853daa9f4459381644191c865852ff0401424aa2d390844057a0577815c94bfc31b95292a923032c0c8e863729c9450088c8e4593a8288637211b811f486ce46cf21b410d720d7606bd81bc81b5c0e17073301b841bfe29d00288a19605292856a53890c6e47ff8287c191ca6c354e22a1d5457437b94e3e86bc02370367c47d431b91ffe050614c6220bc08dc08fa4367236790d720d76037901c200e18073406d701b980ad0299d07aba287c191c8c8f14d481f790b2a044d092b0fff03d0231b908980495464f0133109520c2613c7a14c017cc9e0e0b548c6e4266848110a228651032c032d815ee853e05bda16f8366e294d4f84a307c0c3c317e18dca725141a8323950d4a0120e0c8e0e435c81af00d7006d206cf87d2447d46049158c2962063722ffc191ca8044593811b811f48d9e46cfa1b411aec06bc06bd836b81c7e07250733038b81bfe049545a7211300af2276905f781860328431b90c780a1f1392a11b811f486ce46cfa1b410d7206bc06bd836e80e10070c0fbaa1b8424da853e0547812f0261418d918ee91e133fd12021e9d047e46372a4c10c780a1f1392a11b811f486ce46cf2367d0d720d76035e037180dcc0e3f026309c153eea8927059308d740b041e760c20193218dc8fff06472a01108dc08fa46cf2367d1aec06bc06d7038384d86a1ad45939278863722ffc08f886ce46cf2367d0da086b906bb01af01af606c406e301ba01bac06f2038401c300e240e4f06d70385c1ccc0dee0707038b80dc20dff0523a1418516ea1ad42af0a36c51ec0c8e540222c9c08dc049542268112051e0159a18dc863c065b07dd515f485910ad1040142d5231b9191ca80445938103808dc08b6024aa10880898042102628a3704ed2054a45bda2eb80ba89f22151e261a080285aa463722ffc0c34065806472323c164e0b4e4597015e0518c846e024aa11340890042202b3215294ed267f2505c05aa53aa09cd84eaa280742d5216c80c52850c145c226d817f421e20c6d05820f510fff07eb01fb00e9c0ed603c801f001f3c28a54d87040142d5231b9191ca80442ca012554f88042124492890145109c95402431b908dc289d02bf232d859f416a918dc853e05bdaa259196c230115f50c6e464722cf815f4856842ca27c4863723ffc0c34065806472323c50d4846e143a815a050f4049542ca81f7950f6853e0314a2af843da850c04db0f57859f057c8200a108422d4097f4276062982d5216504f880a6e05bda14f9409c1cb93dc886b9023b01b3823e410050b548bff1421011f10d9c8d9e46cfa1b410d720d76035e035ec0d7006c0037901c200e180712070b838381bfe082e453f02cf80af88568446f016504f880b7b462781754176c051142a522a590860845805338ace8200a11d811dc082e435c21ae90d720d7606df037980e50051153c806298200a1cc91ccc86b906bb01ae01b3c40c2164e28121414011f11b3c9a71504b0401423b015e92aa410050b5486ce46cf21b41435a86b906bb035ec158c06b8037d037fc105c8a7e13b482ded0a7005d50a9505aa446f023e91b3c86d046bb035ec1c2e0e66037089f1016f685d505db04c28200a31b94f78047c4367236791b3e86d0435c835d80d780d7b035c037180dd00dd6037901c040e44072e06d7036dc0e080e1707330363c1c1c06e10417232391ffe27bf1361a10050b548bff0593886b54fa80495446f099e10a80042d05bda118822e827260acd0401423f22ffc092227c2026289f144cf0854002168217c0bfc09ae0288a138900346c3122e806160ae90bff044f022582b3429f80ad499e20a6c2dee0802847e42d5231b91ffe04760477020b93dc806b8435d235dd3d8c0c8e435c835d80d780c8f06c701b381b6c0dbe037c837ec1c0e0715071f01c900e640de60381023e90a228926024889df40b0407d953c802ded179e098642e482e58328412e081ac18d94f000c5f43572357d0cc40665035889cb50d540c774653860583032717d23d21aa60c6c861c0f8d8c7785a724449165c057902af09d75158c9d920b52863646078182062fc10010b5286364293029380f7007d007d3869a055b416a922e8054a42e281710d35c9d8522e80bcf0a9505aa45bda14e00bca152a4e6c275413aa89d610b041f224eac04dc4ea705820f1505821f6f05821eef05aa539e02ded0c301a6b42f8818190d5086a943310331c4e5a86a513a224528d8542ffc4b6a8bef50fa212a40b041c5f42980fae82df045d04e4c273552daa1350231416083ed416a94e5a86620354018190be21a6b45cb097f82d4a18d90d4006b102d8a31dd0bf28af60bea4a3e0b548c6e536a8196016f685be4e390401437aa40d06f74100518dca6fa023e21b391b3e86b9035e01ae00e10070c06f7038b8105c8a47450f832d815f4857e42b4229f84e0a8591169d0fff07eb01fb00e9c0ed603c801f001f3c0f5743eca26d88b34100508fc85a947ff811d811dc082e435c27b180d7226c2436701bd40e2a0579047d2291d124c0a1f05a703d5d1fac07ec03c801f001f3c07b444db013d0184c0bfa02b006cdc0c0a8c5f4354218788ac4100508fc8fff031309adc4d848540029f020b90d7086b9036701c5411f4847c4493015e4169c05820fb304014637299e10d7206ce037a811f1148e8476065b09a204174100518dc88de0f63023e9105c86ce46cfa11d80a8006b9035e01c301bdc111f0afd040142d5231b91ffe259407eb01fb00e9c0ed603c801f001f3c04dc12d1096e04cc8a66d133f89a050c780c46031a2319d0b8a0b7b508f01758148e8cb61344020b908ec78360d748d7a4f63035d81af6070d0385126b92a0a99c4fb1410050e54872d435c835f80d7006d120610401435c01c200e18082e42b4011d857dc16a90c4823f6130f0b7b838ca38d91c6e86b9035e035f80d9c0da7035f1f6f87ff83f194c0625414647898d10b9a26574396235ec15fe07d945e3a51487ff82bfc0fb28bc7031a218680c4a07b444f3099314b3a1b4208f88471129da10980ac0040044bd094511af606f406f78291d0a0c051142668908d483c06650206a19b80ce424214840a1060943410050b548fff130e0987816f68719438d238dd0d720d7606bf01b380e5006be023e220b908ea0c56057f818d10bd01f660c2824f118cf040142d523ffc0e548e56439628fd80d720d7606bd87d743eac07190733037fc08f8882e45bda45d010bc0614032822bfc0b88054a0fb3040142d5231b91ffe063c12f221ca91cae872c4396a1ae40d780d7b06bf01ae00e320dee037081b44105c8a47423e210b810bc0658032d02bfc0fb2a3bc05bda1798261496f4080285aa463723ffc4b8408fa423e2237815fe07d952e6217980c688635432c0311c0b940a47529da37b910bc06bc06ff054a82d5231b916f68719435c81bd40e480a47430c81960633c31b91b3e9f5d435e0196089143ffc0c44063445e382bfc3ecc11f9124c8e5e25f816a608028bff02b321c191c1e86b906bd81ae00e240e2f041726bec5a741af08134100126c6040d4255097e91c2a9651268c11b811f486d146bf01cb52ce435ed28a411b811f486ce436821ae41af607190370a38d8200a957d081c046e047d21b391b3c8d9f4368a1ae41aec06bc06bf01b100e2407190397036b81ccc0d8f06f7038381c5c072d0523a86b54ad8847e4637218f049c48622050f87dd53e6a09270593095b508b8118a17fe159a0b548c6e464722c9c092a924212b2095885bdc185021d019423fba86240f9a926a8637293e44ab2863c1271218890cdc943d4a5ea5414593a5518597a13d841722d3921f61ae24a928476087d017904a288b4e46bd81c5059fc1005105c86b8435f21ae41afc0dbe039524c0863728edd191c88de03972782847d41005105c91d711df08fb431b219c00d620d6e0241231dd141e0599377504014637211f10d9c8d9f4368a1ae40d780d7e035c01c200e1807120397038b80e5a082e464722c9c169c8b3f43120945918ce86150ad1062402a00afb8200a35e80dc2082e44bb04c282d522ded474e8719438d238d91c6e8b27035c835d80d780d7e036701c541c4c0da7035f023e9429c11f20b5285ae0b7807da82d5216c849c423a7430a02c9c49e2215d18cf23f608740194124e8073247332399d0d720d76035e01b481c9e0d9e106f88fe047d411f918dc863c10b321960195e0a4746f721be10d780d7e06cf81c6011f48926169d06e0071b241c87ff83f580fd8074e076b01e400f800f9e026e09304148e86f546f721ae40d780719483b0506497f0e37471b0401423f23ffc472e88d602370249811bc2468438ca1c691c6c8e37435c835d80d780d7e036701c900e540de603940369c0d7c047c4417211c43e920426023a83f190f6889e602b0016a918dca49442d90925d0cb078d2476e8c56030a23ea8637292290c340658062b28edd0a2285cd064781335219423ed0b528636463723ffc18ce86344307018650c780c8f0288a133412f405e803eca54b4429a96b5063ba30fc0bf20ca71211a6cbc0b6286650297019c819dc0d3e024122c78485624be18dc856011e9218f0191e240a42e68913420e20401431a21ca90e58872d435c835ec1afc06b806cb81b480dc206d10417211f108ea1f49109f84c28200a3ffc0c340625031201ed113cc243e041721ae10d7486b906bb01b380d9886ca084c241d435e0379c0a2284cd1219011f10da086d146bd835f91c7c11c40c6ca41b1211a19940d540d662ecd056e469b234dd0cc40cc7033084d511a3c7d8619ec0688364908fb4337019c90c4c906031b41b801cae8e360c6ca41649b1a199137b670c6080088fb498a010350954097e499d019f109048665022a819b8230416a916f6861411f528fd821d00650493a01cc91ccc8e67435c835d80d7806d2072783678204c047c4fa48c568200a1ca90e5a86b906bf01ae01c9e06d10417211f108ec047518ad040142d523ffc3c709f5d0fab0319d0d78047c441721cb11cce0476042f035ec22e8065047e3237fc0be205c402a5018192d5e1f66080285aa463723ffc476e865a032c08ea8475a047c43eca7c44105c842e042f08ef016f685e6031a21cb11af606e109850bc7031a217710e5486b90e3b05aa463723239474e872e472fa16c80d7206bc039213cc87ff8287c22c43d5e0da2a38746bf072d8200a31b9191c872e472f2397d0d720d76035e01b380e500d770813078e108f89e5e18ad08fa436721b410da286b906bd835f80e3206e10396816a920e21dfd031a21309176c2dee18dc86583ec52230047d21b391b3c8d9f436821ae41aec06bc06bd81ae01b8c07190397035fc1b5c06e6037d038fc1ccc0dee06ff8291d09e8040042d4a3ffc46be894604a381290094a073a075781e140f20879203ca99d391ab88a3515bc16a918dc8bff04cba1325193c4e32435a855e026e010010b52a349429281498149c074403b081ee00fa00fa745f305a9431b28ce1181e060a075303b7c35648c6642f881ab91abe86620332819840cdc22d21e8d233646511ca10c0d07c211978125546600f7a444f079a8d4d93d8863722c9c164c0c8e450f8131846001e6a080088fb42d4a18d946188bd702f603a7c0ed812294fbb01aa11aae87da43310333c158c06610338034b819be0fbe424121154117e855c423021119116416a518dca3044593832390ca21d0a45ab21fd8fbaa323c43f486ce0ad415a208fc85aa45ff82c9c124e22c649c604c9863728b740f94a2ef4593832390ca21aac42f888b1879bc23ed092a9f7542220323c342804825171a17c40ca0860e11700c66830322a9d23c41aa61abe866503372188856302c980f9084954fbaa15110aaa0c8f0d35a6f650c1c6e8a080084015163012550888044c041721098081a8461420c81068ba1411f918dc8b27049383239132e8a1f098d10d336f72294379d05a9431b21a800d620d6e08e105b187ff83f580fd80ed603e003e7809b805a9463723ffc452486ae46afa19880cca06a00355018190c0aa29a45ab02f983a1487de43d021944113c0c8e42ca8495863723ffc436690ba0647844807abc18400c2486ce18cc86324309213a86afa1994b9dc3ffc0abc21ad07eb01fb00e9c0ed603e003e780ac407d9426e08991157c07de4200210050b548c260236831990d5c86620330889bc081a8b7b421304ec50a6a20ba0800840142d5214d0152e8b8e023681035084c082e4226842586130100511f685aa47ff831990d5c8d5e46afa1988198e06650330819c01a0c06a00342834dc0d3c0d4f068b01209446a85be05bda4ec514ac224002b722c58092a84221117a14e10a02054e163d04004200a3ffc14dc0a67041721f79084c0be60206a12b08f6416a50b62a22f4280848788ddc2359115c139109c28a0f0a350429081b040042d4a881809e82208110f888090a4a0a4f061303199229e15b20b52863647ff8303c0c12060a031c031991abc8d5f4663819940d0a0d37034f01aa809c8856c456ba1458163c855002a886068613068a0633410010b5289460252987f82b0013d043f221fb026e07aa0427479fe09b80611379d08fb431b227d809f80c2634950d8f06e7037b808c484c944d38a47866386b6847da18d943be06054354219880ce006b106b70120942c031de0c0aa13d08f906a88dcc06368200a31b911f486ce46cf2367d0d720d76035e01ae00d800dc6038901cb81b5c0dee071701319148e8a1f04d382698191c8b270feea12550898082e453f011d8218411f909240a06047d213150d9c86b91b8d1fc908e10bcf24390c6e47170397c22262d3a37a479ea11de11f2080284750217026b8288c31b90d9c8d9f483c21ae40d780cb603971982823f237b90df086bc06bf0367c0e306b3208fc8492024a138a823f286390d781f7544930164411f48d9e4368a35d81afc072503969a9e86cf81c981cae08fa50850c6782412115445fc11f942fc86bc06cf811f10932049a0523a4f2c5a7411f91bdc0e2e0523a24dc5a7411f9223a2169435e0367c35ea047c424c8291d0dec86f846bb035f81c3c071802cb0b4e8637237b81cbe687608fc9e384fae81af011f489263eeb0a164291072e50910e5e823f21ca91cae872d435c81af01afc06b8036901c481c5c06d1047d211f1124c1f4924eb06054dec870c42d9290d32575059a0cad0c2734ad0401447d211f13e921f69509f8215c4d741005085c23be0c0a8656492f06a882d5231b91ffe061a04f787c6c41c485b905bb019100ea00fd7508487f603db411f908f886ce435c81b480e10070c0246215a00b382bea0d720d76038a8389893ac100508fc86f5437b237b90d720d76035e01ae00da4072506cf8395c11f4847c4633a7da8105c88e602462237830cc839041d02105451b20e7823f216a53fb28b9f05d3018740c0a87e44354223b80cc4047c433801a000d9c8d9f435c81af00da40dee0523a14180a1a050c024621eb5091a04d2422a1083828e07f650c3a20a60fc90b07100387e49039214704104837611f4a0ae08f9047e463727d3c419c858902c5080a43fb00f674feca18740fc488ee023e2782c57d410050b548fff1060a2538095007914803239793fb00d7603c221bb84ef4827c415a900643972397d0e6286b9035e035f80d9c0d77036a823e908f89f49105707f603fb2861d1ecd20a008fd0fff0fec01ed13fb28fff030e83f1911dc047c436721ae41bac06ed23f51f4a204d05a94feca2e7c0ba4061d0302a6f640d5086a9435521988198e0665034881a800d4a0d5f1043a2c38160e0faf474b0151939d0720e1ffe074e07e321610405e1f660b548c6e47ff818340fda9fd807b7a81e1160e20070fcd1fd9430e81f9911dc047c491689df82d5231b91ffe20494306832181d4e07ed502587f6511f6847e42d4a2e7c174c06054354219880ce006800fec018741ede87e64477011f10d9c86b9036901bb413be850602868143009188f5e424681349115e120a161c1f760fb9202647ff87d3c405a074e02d4a3ffc3fb28b9f02e9018740c0a9bd907e321aa10d5286aa42c201988198e066503eca1a440d4006a506af81519398071d2161c0b070fbb0801c7d7c3ffc1f9c8b07402f047e463723ffc402c858802c483f39169c8e2e435e0367c08f89fd807b3a23b8400e1f8a080285aa5002225380950200d0fec078482412283c80a4801911dc20070f1d0c8e439721ae4d39413d0f3cc11f1245a13c20b5285aa431b23ffc3fbc1f4f0fec01ed13fc8047c436721b410d720d7b038c81b843fc09fd942e682e7c186c0b7b4302a31dd0d5086a943310331c1a0c068502709f8b85ff1a2d87ff823b81f8c861d3fb31fd94fb685a98feb9fd98637218f093e4239c08ea7d1a09e879ea13ce7b1e0b5285cd05cf818150d5086a943310331c1a0c0685030f1fcb84af882e827087dd8fe3c10053f6a11fa0b548636430e830d818ee8c8f0fc427e593f7a1f9408f90401423f27eac3f640f66423a8239c105c8846023704524cf3410053e92847606d3a20b90d78084633cd047e463721ae11aee86b9035e01bd40e2a0da7072f832393f360f66459b811d025ae2d3a08fc88e70287012310924291e0b5488fa436721b410d720d7b038c81b843f162dee166e0a7e0afd0bcf04c3212a4b98c100518dc87b147d7a23b808f886ce435c81bb41bee070c039703239166e050e02bf213c510be1506150c75fe18dc8dee07170397c148e911e169d08fa4fa4847c85cf8174837b27d8211be18660802847e4246223bd08dc06cc4d4f882e8838863488699b7887ff81d38386e1f660b5486ce4368a1ae41afc071903969e3582d521ae10d7c86b906bf01ca81c6e78d60b528cce4e18a333c173e4b0211ce7b560802847e423b1ed78f6a882e8200a11f918dc9f13456307cc0105c88e6023b01231124c049205a72291d196c2cfe223e2d3a0da29f2446bf02f1c0e5a18d208fc8c6e447d211f111be046e02462126409340a4745a72327c2cb416a90d9c86d1435c835f80e32072d05bda179831a416a50d628d664331019940d5006a20b698605823f24d78f2ec16a90d7086be435c835f80e540e37096286348200216a50c6c8c6e42d8a1a810d4286a243310331c0cca066c034501aa01a5e0d2606b3018190c0a8c77464b02f9c0bf008a7028d2323c0a98046042830323908520cb745970ab785639717872b878e1178e18d20802847e43972397d0e6286b9035e035f80d9c0d77036a823e908f8882e423a011b824644d8c25f423ed0a02101446138273c141e04e442360482823f21b4824344402114e15720c3c79ea3d7e11fa11be0a6e0257023e9084a91f91b3d06b846bba1ae40d7806ce06d3823e908f888de023a048c84b7811d814fc047c421821b390d721b020800843502a322a390ab4041c117d0400447da3ffc08cc08cf0234023fc0eb00769076b21db40ee008060203023f83bf007644f4507a2509e405a94f46279e9173e06054355219941abe76aa3b7211d80c650b0e0ead1e77480321cb90d7206ce03ab211f109e81e7a4f3f06cdc319418780c3a0ebb44770ecf8edb0636830e830dce85416a53c620605435421aa91aae866203328333c1a5c0d3f035001ac419ac0d5f066f816c53cb407564319213d413ce086e075da7840230411d8417423e922248926226105a9431b217480eac8c36063ba323c0c3a0fff0767a2cd815768451022b01d713c8a86bc06cf811f111dc061e1d77047e46372369c0db40dee07170397c191c8a1f059b8435c148e98a9091905aa471b0395c16f6863442e28c67835c87198f12818193c5605a94999a6f7031b416a50bf405b14350219881a6c78720b5286a8433101a80999c100514ce08df02a4a2178417418d90c94064815af0bf73a5d05aa4370038d81cae1dfd083882ded0c4a18d208a204560f04875c82bf211f10e1886b90d9d050c04b7040b10d780dc70375037b809aa8a474262a2818202445c60b549ae3483882e5831ac44505a7418d93b609dcc4ef98762cde94279c09ea1b37031b277610c901ddb063ba17e40c0a86a84354a1988198e06790348834b81a7e06a00353034dc0a741c2902a61da78358a19880d506cc20b528636462f22e7c186c0605435421aa50cc40cc70358834dceddc16a50b6286a04351219880cca0d36035401ab81acc0605431b276f90c9069a20c6c8c5e4329031dd0c942b5e0c6c84f20eda0742918de76020c6c9bd24d0501920d25416a50c0c86a8433101a803b5016c618cc861037a504f43b2106364ecf2307c0c5a0c7742fc82e9d096884560ab905a947ff831792dce0b9f061b02cd855b418d93b201d0a463787601366e061218cd05a9431b22d5837a49d8543240192818cc8d5e4663834dc56bc18190d54866506af8184063346f442d4c100111f685a94e77a21fc08800441074f819783ad28b560eb6818190d54866506af813d022a66f4a0c6c84f40de921920de74759c252a22fe0b529d6102d8a1a810cc4066c117f05a942e0017c816fe06364d9b85dbc18bc8c6644f3822fd374c866c45fb832980cc40d2e15751b370e9fa17e80a741bd90e18818150a8c86a84354a73000cc40cc7034881a800d6206a538e91d084e9285aa03a5e0606435421aa50d5486620663819940d2206a0035881a941a3e71d23a1874b617ce31de37b206054e75a15110d508a9e033101a442a6410010b528a87053b014e43a181bd90e1881815081a86a84354a10640cc40cc7034881a680d4006b1069b81a94159e05b14e3a22dfc2b642fdc09e81bc3379b0d6618ef1cfc45fb874040b52922242a326f98dd9c14e437e69bb14e540279cde6c10010b529bd90e1881815151c85464354229d80cc4040d43500297c2d8c6920e2f410012d92841c08c3040042a2220d8dcb4100111f685a9431b213d037a49a0b48e50682818de0648033104da82d780c664338034181a1c060546af21ac10ba005d105cf8331c0ccc0678034281a400a8888360206a12b4109e17314d1d2138508d809d7450784828200214e80bf41bd90302a15110d508836033106e590d22434637cc1ca8394105a9431b21740173e05f902a3231dd0d208648033301ac062f41ac51acc8662033281a380d5006a20dbd860582d4a18d939280546434721a4137b28662033301a800d601c6a0b63040042d4a723114f405d00dec870c4254c2a3a080085a942d8a1a811a8e8662066781a38199c70d238b40606435421aa50d5486620663819940d2206a0035881a941a3e0d5f0df9a16a50c6c9c6602a22295c14bc052e02a6016c5372c85f905cf831dd183e317a080085a94543810a4081a841a0dfa218445c3c71090a5c1c4a0e2a0a8e8330a19910cc40665035404cc83034434d086a06644667270c52d9206650667835981a8e6c060d1c8d1f4deca19880cca06a0035881aa8d80c16a538289c3202d8a1a811a8e8662066781a38199c1c360869854682002434c151c8a5e24b9053a385f06614df006648e16015190bf46f66384a04350b649b3085f38295c0a889bb937b304004930218040d648d6646b3a6f64198e06650333015111a5e066406938295c14bc054c372105a94e05249810d628d664331019940d5006a209998c0782d4a18190d5086aa4331019940cc2069103500347c0b629bf8429d0151114ae0a5e02a6017e8dcb41001244491e4453d12a6829d05b18200216a50cbc06064911247910d508662033081a800a7405b1452f925c82d4a17c80b800b7f054726e88decc19880cca06a806b31bd38351219941acc69a20d1c8d1f4331019940d6206aa0930060588d89ab382d8a699c33fa1a82366e319a0b528636463ba682d0cc406a00d1c016c518cc915520c505a94358a35990cc40665035401ab80d4411990c0d0bf70cad05a9431b217400bf2054449448c7782d8a455c347416a50c6c9ba602d8a1a850d448cc7033281ab41acc0621373305a942f902dfc23e2317a0c6c868e4348219880ccc06b10358031dd0ca4317a2304317a0bf40bf736f904004302a1aa10cc40661069701035109c1572080285aa447d21b391b3c8d9f435c835d80d7806b8038c835fc1bbe0dee041722ded148e916c084b1b1e18ef05a9454724aa02a341001151c9b71420e049e8350416c50bf231de080085a9454721519208c041c02d8a11850ba00cdf48f406058da0210d436c4866236bd068e03540682c208c6ace0b528636435006d38151c8d1f4348219940ccc06aa0358018150c648c66432902e7cd1c410010b5291dc020e016c508c2866e466fa1994199e0d1f06ab815190ba018160b5286364b6505b2418cc86064302a192016fe699e0d5c8d5f4331019940d4006b103551b0282fd060582d4a18d9363c0c77461f86c8c0b6286a14663819e81a1e04b513af0be602960181923c884352d9305a94358a35990cc40665035401a8889a411f90b548bff02ce824d8344204c5340f09e70c6509af426b210b045b416a916f684b122d505b142fc86058200a1b241b7c103708e112600302a16a50c6c8bf72d3b04c24257010b8417411d859fc16a935de31ba08fc872a4d7691318200a35dc1b3e047c447d2239882d43058182e319e08fc8e574396a1af01afc0e2e036882d3d093411f2357431de20e2261a08028420023822c7c44fc11f90dca86e6435c835d80da40d9e037b01231279211f208fc8a060d658265d0dcc8d7606cf01c58206c23ea08fc84910493823e90b5091141b3f0a570d5ea151119760d1f48991abb8872247749b3c14e435725dbe2ede8be70c0d128a0a890d77037001309130c896f32f91a670c0b05a9431b2303c0c100631432f11d8832f05af030341e791e6e07a107a302af8184c065e0d4d8c66826281ba00e44681e1aec1aea0c32319e0d7806e0251d05a943572357d0cc40665035001aa80c0c860545f313338200214040c200c66431822f18177e0c3e027085cc509c8841d095b05a94d40031990c64861222a91a7e0b53041a095b0bbf05dd85b183972397d0e6286b9035e035f81b1c0d77036a973a8613063086df128e86bb0e66853382c7c2ab41c542d4430dc0c383d9a0a08688a0cc406b105fb8c7782d4a18d934b80c774358a35990cc40665035701a882da618ca0b52863642fc819480b629a460c650b170c990636434001ac418ee85fc028504d184af0b7b8200223ed08cc08cf09c90c664ba004e4827a1a45891a063688a706a082d4a18d917ac0bd703ed219780bc40c26239b08fb431b213f0270c1840273419f04bf416a50c6c86a003589a2382b085f4887d86d282d4a18d90c900c1e0b698c06863721cb80e68675626e8859c23f10d5f433281aa809b848a60d90678e22f616c6164e194218dc8dee072f866f8523c32390a20291e08fc86f5437c21ae41afc06d2038c121b831b219c119cc8662066781aa00d5c06b408cf86058cd08636831b232580c924766135e84d542ec85fe8d00840184b709de83588c778463a119108b048760d6291dd0c0b05d516f705aa4369236991b4e86b906bb01af01b7c06e903770375c1c6c097f427102578131c09de45bda2ebc26b419880cd811820b5486e0071b12218200a231d27160458105d06364338233990cc40ccf035701ad018cc8632460f99d4865b8c8e861b8c778cce86698339e05603355047e426d026d80f0487804cde989d863721b391b3e86b9035e01b600e5c0dee024e2291d0b3a0a07191d06d246d3a1ae40d7806c90367036f81aee17720cd90624c23e41005160e078d4a002626c2f140f074bf6082e895905cd12fd4988c3149047e4cc8a35dd0d780da7313b06a80357018190c90319a08fc89060cc421478200c872e472fa1ae40d7806ce06bb8663908028877021c082e8200a61fc08f2986e041724e943c044ac8cc341aa0303466040f0489b62e690e5f091c11128ca4865c832f61909026e18da8257082e858381e353108187f023ca367d0d780dee0c860a47826e06599161c078a455f8100510ee0438041721ae10d7206f5310304014ca9821dc0870082e435c21ae91aee8d7a435c835d80d780d7b037a81c540e6406ee072f81bb0c66c10050abc19360ca5820b926e8194a4c42078d821c99358c9e847e8200a11f908e2186e0c89211e009b8192f42af064d0326c082e435c235dd0d7206bc037a844490928291e087805620f1504014c4201e3526e80877105d04014637221dc105c86b8435d235dd0d720d76035e01bd40e2a06cc03748371c1cbe191c450f843d0c74411f918dc8a47424a01410140c63d20c0c8c664319219488c14642d161c078a42b101370311861f6140c1e0231dc190842af187a826e011f918dc97720c740291d0924049402820281811f486ce46cfa1ae40d780d9706e301ba00e5c0e2e02628323931520b4e432c85464477c1bd51bdc86b9035e01ae01b3e61d20c6c8506028603c1d315c84e843310343d0d5006ae0663818150c6486b2233d047c4367236791b3e86b906bb01af01bac06ed0397039981bdc0e2e023f231b909c417720c5f228d8092805040c5482d39191c878d46578626c13be3c1e18dc8a4742830287c0a180c8e4783a2c9c315c8662035401ab80c0c8c6642f881838328418d91a1c06b10274a187063bc11f918dc84940282049585a7411f909e81893023e21b390d7206d2024621258a00418d9187c13d74357219881a1c06b109a304e9823f211c42e0e048c436921ae40d9c5e86160e05a4027a050012ee404960c14261b8c40414180a1816f31e0f17722f4117722ff108d6027a17438c31a61b42e5c18780bf3186f823f2241825c018660200a11f111f4986e0237082e827a17e9823a97d7857f061a82fcc5f4608fc890609700614d1b3e86bc0b961112823f231b92fd489060c2722bf825c0185343672367d0d7206bc0397037b82224900630290401423e223e908dc17ac105d04014c1d240190e5c8e5f435c81af00d9c0d770c1fa60f811f4846e0417213d0bec411f1160e0b0e03c6a5d903c5411f918dc84f40bb9060ad2fb01828023e21b391b3e86b9035e01cb81bdc1814222518120c02860892f408dee461301af02e848d9f20850401423f231b925c0047c441721b391b3e846e035c81af02714872e06f701250164e448608028c6e458384dd0105c846e047d24e290d9c9078459381ae4166e498e0802847e4bfc04b80105c846e047d24e290d9c8494035c84df81b2e23be080297a0437aa37b90d7206bc035c0365c0dc0082e4477a1e0112dc04ae12ff17e62fb51130435e0367cbd0c11f9200c872e4398a1ae41afc06ce036a81231092c1400457f17118bdf85f44a00411d8bea43c1d08ec09e703c6a11c408ea5c12080285aa457f044c10d780d7706cf837f81c6c047c447d25eb0105c884702c101e29152e93b1243f047e424b012310da48da646d3a1ae41aec06bc036701bd41bf607150366035dc2f488afe023e25ead08ec5c3e0802882e42c1016000f14878d44771388827a05dc82f40174411f50636458381e35184c16d70633218150d5c8d5e43310331c1a1c06b10342831dd138e86540329027fc09d20a4742860f078200a10382ef6858502380309808f28c664238811d40d5c8f0743310283c1a1c13a208f890260238811d81e0e878d450784f5d229a13a20c2017314ba00c66831b214e40a88868e468fa19880cca06b10355031dd17ee181608fc851c028f040190e5c8e5e472fa1cc50d720d76035e035f80d9c06e906bb81b540ac41750024621258b85c100508fc8906027a05b5c0c0a85f803c024e94105c973e023ca2358184c0c664272a3579198e1a160802842e042b84d8868b051a8200a11f9118e8464422c0116491f41e090ac05caa184c139609e80610028089c7858702afc3c542c980ac23c5e11f686364b8b041e50d5086a943310331c0ce00680035881a1409049718063ba140809e80610138f05fc21cb089708c90509045782fe8133c91970c0b047c423a016003c6c18d90a349365133f0b07058701614b4dc24dcb80411d011ce078d4783a4f5d187c114d13ad047e4637212640a20047c43672367d0d7206bc0397038b8191c8590169d13d7461f04b5835743a7c0ed81229435525b250cca0435052f0347c547416a50ad88c5e429711548b6b818150c0c90600b6921ab90cc406a0035890c682d4a30982a1213960d5496bc4332830dc921c2e7c2d8c16a50c6c8632463321948173e0c1f05bf96bf8a380400820021aa10d548d57433101994199e0661068f8337ca33c31dd220416c6171c2dee0c6c86a84355219880cca06b106af92078358a35990cc40665034701990a93c1aa10d5486620332819841a3e549e095a139a0b528661466721988199e068e03540351c0a88860642e005b1863ba4188999c100518dc865c065f814700a3c05200291032f80b421526026e059941f6c07c907db83a3c0ec80f7703c501f700f900f16064721cb91cbc8e5f435c835d80d780dbe036c835dc105c842604730127108a2045a021601ea10ac00bfa0b3722ee8261423ed240890ef0302a12091aae844506678337c45fc1001080285a9463722afc2ca285240292814980f1207d103ea032390bc40e5e472fa4ecc1aec06bc0a9c8f4e82f101001080285a94637258d109440947025201e201e4c07960647239791cbe8d76035e01b641aee082e44730127108a2045a03c12464d17f406a848cb04d08200231b92bf484020403010d42c1c1628479701f541fbc1609191d16154397239790d720d7606df01b642c3c8f2703e916098aa3a54d113ce128e0affa582508a207b04473849c8637232390bd407e44acea54d113ce5642181c07ee03f3254d113ce55e20802872e472fa1ae40d7806c90367035dc105c88e6279b15474230219b9226a4aba0a724ece08008401447da31b90ac415de4220011041cec074503a803a9c1d2c8c8e472f2397d1aec06bc036c835dc105c88e6024e211680e7c853908c9a2fe88fdc1001080285a9431b231b92b9c15b946070303c0c100f2e03ea83f7818bc8c8e4ad706ae8200a31b90eb0076203b601db40ee00ecf4647239791cbe8d76035e01b641aee082e44730127108a2045a0928075c82002100518dc95a742f503c9c0fa407ee0914a32390d508e5f433101af00cc20d770206a10984174551d2a6889e70abc0565c2b32159d0acda3c3826d03c1a1f0c13680f5b0c6e4ab48c8e83dc84da07a7c31b92b200c8e439721ae41b7c128e2b0b05aa463722ffc17bc05f005b3016d80f6c896e026b255a8374416a918dc8bff064721cb92ad286b902da02dbc0f608dbe038f025b892c416a918dc8bff060b8183416ce0b6e07b7a42dc11ce0f5e44efa25b80dda86b924b504004200a1cb91cbc8e5f439821ae41aec06bc06bd81b940db20d770372020b9084c08e60206a12710cc28451022d01988098c066c0354022fd0c0a8606422204a580be2099709b407988200a31b90fcc07e403e601ef80f1c0c8e49b4039791cbe87aa46bb01af00db20d7704172239808b412720b5293d50319231990c3a061102d8a1a811a8e8662066781a38199c10d3255d0401440f81040105e151843a801db41e4c07d107db217880ac404dc2901096e09ad0c6e4a2fa13342a148bba02f102eec0fb80c8e439721ae41b7c04c244b714408a83150882e084ad8a8201370a81c1001285c16a60e745002080085a9431b253b9181e0608075303b7c1f6e87e5462f215880d5c86b04331019980cc206900206a434c0a78151a18dc94640647239791cbe8d76035e01bb80e500dd702710521429b8922947e3a1ed50d54916727af0400447da53382952887f022003a591d1e8e7f42b104f5d1abe8665033708bf8200223ed0b52846604670233c090004060767a1d911d7684f4061301588187c13d74357235791abe86b043310331c0cca0666033c834380d4006b1034281aa80d2009d64272a18152572897b02e884b5847da16a50c6c948607bb83ebd0f6284f4061304f5d0d5c8d5e46afa1988198e0665033801ac40d0a068c069b81ad81a2c04824236014000a3484e64284031dd0b1a064c42b72170417ce299a0ac452020b5488e704efa13b9176c18a209e851ce0d5c8d5f4358219880cca0666033081a800d6206aa03480434c95cc1001184c0c6643572357d0d6086620332819980cc2066e03480103521a611070a8d0ea703b801fb80fcc93db0fb904dc0a2a230381d4e077003cb01f180fa807ee03ee245b87af410050b548c6e464721cb91cbe86b9035e01b381b7c0e360a18a2ee8130c884604af811e516f688e702e6816a50bc40bbf07db81f680f1407c807d7a1ec50b6284f40613030f80d40914e0c61040042d4a50a90a4a052603e4215889d6c23ed28328481039f23a3d09e80c2602b1031990d5c8d5f4331019940d4006b1035504180866450002828876c076f84fb83ae418d9281e1401463b04f883d6416a50c6c8c0f030401eb91f6e8c5e42b101ab91abe86620332819840cdc41ba27c84f7e080088fb42d4a2518094a0eaf03c2813d0184c0c664357235790cc40cc7033801a140904846c09cb08fb49f2212000ec884f406130158818cc86ae48bc8d5f89f083ddc09e84f2222cc93db0f7d078203ae01ea10f54856209ea813d0184c319a13ce0c3e0c6506ae4358219880ccc0661035001a4021a64a7e08e011e60c32443e0e308d7e0df10499148f08fb4613031990d5c8d5e46afa1988198e06650338034180d0a0d1602412140008d8119b0a3505aa454ba4ec40b882dee0a8891951a3f05aa42a4a175854bc4e00200c2bf80a888690427a030980ccc06b018cd05801f5f047e439721cc50d720d7e036701b580daa048c4226011b8092a8b4611f5047e435c235dd0d7206bc036701c541b4e08fa496b85a88264a265d0b922fba0892119211f49147222504014587023e908f88b4f4423823bd0af215260840084609930c6e4237023e90d9c8d9f435c81af00e5c0dee091e1112823f231b91aee91f8435e02cdc1b4e0e5f0889248e024641001086c4b8e0bc4458a19f60680219f05fc02810c778200210c808681036257e4b0e109c22fe0d9c8d9f4368a1ae40d780d7e038c81cb81c5c072d25950400447da19840ce01297081b129a22c505a94961825f9252a8605425f217040ba216c60a1031de1bf68dfe46ffa1ae40d780d7b038c81cb81c5c072c259505620f9106704339219880cca0cf7035104b0c4bf417e82d8c359893043c590bd04cb61afc0e3720e3040142d521298129c0f164260a16181b7c86e04370a1ae40d780d7b0397038b82224872c25ab066c466f219880ccc06b1068b8498028d41234246416a50cc286644667219880cca0ccf067b81aa01acc0d4704bf249800b6285c10c0d040043502351d0cc40ccf03360333808c28446081b06614332233390cc40665066781aa01acc0d470930113482d4a19b1252a866205f311658206a25f9106e11860b5486be496a235f80bcc0bc7071b8b7b8433840d8330a1988334c11f90d708d77435c81af00d9c0da70889223e9124c1232229813a624aa2d3e0d708d7748fc21ae40d78072a072f8495488941378137e1e620b54858602d422d3d24aa8bc702f30b7b82d4a2ef8933c333c1a8e16c6199e351e0b52863645eb02f5c30242978547416a5253412600547215190c0c85c0253709be0f0109bb0f5109be0f3b08a7081b0400454721519253e8a5e029e103f82e0017402d8c2978206c43bc21e60c0748f390a588b124a1494d416a5151c85464297029dc2d8c16a50bc005de0b63045209050bfa0f4b066c466fa1988199e06b106ab926582a685598200a16a9094c094e12ff126048d9068e8347219883384115423041a810d448d47433101994199e066c033903338852c2c9c93ac26f83ce419880cd81186092a844824d506bc1c6d0b3f169d0c6e435c235dd0d7206bc03990397c908416440b40056815ef0bff024aa11342b3417842d8c11542414498030341af072fc1cb864742c3c0b0c1dea0c6c8cba217706621add096e09ab0a76081b0659167f0dbe038f017a426141af06ff42cdc647431b90c6a86344326832bc647414e417f41193435421aa90cc406650348834b81a3e055c42a22295c2a64357c3194100508fc86b80369020b908901232164e0a4742870c8e830885b185938c8e834e2199434b4477430342e1d0d4886a543310331c0d6206a922fb06ce435c86ed820024750268c16a50c6c8bd605eb8c0684ab897e88b50b7b871b0b7b889b860684c3245a8179e2dee157c17d2089420ba0bca2dee169e859c09190636463321ab91abc8662066381ac40d6c064c18ef0650191d08fb4358a1ad10cc40ccf034503398903414242414472c633412090a12146a080090f3081b040042d4a1498149c0bfa022b0181520aa157209c4277e1aec35fe0d708d77435c81af00e2a0e5f20e511b218ef0636463ba18850d648cc70d5b0c6645c3a3579198e1a96199e355e22d6355e11f6919209050a8e489b060686638695831b217f02174910218ef06620d5105a942e10170018cc91550c0d06ba46bb06cc86bb882e8215099f86ab219981a2e146a09188a47488b06d28603245546334307c63bc18d90cc286644331019940d5c11c046b31185863ba30d832b416a50d5006ae060322e7c319416a50c6c91b1060322e7c0bf20632463ba1ab90cc41ac60c6c86a84355219880cca06b106af831dd186c18ca0c6c86614332219880cca06a8035703598180c863243290c77863ba333c35a4283809c2139218cc8b7f0b6306a843310680833281aa817f4461a0b5286364338219c919cc866203328333c0d5006ae035101ad08c0c2afc302c18c918cc8c3603240c778633216c516fe0c1e0603217f063bc307863bc1994351419880cca06a0035881aa886d416a90b9005ca0ca1097f426aa2638262c17888b34307c326412c0282c333c66fc16a9130c8bae12ff06651abf056222c506a00b63103c12ff04c509ad10940851842950cd88cdf43310333c0d4006b106ab90da82d8a19883504142863bc44c86afc18742d8c307c6334153455741dd9187c3bde2296357a0cc41aba0d5c86621a1d0cc71a6f05f60ca106bc06d3848c835e0d9f82d5217540ba832de18dc86d2436aa1ae41afc06f5038a81cc4148e85a845a7a164888f415190d5486651a3f05b145f30606833286aa8820048c823f231b91b4e0dee07170397c2224848c45a7a24dc0b3a0a47464f8c8e835e037b8523c291d143e323a196c291e196c323a08fc8c6e42ce824dc191c8a47439721ae437ac1af06f741af071741674647438b81cbe10060b5105aa471b0395c16f68c6742ea863582002103510ac1182080088fb443f8110045f41a890cca359a08fc8c6e436901b600e5c43660d721c56080287154829a1ae408700877218f0c8f191d05a9431b2198521d6428e0b5286364338242510cc40bd605eb901582d521710171e18d60a14267e20c006054860214500d648d674663819980d020cff20831060218d048c4647211d00a2012720800900511f7040044331044854f054c82fa060684c3900985070279c2744100108120ea6218d098709a306b9035c082e82d4a18d921808bd7085d2418863bc16a50c6c8c074302a2f58197631de0b52863645eb908482d4a18d9181c0ea703b801e580f8c07ee084a0428c214a866c466fa1988199e06a003588355c844c1001213041b20b5286364330a1991199c866203328333c0d500d6606a39089847da10d420f4107b090505a9431b219c10ce48ce6433101994199e06a8035101ad020c00c77465d841880c0a8bf60b6308fb47c30482847da3ffc0f80120a08fc849e049f848c822a04608222846185fd060583672367d0d7206bc0397038b8200c2d3e0b548bce02f20b7b8200241a4081a88a6043304608200223ed10fe0440117f08fb431b2120063bc32ec0be4181a197405fc0c0b0cc71a5f047c447d211d811be20ba17f404560603a2ae90d5086621a5d05aa438aa38b90d7206bc035c01c641b3e06e005bda23e90bc8103c09850435052f8a8e821a840d823a8235823cc261c4cfc1ae4369410351a8e8ccf199d040142d5225d8175c082e44230986849305a882f284c2835c81af00d700d9f0417211d823e4397c200c408608028d9f03700409911f4884612ff040146bb8367c105c847508f90d8f06d3838b808c888c7423f22d3d0b5089360493848c836721ae435c41aa0603c140413cc146a08fc8dbe4370a1ae41af606d203680123111ce11f2136c267a0a1405fc09a5100418dd1002081b0cbe065f8c8e8332219940ce4120a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17358 21453 == neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17358 21453 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 2 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b16 : f 16 = false) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 32, 44, 53, 65, 79, 85, 90, 113, 121, 169, 180, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b22 b26 b32 b39 b42 b45 b56 b60 b84 b90 b96 b103
