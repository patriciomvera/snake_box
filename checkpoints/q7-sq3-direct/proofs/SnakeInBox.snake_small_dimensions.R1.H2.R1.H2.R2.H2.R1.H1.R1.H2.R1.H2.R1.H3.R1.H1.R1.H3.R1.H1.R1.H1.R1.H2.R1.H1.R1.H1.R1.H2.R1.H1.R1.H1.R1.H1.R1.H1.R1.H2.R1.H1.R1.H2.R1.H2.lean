import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 1105927) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 92919001391241) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 99516339658901)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233367) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280490633)) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 1384489))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128105521160329) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130303739125901)))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 91882494582086001678942224)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))) (.fork (.fork (leaf 136616439954784637960077444) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630151012359) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 44535120453701)))))) (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785941) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426781003847) (leaf 65426780905495)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 122610110881943) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 123709622493337) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 64328745918563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303))) (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 141303419363561)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419363537) (leaf 132507057856721))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528306077785)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 122) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4227377) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4342087) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4440531))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4440565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263120072776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa674853a053b04479704cd1f444bd919807d2c8ffe299d214e814ec111e5c13347d112f6466027e8a2b1a97413f0d15ac4fc827e694c510a040538029c947d10b02532d2981cf5287ff94b980a18532103fc81c900eb2078607c703eb80fda4cca1dbd0ffe121494c719fa2515f0ee352e6039701cc00e6c0e6f073f01c309994397e1ffc0fff297314ba8a602072e039801cd81cde0e76039e21cf91cfc070c27c7948ad0b133f8298de058994410ffe297314ba8a5dc4f5267c7890cd48521e6367e8948ad1ff6072903af03c581f2e0fb707fb01606917d4b98a5d052ea2905d2e487ff93f8c3ad43ffca45c3c3a1ffe51460ff50fff291e331909fa2056e03fc81c900eb2078607c703e3c1f5c07ed03f701f890fd0d182442b02c1c0800d20d293a14ad5175e05fe0ebea2fec177e05fc0fcb8379d0dea9e6103520353c1abe06b106c701b300d780d96038302619a56e52a50909520d023e1ea2a951a40450e088e0f4352035580d6206b506b7836381af604c46953949fa94041001a41a1c680d8208dea906849894096129a292a08b54229e529a4e341d18820034834090888b70523045210b52d20d06c721b210d480d4f036881b541bce0df627e5a37ec09e004ba04b7827f916f69f61030c043045ff4121108b8754e0ab0520d0262a131112bc04ad0d9ea1a901abe06b136510fff29068351d0d4a8d4e435521a900d4c0d4f06ab036380df80df7038301bd8202210e50262a13110f7885a9690688b600974096f05bda2e38095c0bfe42fca3178148e6e72a41a22d508a788b6120220d8f436421a981a9e06b006bf01b500db85240428d0650408a2053c424731e7c46f5483409088a460d961b2987ff03ffc1ff6072903af03c581f2e0fb703f901fe13cc6d22b42c4d21087ff504787ff03c5d9fa21cc61ffc520d28fa214e414ec1011464b93f0d0e08870647fd81ca40ebc0f16078b83e5c1f6e07f2039f21a901a9e1e6346b783538a420907c28a0047187ff01dc5a30131be1ffe515e1f5f0ffe2900b4518093a049c121481cb80e6007360737d14387ff81fe40ff4072403ac81e181f1c0fae03f681cf19ea4926e449bd18287ff03ffca2f80fef03fc21fe40ff40724039281d640eb40786078703e381f1e0fae07d781fb40fdc073c5c1313d4924dccfc342b7145f8a304885628db147151a8e8d4e435521a901a9e0d5606af81ac41ade0d8e06db01af00dec0471424224394124c88aaa37e86b8435ca7ee00d4c0d4f369d047168dc140491b1c86a406bb06ad4242475f5356e1bd6a35a9d7d45fd817f01bce9f970352011c90d6271a28ed686a406a3837381bac0df6240d21ae10d7286ba43530353c0d5206ea06b301b24098a84c44e34146490ae085a94d9ea1720171e087e42460aeea40d21ae90d5206c90262a1311a024040042d4a2099367a8420025c02e3815fc9f613f2f0fff076f214180b0d332a1ffe0a0f0f794fcf27f194518a2bc515b4281029bc9f86cfc81214945b8a2720e5f51ca4c6f87ff13f441ff6072903af03c581e2e0f9703e603edc1fec515f03b8a1430a27a3cde9581286a1ffc07dc67e8873887ff1452c0e5c0730039881cd81cdc0e6f073b039dc1cf40e7b039f239f80e1851279fc10ffe27e883c5c0f980ff7a0f90ffe03ff33f4473fc1cf91cfc070c9fc1040047ff051bc7bd5414c9f408a760537d07c87ff01cb80e600731039b039b81cde0738073b039dc1cf40e7b039f239f81cfe070c064b890d00ae2510427d02299c223c84ec028283999a22c507d2831a10887c8e073945dd09cf5166e4ec608f8507d288621a907c8e510e0238afda435cc1088a2141ce61ade0ddf4cff0bba139ea9ba89286073442288470856b090cd0ad80739458381504a08c111e03993430108f8507d2875210884c288d474352035bc08e08449022881cd1140e060d05778767683fc100108e28d6f435c21ae50d749fb8035201a981a9e06a906a381b641bce07040358035f80df406dc0378837ec0d9210e50262b3f68a19405a56860a1228104c853c4322924282d4a156020f485940246814f10c880bfe45c705f082d24fdba83e9429c08e28d6f435c21ae50d749fb8035201a981a9e06a906a3835d81afe0de706fb01be80db806f106fd81b2421ca04c467ec84c5930a2351d0d4a8d4e435421aa90d4806a606a781aa41aac06b506b7836d80dda0ddf037e0375c1bee06bc038301ba40dec04704242215c021ca04556841014f18f9004940293016950c6a8c771ceb8bfea50f828d820a816965ed448ec0aad08be0e6b0ffe27e883fec0e52075e078b03e5c1f6e07f207f303fd80ae24fe96827a447913ae05052829941a1855041f2a0c0055810810121145f435da08e28d6f62a006b9a82ca1ae51a9e0d66037882d3d091821fe08e49173424481bc90d520d6710ff0ad61219a798d160f41161ffc4fc3456b090cd3cc68b0702a0941101e6e850505dd4fc9842b1408508f8503f63b60d478200320691ade86b9435d21a901a9e06a9036c835980db806f10364940c0a0541312080085a945d788aa50b8a09864413212e40970087e448b812300a7885a543228a4e8200216a59fee50100242235d90d480d6f06c7011c5a0248baf1154a17143608261a08009b0409890ffe048f08ba1175e2f6a468f21a410c9a0650068b01980210492b103daa87f10d7086b9435d21a981a9e06a90358035980d921d50098b0d4746a721a901a9e06b106b78377c0d78047142422249c124c087e523e05a587ff01dc59434850602c2813b665ec3ff81d7ccfd11cbd0e5f66382141809dc3e4599954c65091d0558087105a9424228818442005a545bdb35700baa2ffa13bc0ade9f87381c173c4fc387ff8b9e0392c1b440daa956a91d925121ffc0fff07fba3fbd15bc39ee0b528ffe07ff93e810b740b7605bb82f1818ce0634072701ca01d6e075d03c401f240fb20fdf07fba3fbd1cf68c97024e842290df886a406a393e8c1e6cc66003b8241f08294c6f80ee0ce811f8f0fff27c0229dc8bca4f8f03fd01d681e1c0f8f07d781fb80e78cf525da7a75f50930049a99550ffe024e8127090cc872e039801cd81cde0e76039f239f80e18073942c30141a639539009e844f5267a393d2d9e9e0c9727b593dd11df607c125590f27a7b813db90ea44f680e71074427b40731a55912a390e8d3da20f0a07d625590798a7ab216a59e888a7a038e81d400efc0f7f03ed01f780b6c05b803cab3d5c0b124a0408794a1682c4cdd2a7a8928818cc007959e894c689e95077463300ec782002104008224ab20e2b0ffe9e910fff07874df6878bcdea82d4a16f016f52ace9b7807809b870ffe07ff93cb114f4071d071f01d400ea4077e07bf81f040faa07d607d7a1f710fbc0fbe039c2325c9e5a88569a794e411dad040047ff03ffc9e0e8410021681c351c3c0e26071b01c781c8e0725472781ca90e5a38e5464b81ac51acc86b443520353c1aac0de70364037f821ca0601439033c290a04050c260a07109cddb3a0410ac1c421ffc4e5e273733a500e5c0e5e039801cc40e6c0e6e0737839d81cee0e7a039f239f81cfe070c039cb3a5c9d30cea4130a13b91175e05e00872a379d0deacaa103520353c1ade06bc02c4be7c9ceb13b4c38d40601430033b5d0d480d8e06ef8e6ed0dea8d4f03834e9986f381c1021c44aa19d3305a942da13aa50d480de706fb01c109d92123d2550cebd8200237ed1bfc8d4f06ab01ae40d9006b4026222099107e125208e305580300a180169aa13e75cdda17b42ac605f942c50363d0d908c87032201a981a9e05a6437701b70964e16620b528d8e037e01315171c18061a8e8d4e435521a901a9e0d5606ef81bf00e0c06f60872816249f3d3a0472fc14080a184c141cbf05a947ff139f516f4063206330395c0ec0076203c681f381f7607f403fe01ff99d0087e66740816247734231e691538341dcccd220fcd4b3c66de01f801c7e0eff03e103a980fca07d0075381f841f0c078018df1390476bc3ffc0ff207fa039201d640eb40786078703e381f1e0fae03f681fb80e78b1be27208ede87ff8404598620704438321a901a9e06b106a7139440eb40f0e1761073c87ff0325c1ff6072903af03af81e2c0f1707cb81f301f6e07f207f301cf9637c077142834cbd820023ff80b024dfa6703338d108240e27078ba3c780e628c979c0f0ffe271401ff80e540ebe03e601f701fcc073e58df01dc50b0d0926192e4e25458387d1a70a21208120c070d43968e3950d628d67435a21a900d520d5606f381c100de40dfe087293e79f23b381d0c640c6603b1138340b0a3b9a0a180856250c04ee820b4485f09094dbc9b850fff03fd01c940eb40f0e07c783ebc0fdc073c58df03b790b0c49ba1ffe4dce26fa931a090b61e669bd48c9726f6a38f80ea407c103eb1379c39c52ac80e6487159ba30ffe03ff01f7250f416a59ba28a7a038e81d400efc0f7f03ed01f781f7c05b602dc01e558cc00ed66502128591bbe86a406bb012114ebf356a9564079d26de4dc3820023ff81ffe0412071383c391e2e8f1e0398a325c9b781e0295641e5a1f0c07e1075381e00637c05851daf08e646233367111ec0a1e050f814440e98074e077d03df80f8a07cd26d5ac6f89b5485860ed14ab21e4d31be03b421418967e4d91428503d7d15de31f902270c88109ea8adf50818cefa6c821d441dfc07c003ea13649637c4b3f26c8a283c7b7d2ac83ca4bbba649c23999ae4840a04430221c08880445022303a180e9a0eae26b9ac6f80e808586028312cfc5ef4842226bd8796a649c14280e94a41859102345d14ae0c9e032e046aa55907458200216a59a6c849e0250812880e240744077d81e100f0a078903c702db80b720b07269d01dd18cc00ec7669e2108a6ac4156018ee17c2123c047c9575061a028282ee89aa00782456b8fe2891d89a669a7e103b46efa1bc50d480d4f038201be00bc40601430022fb80bf006354777a2f78139f34ee0dfc86a90379103b82c4cabc94200776a69ba143010ac79a29a443b1e9a52870e038d039189a54b1be26972283c38c4ddd09a561e90992724b799274ab20e294d21255901e681dce0f2f1330128810a0d305212f64d17474381df01e0e31be259f8bbb899268a0f0ef50b0726881341d1d3c07c609fd133903b4c2c580eb007f00f32ada4d0c34050202861302c3b742399188ccce742c6016381d5e0fde07f38c8ad637c0506259f83f3915ae2eee264a933c85fe4ccf14417017c5cf4c108a5cfcb1f45fe48a8f0563a1a191a1c864d064f033f81a3f31a699ba31be17774ce382834c61a66fa1408141e4c671d9f2ec01bb6cc93820022238111e075c266601d050a1808560829023791ade86ba435201aa41bce06c90872b9cd84638141a61fd332198dc3f1e1ffe4cc3265ea1d6998ea3a9e1ffc0fff0386a1c950e54cc670e410ffe07ff932dd1f5e87dc663907d187ff03ffc995c8f0e478ba1cc515bc049d2630878087ff932a198ea0fee975b04844d6e06f587ff9329184928c970fc50ffe093723e18993a073e424e8798e59e41f840e72849d0f3192cfc5ddc4c93450787b99cf72f1a8a984bb255bdc4c421b498bb000bd206004220a54c108520d474352a35390d54bc6a035201a981a9e0d5606db01be40db40dbf06fb81c180dec3bdf09758558c3ec2cca21ffc4c7207fb4bada633839ea5d6d19803995198121643ff81ffe0ff747f7b319c73dcbda8f3ac3ffe612c127415bd31860a3a4f7a1ffe0fee456f0e7a82d4231191ffc0fff261fa16c0178c0bc702f28393c0eb8078903e501f680fe00ff643fe03fb91cf489de064b931010b0c4b3f03f4a2b5c9886853602850283e5ca52d8d0d62b80b235946600f350ffe07ff9307914ec1011438221c190d480d4f035883538985a8faf464b87dc87ff03ffc0ffc8c970ff50fff26122325c0e4a075a078701cf15d8446600f330ffe039503af81e2e073e57614a1a87ff03ffc982807fe03ee03fdc0ff0873e650d213b659e530408cc0079c02c34bad8277018680b0c4bf265f0016a1188c8fff25f992eb50c040c060603818140e58076103c701fd41ff407f9473f32cfc1fae8ad725fa2211c5d9a8baf6449316c71670f9e975b0fff25f1a241c144c0a27071b83a781df607c107c7a3e581f3e0e6e5bfd21088950d2f841cfd2eb697be87de975b4bd565eb12ed0976c4bae17772422960e0b80b0df9072c975b040047ff92f01103e0410048301c950e50072d1c72adecd0d628d66435a210880d480d4f06ab0379c0d900dfe739b0fff25dc21d600f0a07ee43f881fd86d267996975c4bb543b0cbada5d9a1e3a5d6c16a5769eaec945e70c3e1bd9c18080a824b1117b512e844fbc15651c0c810316aec844d02c88fdf9b074e5016e9455962aca864c464fa19490c9a06500653033f81a6c0d3f03493091857792d041eee4b6a4358a1ac91ace86b4435201a980d520d5606a38379c0e0806b60379037f82a6010e51b7f0e8a40c0285e925bc12c445ed448ec969905a84623217940fd2cb5f056b815040abc855c4433816400b4c859d022a110382d42311996ae8bc702f281fa515ae054125af8157910ce11021a0e86844326832780c980cbe032e05595f0152d55496e11060a824b1117b5123b0969a84221c53a2b5c2ab4e7b896943819607f156543262327d0c9a065003dd234d81a7e0ad760ed4b3f5c069e6597770e5147308bb0a1ffc0ffb039481ca80ebc0ebe078b03c5c1f2e07cc07db81fc81fcc0ff6039f32879637c0771655f2160495812c9a091a14f20a0c0ffe057782c380fc8854125888bda8962684220a982e0246aec8d475b36016400d480fd646efb6ffa5700416a583434790d208692432681940194c0cb703300194862d015657bb305a847ff099f891d80484424292bbc95e20fd6456b92b0d3cea9cd602d50305c0c9c92ed4e7604f58193c069a0c2d0b37099b05a687ff016400918091602ca01234279284424843a18200c1a06b248a781a9085f81ed60b528ffe05d788aa54cfc48ec02df017140b884ac307eb22cdc266c05a642c804f250c1a07b54823a1a901a8e0d760368812115d848916024681ac954ace82a0b508ad70fcc855287ff0283c7bd50aa02a60105a099b31c682d4b2ac10b780b7a06070303c7f7639fe0f3ac66024fc492c87ff018689518072e039801cc40e6c0e6f039c039e80e7c8e7e038612a393ae68ddf4378a1bc90d480d4f03548351c1bce06c8037f043940c02b9bb4211098501cbe8739428301619b8ec1cc98cc1286e0b3a0b4e46efa1bc10de286f2435201a981a9e06a906a381b540dc206e406eb01c100d6006cd036401be01ace06fe25249294494be88c7250d319800a0c0774038a01e700f340745079303b9c0f283fbd079721e590b0c37b342110559564ba8ba2080085a947ff1294909440947078ba2db80b7205e203002180587189ede27752882080085a9453f815000f2ac660076b2117057dc10010b52ca182520a29fc0a800afb423087b88200216a51ffc055805578bb09093c04a10251025180e240e86077d03bf80f080789078ba1e381d8eae7544c321418175e042203c0216187012366c03c129edd0ad48bee02fd43eda496076482ac122487ff03cdd943449b992590ffe23300f37842b04c508b642d3d169c859d0242235d91af686a406ab037bc0df80702070784f9d0bc4bc8603dc3114d18ed0f5e08f807d14282927f117740b071b210f0143d0c2d3d091815e943523c0e82d4a3ff8937286060607018c818cc072d03b1016d416de0c5f03ff239fd192e058924e632795277441fa27740b4e5d031273920f88d4746a721a901a9e0d5f0358836d81bde06fc038101af00c42048442f10f12d0928060161fb053c882d04cbc8b641560938013ba2229a2d3d0d48059846a381bb920f806a60359044189dd02d3d091849ba0a15b1ccc83e414203df410011ffc4968440f810b408620432043301208120c070d470f038981c6c071e07238393c0e54872c047d8e395192e3eb14358a1ac91acc8d67435a22ebc0d4806a606a781aa41aac06d103720379c0e0806b6036681b500ddc06b906dd01bc81bfc07204282816240ab00b4f5b7f0166192f285410583923b018ee0c7a0211013680aa8a6d442a2c8ea82d4a15600b308c77063d031d8550c0b7b42e2925b90a101c660a7884724238a115509f489fa09e30ffe24b0a4045192e0ebe039f2984c8b8c3ff892b8495943e62998073741d601cee93ba3ccb0ffe249b01cb80e6007360737839d81cf4073e473f01c3090c8bf6445d782c1c927285052476124f00e748ad71672a69986b7a1ae50d480d4f06bb01c100de2f04e207686f25108b5cc8733213a00a0aa1021ffc05892499252c875f50aa020f8492d091ca14209ddc5150a2d43ff80ab00ec603b8a1db80ed20ed6077301da80ee4076803a003b7c0eda071003a08397d1c3e0c97243222b787ec88baf2464a108891d20b0720978141491248aef246822c380a8248ec02ab2155115ae054503b622cdc685035cc02d33219c6b488590076721a9027928519035a8369c0dda0def0767a18200b308a0e0453831dc09f8aa8604af85e282d431cb062342cdc2b441414160e05a96449221bc088086b1435921ad10d4806a606ab0379c0e0806cd06ff063ac17fe8b8705ef02ded0c6a85d1218aa291c767c16a1188cc57c03b62150415ae472c0aad48bb0282922f5160e48924437811090d628d67435201aa40de4f03a160e267e25dd0581133f1227d0a040a66244924bb910de486a422121a900d648d67435a2379c0e080e16035301aa41aac4877036681bc81bfc05a64c75816502a3018d625dc85052449221bc088486b150f201a900da20de7038202c3890ef2246780a1d960b52886f051b811090d648d67435a21a980d520d56036681b501bfe0dba0379037f831d6053c42d33219c17fe8594048b03b39170e1d790c6b0b4702d4a16700c6abbec428e021bc17bc4304022122ded0d689326550d06b10221221bddf642bbd1d441270093a397e1dae873947ff0798c90bc1f9228b22d3e192e126f03f314b287ff03ffc1fdc07f843fc81fe80e48072503ac81d680f0c0f8e07c783eb81f5e07ed03f701cf11dbc89372418214e42022870443832383d0d480d4f06ab01ac41ade0d4e06bd841f03d4207e843f122ee890668ad78f9304724238a71a0993c3ffc8ea68ad602b701f890fd0c7bb05dd03ffc8f9214ff23eda14c8901048190242235d90d7886a406a7835bc1a9c137308e3480c022e011c51ade86b8435ca1a900d4c0d4f038201ac01acc1eb90c6b48094352035fcd5cc35bcd5c4108820f886a546a721a981a9e06c0035e01c180908891e028286ae40b508c4647ff818d50c6c051c051b01e914e7a8f674b7eaedad4d028669433522f58742c064d064f011706458062e433a834781a8c0678024aa17c80a400b6742cc86a9432043ffc8fae907c63e107bca3e7814f18fa486a406b79aad87ff835d83aa812121b6c86dc43520353c1aec06b9350305058f350d4746a721a901a9e0db6035e1a4e86a3a35390d480d4f06db01af0658c14f208f8050523ce2108820f8843e06a3a35390d480d4f06b781af81b4e0db6038311ea417740b0735fd0a16028d011440a78848e45dd03ffc8e62047043de2291c13f414000c6b479845dd11d7835f71cc617740fff0a7f83ffc8eda9d27428d011441ade86b8435ca6ad00d4806a606a781b280da20dce06eb037780e080d87036a01be80e120d66036e014f12474476f02b801504393a07a4608f02c1c4d3285524976a1514184c2bea8ed29c9d73df475f8df706a40358835bce89d1d500c6a852505238132009e23ffc04fb213e50c2212c235f6864c464fa19490c9a06500653034d81a7e06920583bb6d8308456c9da7a2ebc0a0a4746421111d1d8e963afd8ddd0fff02c081f8978506bee740c50961ffe07e247ff91be80fd08ad7239891cc98ddc8a160228814688e6a47374352466286b791bd0e93c21bc35d495ea1a8f3a068e4105a84623216047f142699467f21a050c9a0651068f01a780d38322c1412a30f925060c173f4705580a12a41f108500d474352a35390d5086aa435201a981a9e06a906ab0357c0d620d6f037681bf00e100dbf06eb81af00e0c06e9037b04bac0908845c02382f12d8df68452028c82cb80ae042d615fd0b0735ed13e5237aa43390a1c39f220930b078ddb0470483e222f80d50aa7b4354c56b87ffbafe8d7f228588d088b0f02a091acd0a32053c636691b790d6286a406a3835d820f84ff28db686a406a393b482ac01bb40df80708059711a28247e84844214016840a4c16fe126b04e7c31ac156008a21900043791b000882907c46a3a1a900d7c06cc037681bf235bc15600d6486b44353035581afc06cd0377037f8091c98eb02cb231dc5ffc3ffc0f48c11e02aa21ef10a8a08be234511a8d0d480d47083e0110527f88d66422890c386af81ac41bde070813dba15600a341170429e241f1148e06a546a721a981a9e06e506e301c18155e06354a5a816a5455c05e242e8056986bb21af10d480d4f035883538c9643ffc8cc486a406af81ac41ade06ed037e01c208cec07bc445f011c108a29ede0ab00519029e3199008e0847142288114820f884280597035392dfc139f06a781af00e0c458709090fff045f07bc86a3841f091cc16a51ffc0fff0463814108bc48496053b814d014dc053a22f2917f01fdc0fef03fc21fe40ff4072403ac81d680f0c0f0e07c703e3c1f5c0faf03f681fb80e788498024d012111aec8d77435e235e91af686a403530353c0d520d56036601bf00d8a0d9f036b0385c0dea0d970707917f4769e8baf03f12213c0b0c3fd00d7f21fa18c38c61e031aa2f7871002ffe17dc05a02a3105a847ff8263c0f48c52502740a8d8823c0f575374899f111ae87bc5319820b808021746422b0d6a90cd28cd742a1019340ca20d1e034e0a14916ce8c2602e5025e9cf8c3ffe2b843ff8093a072e039801cc40e6c0e6e073781ce01cec0e77073d039ec0e7c8e7e073f81c308bd0a43362b687399fb222ebc8b901ce61ffe070d424e8725820023ff81ffe45c7420801044085a04820483038781c4c0e36038f0391c0e4a8e4f039401ca90e58072d173c0e070192e3f6445d781c81109f159611cc8ffe07ff915e5101e04080204810b808600479023d01c310e1c0712038d01c741c8c07244393039380e528e56072b8101013bc0c97056f0fc65175e45a844278e3fa2c3216048b483ede1c7f04c92097816a11ffc0aef071fa15048afc85a847ff01584166e34281ac28cfd86b980e2f42d3216402792860a060b82d9d2c20866a464f01a101a5c05ec157f05260c6b0e3f42c30fb79099205a847ff015048af80721456bbef2859b8d0a06b982d3a1ffe456407f701fe40eb2078607c703eb80fdb15aa0adc07e243f42213dfe84165463dc3698278c3ffc8ace884f0fc50fff22a787e282c33f87a2aca2c581d5c0f0703e281f500fe007f522ad2213c3f0d153c3f0d14f514f4075003bf03dfc0faa07da03ef115040fa28bba02c290d3c7cda3e661efea1004089a0a871b65011b1196e864d227a3574842787d183520353c0de2f03a1ffc4516450f02898144e074d03be03bec0f8007c603e503e580f988f9e07cf839b970440c97056f114850b023c2902c4114907c3417e02724dfe91774434f8a2f451f44278f8689cb83e198a348f6e4284a69882c310d3c6ff4a7c30f61040042d4a3ff886ca849e025081288128c0947074301d101df40efe03c201e240f140f1743c703c78103c0b6e02dc81cc5703e0c97056f0ede089e6858121b301e010a82449d05dd433782c8b677a20b9118088c6077642741127089a444e643520f03989c286f25108a35286ef81bf0169e8bff463ba65c86cf0f0390de086f2435301aa40da806fe030022ffd175e05e9130b0a8d886330f8e0ab0449a42f487a904c2c05f0462f031dc169e8ddf437821bc90d4806a60354835b81b3c0dce06eb037d80e0006b0035b035f80da80d6702b809edd08f843b644db817e5166e44a203bca11500a2a044e02528123910ce1580466fa19c50c9a0650033a819e4aa5c13e9141c0a170463018642bf42b5e17ec1be588bc1bea8916447f4299112450d480ddf05a7a123418f5114e1b3c0df60382018d50a3a27c023c5059c05f782fb8169c8ddf437921a900d5206d506fb01bf827450efa88f20635438221a900d5c0857208f446a435201ad41b4e0ddf037e02d3d0c028594063b02ebc114e09f703bca1139ec0cf0390de286f246a781aa41abc0d6771d9443a62201116c26c41b310d9a86a4035301bc1e07414d80a64051c051b9114d0d4807042227863582ac01bb41bbe0598169f059c05f701904169ca5f9437921a900d520dbe06e7037580dfc05700300a471457d510ac884486a4036a81c108718f4fa885a055805ffa37e90dfc86a6035481b340ddc06f2026c2fff048ec2d3e17bc4426451b8ee650de486a906b3c3f6a21121a900e08441e0c6b06cc06ef826bd10deee660b380b4e46efa1bc10d4806a60366c3fb9e432377d0de086f246f321a900d4c06a906ab036780daa0df6038201b340da806fa03848359c0dfc0dbb21d9a2ebc87d6c3f505ffa2f780c6ac3f604d7a21bc35b61ad2430c0ef684d7044082fd013610a6c0532028e018d50c8204fe1ded04d8428e063583bb213a087aa0bff51a9017a44c2c43de0777a4e54138c8779453304fa91c1898c462d00ef65f2201de5141c13ea185c05090c4305fa21db226dc4706263118b410ef917dc27c0431aa2c9c0a3a0c7b430801de52dfa8669466b219340ca0069e033e0c8b2193c17e53ec2063e032203bd909fc8a0e0aa187798777a3bd90a44138a0c02860042f490e3987300eef45f7818d50c78063a05ef01dd909d0439a03bca1454094a13955c75a34790d20864d03280337c0cdc4e2e09f48a6609c5055804db8273c87181ea4130b017c10eec8c5e1f3c437c9f3690e1517bc06354322019046c848ef64230850182ac07a904c2c05f043bb2317809d0437844db8f9100bf287795cf527c08777a3bd90a44053c450701de5869e84a51c75a17641a3c8d1f59b981934193c06690667825b825f42c19f33410011ffc433644430223808900e8703a701d441d5e075c03ae83af90ec20762072f2325c15bc09de1fb222ebc76f10d0e7cda3d90212f8235d6182c25d4326810680cd2097f44bf2297e124416147ecc3e6d219f1092874b413c87bfa840102268f72008d8c23312fd38196c4b0ffe218881cb80e6007360737839d81cf40e7b039f239f81cfe0c971dbc0f832192c31190a2b0c5e0e72bfd002c310c4d09cc09d602760399d1ccca383133e21005c1bc8e0c4c62f80a7c8897830a630704070b1cbe921981619ffdc3ff885f29e635214890cd15bc084f07fd81d781e2c0f9707db83fd9fe8416a5170e05c51157226d90e1486a90d9d05847ac106a6036881b50ebbc3ff885b28a760808a325c0e088e0f47fd81ff80ebc0f1607cb83edc0fe40ff60352035580d620d7b07ff01f91109e0bba02c30e0e87cda363c03d3213a04dd43dfd42a0a35da11403bfc0b0b0b3e0b5285d105bda8ab8170e063543208bffa15f23a980f8407e003e80c7110c988c9f4329219340ca00ca6069b034fc0d240fc603f2bb6d87ff10a45175e42b044eb827780f4c8ffb03af03e5c1f6e07f207fb0ed59c75c3ff8852a3224215303e5c1f6e07f207fb42a186a3afea46a750a590f9c0fbb03fa01ff071d6be6d068f21a410d24864d032803298196e066003293dd987e3bf6487ff03adc0ebc87607ec9424944ef03a980fa007e5212801f080fc00fc603f303f1c7942c263612eaf6f084be07b143dca283884f842600f5305a94291025dc84ce86a40365036781bce07040272a13890ba00bef02fd0263d16f68635428c817104c78be4663fb0db6029e214640a34e89e080088265cff101c9314aa4482260f640236410310c9c8652464f03298199e069202d424bb5848685ce04b72273da57c10040fc007c207e30f6f07bfabd9061870ffe0fc93d901860a11b10c9a09e6251105a84206219310c9cb74a0976ad7b10c9a0c9e02d5019a41a6c069a030b225f90b824f5a0b508cb7432f298a40c9a0ca6066701a780d3a096e42e7282587ff0213c842284e604eb813a813bc0ffb03af03c581f2e0fb703f903fd80f4c87ad42c302ee84c52238313188dfc92a6499f20b508ffe20e6a205c127c093f025001d081dee0f06078781e201e2c878c03c68101816be3f6445d7825f90cd28cd74336219340ca20ca6032c032f819cc0cfa069781a780cba069c03410c5a00b0c08e647ff011b150dac142131581e0511ee887b03bd21214112c07785412ae639219a90c7028c82838184c063605f3107400a788db6435201c101c2c8dea147c052202700eee82d42fe89833e8a7b029f03a7c1efc0fa703ec01f641f740fbb0403820380b580b5e1fa2a2ebc0b0c0554467f233fd0d0286824326832780ca20ca6065f033380d3c0665032e81a700cd8316802362e62d0992322c061f3068012fc84c044e7896e84f304ac82d423119831e860206030301c0c0a06290315031581d7e0ffa1fb222ebc0b0c412f716705a846233055d178c0bc702f28315c0c580eb603fe016b47ec88baf0577904bc0b0c417160b789e7d2aea37d443f4ae6650cba8b371a140194467ec0cd70ba307aca0b409e7d19fc86814326819440c980cbe032ec160a0af9059515aef432152e8cfb464f01938197e31687bb30cb7432ea19340ca2064c067d01a0435ac71b611ccc12e44438111011de0478075b81d80100c04051fb222ebc82788582046b232dd0cbc864d065301a780d3b050615aea206218e37ee591601520739230fa0b5085861994a23590ac20cb7432f2dfb90c9a0ca6067d01a780d3aa09e0b10feb6177408e646233005511ec0510028901f2408e80476031401618818ac0d72075a2a1a08ec13a13d7d03e50c9a064c065f033381a3c410111ad21a050d0486510653019740d38066c10f89041808d8841502602ddcd14be06150c3d0530052f0187912fe861512dd05480822212a46e8e3773466ba19440d39036e196e0669067f034d80aa8c0ef02602105459d0857911ad0a5e052f8235d0af2187a0818864c464fa19490c9a06500653032dc19fc0d36033001a480a82055442a404111182e061d461f215e5b42c10040a8205a8492d24a0424f60cfe4340a19340ca2065d08a2a14c014bc0c3e44bfa13010b82f6b21ffe404742c40150480d840ac456b8b1f440b2840c522f833f90d0286824547819340ca20ca60860033980d1c065d03361021c166d007a1f0e8b37203db02090c9a0ce6068781a6415be408703d4217e0474605a642c8102697b5884b58115408c02aa233fd0d048c9e0653019941a2e066c120c0facd12fe897e460ba08091baa1528182e13bd030b061d84e78470812ce0554420c89ba8334833f81a6c368b42aa21834106ef7ce0b50840c4326219390c9a0c9e0334833f81a6c4065467d81551089c0a9745cf3df382008113480a20f87459b901950c9b01760b508cfe16742d8390aa885cd068fa8dd854bc19681a1e0adf2024219714c520c9e03d42345c0bf00ae751d1befe856b8b1f440b28cfe4340a19340ca2065a032e8116846b410011ffe3f6707c3a2b5c58fa2059520a8917c19fc86814341219340ca20ca603430343c0d1c0d1e032e819b015be0b3610f881ea1803c840105430bebd80408ddf43520351c1afe08265b212167408c00524092b0b4f42c823a4820622a3c436405a84d6722b39096a0b9616f2097f8473231197ffc8b1702c6016381fbe07f4023a823b80c4a0c4f1fb221618683284c9200083f3970760aef80010ad748210fce459bb4449ff8a1605fc3c28dce35c23990b50bfbc5c53a1004150c0ad711dda155932acd98a080085a95fdf210047f983fd342ce82d391bbe86f0437921a900d4c06a906a3837381bac0de7038201c241ace0826423001105107c0aff457da30380ae0bf997ec93f671fe721fb115ae05867ac105861b1d3872884521bf10dfc8dfe435201aa41aac0d76037901ad0169e8b4e4220212309c2c2bbdfd942cf9abccfebdc53c11f00b3a0b4e46efa1a901bac057e498a22499240c16187f5e38196e410ad71afd1add9fb2243391bce86f543520353c1bbe06bc038302d3954fc4e161ffc0ffb03af03e5c1f6e07f207fb03fdc7f12fdf6080085a9423e0167408c030845240a20f80a641adb0e6ca18d50ba20b2611570b7b856b995682c082ee870123f7545430e5006c7435851abb2dcfd0b22064d6cef058605dd0fdd908020ffe1fb38d8e87eb4e0240818864c464fa19340ca00cb703300c5a011ae846c5ce60d8e9b904353c0de2e0fa166ed5e60cd2b1697bc105a85fa28fc65127c093f0388838981d0e0730424e83bfd0a0a3f5542c081619fa44fd2524e20ec644278ee3c0f028ad705dd025f90cd88ca6034128af9fa3852c87634213c7e0ae63a0b508a7b029f029f80e38071e074f83df81f4e0e6f424e81f410a0a0bba1f9a0fc690b0cfcc60b023f3102c4876a84732231c109e3b8f02aa21f4919fc8cff4340a2b5c0c9a0c9e0328832f80d0c0684032e8c5a05182046c447ba1218121e157629641daa11ccbeda4407810b4085c0430023c811e80e18870e039303958093a0e3f5f81814147e08858605dd0fb797908f2ba2964387e0b0205051f6e8387d109efbf60b20169a0b508ffe05dd0fb79099232181d1c8fb880e428ad702a08155919fc8cff4340a1934193c0651034f01a101a5c069c19160157925060c3e45bf85ec9a26a1bf10d48363b71d138380e2d3c8c038b213a1dfcc16a1188cbeb146030301c0c0806050314818a818ac072c075f81d841cfc849d03f2afb050b02322402828fb100b121dca118e084f02c438b39f592231c0a08084f02c30c890771e38b35e3203f5d169e8ad702c8090540a822b9a29641dca7c38072e072f01cd81cec0e7a0386814147cf40e665d1c8f1a879083ea1424c824d82424fa450b02073942a08fa59118e084f1f4a8d1ac733cb8196c7505891cbf38ce1e7f0db382458e29e27dc0b4f5f440397d7c8a073944278e67915aef582118e3e47039ca100168d624341f3e2f9f5122c0470420e882693058484933f045cc2424132409d0f98262d0846804670233c197cbbdd03268e3ac0cd204c042532a6098b4219810ca00c9f03480c71071d6f6f27aacb1c443292dd29194c069271d73e4f424e01264126c0e5f4242235d90d788d7b43520353c1aac06fc037a8383c24c23b220e733e4b1f2381ce568d6f8aa7c8e07395c6d24240d7dc2c1c39cc16752434161839cc12940a2a3e361c758130176d68669466b228fc0c9a0650034f019f0645814c61a3c86904326819400cd20cdf067b834fc097c899e591601370298c1ce5511ea70f424c824d809088d76435e235ed0d480d4f06ab01bf00deae81e0800849d1ea98f4f1110c088e022401d381d5e075c1eaaa141076f03da9074b2f80171d68d1e434821a490c9a06500653032dc0cc0065218b401615eecc16147b783dd71ef00f7bd0c9a0cb7069b0235d7be6841a02062db29b3ccdf5d12fe8c17052f8c3e8326032f81a3c069e19160f7650cb8865e464f032980cca069d1412a30f9182eddca0cd28cd74326819440c980cbe032e811b1112eee4208023dc81ee8a335d0ca2065d548904c044bf2297c548885a8432f232986e8e869d2cf304a40253010541d1e846c428c898a41d2e874945070148842dc13e60b508530052f0c5a173808cbe4330219340ca00669069b01a400980897f430f2170536fc16a10c980d1e545d3d7c02270161471e4320e04ef8f64008d88a5718b42e70113ce8cbe4330219890c18094f032681940194c066403348b3a10d2006a06ee505a84623232dd0cbc864d0653034780d3c069d1916067f4504a8c3e43172309c87d45bf5094a05150334a59c03354239971d68d1e434821a450d24864d032801944194c0cb706778198019dc065218b40277c7ac2bd620236230dc09ec84f544a7814587334103208cced6e089cef760a823d5942ed017706d9c9afa4547b6ca8cab088a14d1a155a7354f1260e82a7c6296538e54358a359d0d68b945190c01a900d520d56071721c100de40dfe0274018050c00bd3e43902f4fc0b121c420a08ec8a169e9074169d3d3342c08f4dd0a08058679433d354a5907408a5901415e97cf4ac7a580505133001da01dbe076d78bf26600e8108e642d42231c0a083ca144278ee3c7a2c8887022203ad80ea888d6456b832dd0cba864d0328834780d0236ce329f05a846232f3d9178e05e5062b818b00fd28ad705dd015040aac8cfe467fa1a050c9a0c9e032881930197c0684032e8ee410b24157219fc86814326819440c980cbe032e8c5a1cd942399188cbc9d447b011d008ec0626031403e1d15ae3ca242648c86078d43c8405dd0905432ac2699467f233fd0d0286824326832780ca20ca6032c033380d0c0d0f068f034bc195e0d2e032e819b043e23cc2056f81504799485901e5685a687ff02b9d15cc844d060b821b846ea05ec21f105460200216a11ffc05411e57a16400b4c85990413220b80818887a022682b3908d88be7452f017304bfcf2b022042d390b3aee4a080085a847ff0219c21f0882642f6220b80b5405c06ee739901e7d07c2075301f801f8cf17e11cc8c465e2fa2c5c0b18058e023a823b80c4a0c4f1e4481db52964858103f022ee87914b9ee5e35107c9e028f4784638f1fd0b0c1f82169c859d778f0ddf437921a900d5206fe74e30ffe1e342132473dc842203f02ee3c1f9c8ad712082db390bb80d1e4326832b81a0e069602f601571157c8a8610dd0d475c3e3bf287a3a13a00fc08bba531306f2435481bf80c02bbd60c013c08437e21bf91bfc86a40354835581a8e0d76038201bc80d683c1e44638f13120a4bc13421101605dc7cf121e074156008f8622271d6e6da0b023c3242110f0fd6c78bba302ce89219148c1ee611ccbb5a5dd189cf56d9c848443482c7e1090a06500330023dd115cbfca73dc04004413220b87858884f5fe507a242740f07d6388864c464fa19490c9a06500653034d81a7e069276db36ca76af1052483e03b5d781ebc1342c08f05908f8e3a26c78076542743be285a7a2d39167c059e20733c0c05a721675c1f4160477d8b63c423e3bf48300a18014cc0f01209d0a10277c23be7423e0efa477ee39ee03b2a13a077f4858177d5133677f10bba511f274a73873bd342c083b5d177425f84bff0d4e43552353c1aac0706037b3a2983b2a13a077c43b5e69aab44d747f0ed75dc901d9509d00b0705dd28409dbda1089def411f1d13c1615ddb434790d20864d0328032dc0cc0316808d30ddf5de221a91d38c15600b3a0b4e46efa1bc10de486a4035301aa474e206b006b3988885a7adbf9164e6aba1bbe86f04378a1a900d4c0d4f06f3837d80e0806fa07030558c4c2c1f61187f3b8a5dd18ee3c11ccbb92139eadb391a3c86904349219340ca00ca6065b819800ca43b8d047ba54c9834c24787074b6ce468fae6a863f08c9e065b01169105ce7fa0ab00b4f45a7231dc0b309057435206ed990c0e8e5b1e499584734e5147308e672090a26621dbe1aaa9dac81e8964303a391d38a2f780d4806ed06ef8d8f108f8055802b881660f7ac20b82064e7b871723b6c58e221931193e8652432681940194c0d36069f81a480b0a38eb4fb1058576b908e64252814542dfa93954334a19a94706263103268327811ee866d0338010d8d83cea75dad4cdcdcdec1e8909d03b561c75b8ba83482c7e10ca0066004732e3607334db2a1ffc0fff07f703fbc0ff087f9039201c940eb2075a03c303e381f5c07ed039e2ec7d0a700937024c012681dbc848446bb21af11af6ba3903520353c1aac07a446c701bf01a9c06f50707814180c02860049308558c1eae89ce1d9001e650fc48bba02c33a088a9839bb87ff8e9a9090a3b165d8c8141876f43ffc637c05050f330fff1d6603b79637c07995d778e7b80fc48fff1c5c8ebed35f6864c464fa19490c9a06500653034d81a7e06921b670ebf075fa15251ecf0a16247305814fb13af5428d028582472858105dd26d487ff83d9d75e0858105dd152585dd1af687ff810880850107c4b7f0351d1a9c86a843f121a901a9e06a90358836181b4e06f9037e01c181b4c06015d14817a40f48a6161c60813a008808867048b8122474140f674ac0255f97184337e1ffe08c71d37849b9754e079942c30eac52a608d4746a721aa9730806a406a7835580fd086fc038301bd815ae3a2917e2ae02566d82f6a5d54336987ff8e7b80f48b8b917f92e02566d82f6a592d2295cae1c25ec754439ee1c5c81619d4ec161874ec851a1d4e0e9c817749cf6080085a942ac0e514750486fc46fd21a900d4c06e103720379c0e08070905578e7f9107c044042b4a123017dc05f5031aa2ded0bda0c1f18f70fff0300ad13469aa86a406c30369c0df226161d3ba28383de4e30531043ffc1ece9af44b4e36ce990c363b86f381c11d14c108824dc8fff04278e9803ccc3ffc749c079958df03b790a0c126e42c30e979084407bc450791889d2c8e7b87172303f441720518a982351d1a9c86aa43520353c1aac06fc038301bd87452e89e1ffe097b1d0ca20b8744c84220214014141dbc87e25d208121115dee8fa1aecba3903523a2787ff8247874743a300fd105a170f30d76435e235ed0d480d4f06ab01bf00dea0e0f7453058611ddadb391a3eb1f8464f032d822d41805737818020ab0a9d61ffe39e8448f0e2e40fd0ba1c47ff81f8915ae058673ff0fff076f2e8190d741001741c1f190c01069e469fa19340ca00669064f81a406d9c87c608009f190300ae815028c27dd73e013f2109ea3a61c1e498614cc97be1ffe05581d0003b7973fa41f2118ee7fa177488a22b0810021a8e8d4e435521a901a9e0d5606af81ac40e0c06f61cde18889238907c85070500850704f1930b39ed990c044186c381b50718213f2114c27de731e18020ab0048446bb21af11af686a406a7835581abe06b1037e01bd41c1e04424300a1801737810e63ec215fa0e048e064703a1a901a9e06a906f3837ec0d9239bb0c03046402328225d8e9416a1188c8d1e034f02d9d0c1218ba169e8b4e463bb1fa82980c5a1476c30fa08981032259016a60b5284c44262aaa04171c2dee6e94128f18b40e6c011aeb75b43d90cb7432f21934194c069e034e9289868f21a410d24b1f8432681940194c0458065b819800ca4375b081907395a35b8a79cb40e5f5cc4422b847bce65d68323cbe0b508c465c5ba3018180e06050314b8b3963b8f2689b706fc877fa3b9d58ee1dd60f2887d0563b87a082002209908828b3770f30d4746a721aa90d480d4f06ab01bf18d3422181d0e074e03a883abc0eb80761047d03a3d72c6074642740e3607174b8eb43482c7e16d948650045701980827cd135727c06fe435481bc9b7fc8e4c72c0b93e6dff36ff42ac0164072b6b8e3721b05581c7021bf11bf486a403530379c0dbc06ee06f70166118ee0c760753a15100a820aef1a82a172512bc37c511830e968358a1ad10d480d5606ff34d59c670bda9bbb415606430344d437e237e91bf686fe435201a981a9e06a906a3835d80d9406e103720379c0e0806cd036a01bb81abc06f21c7282abc71feaec2474381d38080088860447011201d5e0761047d0e43d0a6c36fe02ac0166117bc0b371a82a8cf4095c04c809b1390d1c7bb909859302c380c6a859e169d055802cc2e35c17bc1400074b211380c1a320e1c7938f69c7d818d517dc059e0ad5040042ca0e3a1081ce3b2166e8cf6099004d842520277c27b433bd0cf0864d064f032f80cb8c7fa10ae11060b5085d905db8b67824224149167c940e080084310881070443520357cc444156069aa86014352031dc0dda16620e72b8c350810a2f643705580299031e84a548598435201bb969aa86a61bf50d1e434821a49717e864d032803298125e0cb7033001949bcdcc891b67449a9b67416a5171c12c211cc869058fc21940115e49a2546ca95620a4387b088338a743d2a1e6909d0a8466f66b0be030ea34d90d3a864d065301978715007b645070f7b985db0c182ac0e0e870e4073a457782cdc70763793453308e500e64b46a5c44a1bf10dfc86a40354835d80dc206e40382038580de4048445578a9f971108bee032322bdc567cd7b5a26c1bf10dfc86a4035481c100de4063542ca05a69543017e016f684c826e506a40df906b1435234d58200220f84a06a4d6128501a900df849860ab00aef1c2ca162062b6280c079729cf56c88364205a722d3d707c859c0352041e90d6206ed037e0353c0dea10ce0300a2f786c7616626da4b84b02a08e0646d9436251abb23cb90b22050a1b3ba1ec90c9a044e6c1d0b371c23016990b2005416b390ddf437921a900d520de7038201bf86b2e49861aec0704153f048482c4280c848f011f13e2413a1447c3ff809cc111e5c1681cf913ae04ea02a081e99704e1eb613bc09d60276039991cce8541153035aa87ff03ffc0ff089de0e790ffe03e62277873743ff81e2e89de0e630ffe0386a2778395423990a8235a942c9016446a7c8c171b45a1934197c069e1b2488f786efa4cd90d480d472a6105a85beea1528106c31f805b3a15086fee8cb7432f21934194c069e034e8c8b105cc3ff81d3c37b30f9908d758b4232f90c9a0c176d1708e658b4042096f6a11b2196e865d432f219340ca20ca6068f01a780d02069d191601551187c861e42a1019980cd8ddca52c437d858b4232f90c9aa54e2a64df3a0cd223974274097f841b020dc11ae8a5e18b424c4c4bfc239908d888d7441b015040aa88cfe4326832f9bdb423995ed48d1e434821a490c9a06500653032dc0cc0065218b4011b155109532047ba1218121cc86a0b508c465bc9a3018180e062a02d70c2f86f528baf63e3061d469b21a710d3a864d0328832980c980cbe067d01a040cbc08d75bccadd6c228a10326f282ecd420622b5c150cd7ee106c9e7e6e3a8a26028a038dc0f8c047e047f839b927fc8db646dba36e90d4806a603548351c1aec0de7036681bf86eea0f2745dd0dddd26e43505132fad7e9b364b1d879fcddbdbb6454c09504bb01bb6c87c5ba0416a1188cb5db16cf054902a09143977731ac82d42dd2808188a8608a1a15206eb4864d065f034780d3c0b6759160dd6d0cbc8ca6034eb74b933208e68473216a1196e0d361331098ac11ee8660433121940194c0690035002d9d64581e66219b064c52ac28fd092c432dd0cbaa629032681944199c0cd704b7097e82d4232dc0cd20cfe069b015516e4c21f11b98232fd0cc48c9e0653033ec0d40a09e0b50b16802362105412fc8b9e054ba25b90cfc8ca60cd105a8432724bb5193c05cd067d8a9782062d8150a84d7b208008aef1b69210c40e1a8e470206811010d628d67435a21a900d520d5606df037381bac0de706fb01c100de40dfe1b73815046df436ca1b360d5d90e448590059b85a6858702d3d169c8b2627bd05a842a08d6a50b20059102d32d4f9166e05aa060b81c896d168ad70cab0917c151e064d0f71a4f58edd42ebc5ed4b4d5190c018011a3eb1f8439124bac60d285f10ab18327808ac0ad7041b020bc3ec20d0e056721664e6ccd1a06be636b65b6036cb82d4217680bb82d9e5ed48d1e434821a490c9a06500653032dc0cc0065218b42a8884732bda91a3c869058fc219340ca008ae065b81981039cda11080208e642d42da5115ae1956122f89190151e1e75467f21a050c9a0651065f034780d3c065d18b40a09508d89532046ba23dd0834082f02430243c3d32854205b3a309c172c79c20a82da461bbeaebe0de335a942c9016446a7c8c171b26832dc19fc0d3602aa230f9106c053011af366c02a08d6146aec85911b3ba19341a6c360e422681031193e9d744fb105a8462321930197c0d0f034f0103162d00adf031721135b0b42b5c32ac1e754206233f90d02864d0328832f80cbaa92239e80cfe4340a1a0911ce092e032681944194c2cc6066701a180cba066c04bf2235d43e2096e42488247c151c9c420c9a0cbe034f040d164581532461f21979194c1a76161c26af46efa1bc90d4806a906bb0359c0908886f088108e642d422b5c32ac245f102ca8eed39e80cfe43412239c0c9a0ca61663033380d3c066c04bf2a09543e205ce12dd05a846232d6146aec85911b02a11346c1c864d065f0343c0d3c3168056f818b908d8b167432f2305c194c0b67434e8309d412c16a1196e0cfe069b0b3a108d8855442980173539f416a10818864c43272d7b10c9a0c9e02d5033f819f60a970aa90ad70cab02b5c40b2a3bb4340a6e74a9941584166e352e45d78d68d68e405416bab05a8462321931193e86524976a19340ca00ca60332019a41a6c0d3f03490c8b016ce8c3e4613817380c5c897f44bf230590404d74d6a66d6166b7635d05acbb5ce9a352d7300b4c85906aed05a946efa1bc10d4806a603650379c0e0806cd1a82a2e1c17fe85f805f7013200c6a851c26e505a942008d6b46b600e6742fc02ffd170e1af243520377dad7cd65c0b4c85906b5309cf1ad52d2bd318c273dad344f25182e060a6a7d291608e1055482ac28809ab00d1c80e6485411acb816990b2013c9460b818286a7c35856aed05a946efa1bc10de486a4035301aa41aec0de703820d4150e120d6705c382ffd17dc06355542b56982d4234791a3e86904326832780ca00cfe069b033ec1a7e28270aa90b4e46efa951099b4d5ad0c9a064c065f0343c0818b168056f8113408d8b1c815cf0cfe1ab385548242224793e1416a127928c1705b3a173425da265159d1055811c98cf2021ca8b4e42d32379d0dea8b0e02c801a901a9e0da7037681be40df8070602a084f25474e0608039a2d50918bc0bee02cc29975091a0916025684fc831aa42710b28091e4f8905a846232d4cc16ce854a02aa233f925b0864d061381a783174347963f0864d041b033f82aa4239969e8a39319e402d390b4c8b0e02c8015046a2eaf6a468f21a410d24864d032803298196e066003290c5a008d8844d62f9040051d384f250e6886081a81a1bf11bf686a406a78351c1bce06c81a82a2578130e84c5420f082682d4aaa0c5bdc16a50ab006015a268d35518ee06a406d381bb40df2059842f821234122c0b8e09f905a942ac0d1c80c0286005a26817a40be205f805f70d25c69a834d543520369c0dda0ddf037c82d390b4ca61605870164018ee059842f8215042792848d048b02e3925cc379da464b1d80f3c89cf13148d288699234af1a5ea98c462d0349508d90d1e468fa1a490c9a0c9e0653019a419fc0cfb032905840152e8d6a695e21f15318810310cd2866a58b402a180c9a0c9e0236234180d0808274ab305a843262327d0c9a06500334834d81a7e161002602c8b016ce85c1187d174644b3819a50c9a0cbe03368339862d004c6046ba20bc26f4d1ad1774d22e11cc859004878169911ee8ddf448f01a902138070424c30f1f43c8227385ed48d1e468fa1a410d24b1f84326832780ca00ca6065b8339c0cc0065218b4011b14ca2b373020d020bc66d28a4f137f0558037e21a901a8e06e1037202abda34c2ee83994b1d873348d502004100111cc8c4642ac02c5c0b18058e023a823b80c4a0c4f073b2cf010ac20b3719e30cf201e5eb41942648d110689a86fc43520351c0dc206e446ab05a94300a180117bc05ee05f7017d40c6aa34916f734281a0c2cfd808020f56531485d19139e09670334a19a90c9a0c9e033683398195e06840263021b8685685f104dda13790a50082f11af0bff42f48150455fc15600df88dfb46ff21a901a9e0d56037081b901abc06b40220a2abc0ad0854d10af2c761e8f04c919f00cfd81eaca62904e78d0090be234054326819600cb4066d0673021ec098c09be42940116846bc32b80cd20d0767d105a942ac02ffd170e0bde0d7921a900dda0ddf05a721699161ccfa60b52855802fc02ffd47460b8705ef02d390b4c9af2458701a900dda261e0b3105a84b080273c16ce84c042e10170009526b7a0b508ffe068f2347d0d249cf4432683278194c0669067f0341c0d2c0cfb032908d6908188a97454f816a8173c05ec04bf2105055fcbb005ddccf0a175e0bba0797abb005d92b37b0c010fce456b8b1f467382ff2420621324150c33ae45d782ee85ed48f2f468f2bb250c9a05e90683855c82d423ff848be1e75467fa1a05193c06510342034b80cba055d42ae2209c0bd8846c45bf814c061f416a1151e3385122f879d548200cfe4340a3cbd0c9a0651176001a181a3c065d083922b1d0ac88542041782d9d11ae8b9625390baf05dd0bda91e5e8d1f5760032780c008d0e02f88ac7992ca2cdc47260bee0a98216991a9c8c7735530d1e4348219340ca00cb703300c5a185343ffc0fda1b015ed50fff19498cae5084432b61988210a42a60aec957600351d0d4a8d4e4355217a40c0086a403530353c1aac05f10358836d80dda0ddf037c81b681b7e0df7035e01c180dec12610ab184bac3ec2332c07f701c900eb207ed07b3a3d5d5ed4850605db0161861f60d1f581fac7e10f488c9e0200822b80834082f04e706d3119ce0520137f05581994211f122a414197bd416a5090884404242821bc122e32294246098580a788599064382d3d147c05f9431aa293915de0af602c0817280b682a81031b2c75847321d140f340f2f038a01e4565ca84c90283016185ed48d1e434821a490c9a06500653032dc0cc0065218b4011b165d032f402422121411ee95324ca30d76435e235ed0d480d4f06ab01bf00dea0e0f09308bfc9105c45ea11cc891e190d88f7878fac8600a0c058617b5234790d20869258fc219340ca00ca6065b819d019ee0660069f8194862d0322c02202239910de32c5047ba99880f24840c441708ca122f40a46090908e647ff024780920091f0242214c51aec84e943520cacd0df8c89664803290195a291b464f41e466410110611cc850602ec016185ed48d1e468fa1a410d24864d064f01940194c0cb706678339c0cc0066e03290c5a0098c1565046baca5c0818a662047ba12418fdc20b808342328451f04e082d4a2f385d923cda11ccb28142170217c0e28872602010bb250bd20bb602ec0bda93d2a0d1e484f04d1993e8c9e50e8ab27b0e95079a43da214288c4428383c942399643c050605db017605ed48586068f21a410d24864d032803298196e0664066f819800cdc0652192f0c97c360e8436021a823dd2a6410325916255e0bd27b560ca48ca603492f6a828332588824b0ba847322ed80bb02f6a42c3034790d20b1f843268194019be066003370c90d080208ae0f4a823dd5d92843602f49b079834a412448dac2ea11cc8c46458b816381fbc0fdf0797a3d990a142ec948bc8bda90bd20442468f2219c0c9a0d07055fa154055f44aa862343cbd637c1db60800848c041324db02d3417c4300416a1188c85b10314b1f1920c24c7990e4bda9212055960c1a13d6086c092f044bb21382d4a1ac50d6886a406ab320182c9011b10910865c464f0cc6833aa19d90c9a0650065b819818ff416a50d6286b448d601a901aac0f1f46f381c101bfc4b2a62d011b2203205220a7904b609c10c87211b050a20cb0d1e4348219340ca00cb703300c5a046bc16a1188c8ffe07ff816c80c040c060603818100c0a062a062b039580e58076103c703e780fbc07f507fd02d5c0b5c0c4e07fda1fe51cfc8c97024e8277815bc31c20fcb08e6422c022bc11ee8cbe4330219340ca00cb7064faa88832e2327868bc2d3920c42d3e084a0846081931bd03b92c6f817741e7210ac49d2118e050618ac22b5c0aa2055007ebac695635e8bba03ce214280f6cb0b761e10bba03ce2bb002310953046a721aa91a9e0d560383253198b60c66d08020bba185d81e710f6caec01764ac52830043ff862e007b658c3232f9197e864d064f034d80d300be605dd0c2f85b9a879c446ba14a414be2ec018bc8c3083004c5a008d888e645dd01e715d802ec94300217a4621a040c4a990225c47bc32fd0cc08c9e03280339c193e040c420d020bc4dfc11380ae8846c58b48d1685dd01e71141e3dee24cc27a311cd044d02ba2345d193c065c133102399089a046c42ba224b8373c345a0a1a24710a98156185dd01e71617c30f703db214285d802ec94300217a40be231404200810986290153023110d4e43552353c1aac0706037b0c3ec24c2c1a661f0312e465ba19750c9a0651032601a042310953046a721aa91a9e0d56038301bd824c2309d1faf0400446ba1158621a040c4417020d8105e08264352a35390d5086aa43530353c0d520d5606df8375c1bee0706037481bd824c2156307eba4bac3ec21cd942cc82b390d0c9063613b08e6464fa19400cc011884a98235390d548d4f06ab01c180dec1261187d83d3960d2b0a24a9912ba8d9622f780c8818d608444622617630f01861a55950c98864d068b2418820022399196e865c432f21934193c0ca607bda1930197c0ce6033c01a74141e040c430e2bb00105c052902960297c0c0084f5427a217c4112c04a4047ba20991a8e8d4e435521a901a9e0d5606c701c180dec09874ab18498412cc07ae4abf8fd78227046c82fc07ae8326032f8614c103211cc892e0497b0a9821330b797600180117dc4942089830ad432e21979193c0ca6033c01a7409ea852c0c3908e6423629988125c0530047ba8ed96e6c23992a64046c444b08f783262c2650c9a052c069b2dcd820625594151e0541154d064c464fa19340ca00664066f819b812ae6c1e611cb08b0797b08c87ff81fb45ed49f625ed4308653ec2391c60f839da1ffc07f24fb104414358a359d0d4806a9038201bc820229d2a192e0ade183c21fd13ec4c1d91d5e9f6260d6307013ec21e100faa21ad1f9d05a945bb02ddc179c1eb65d930a0f07bb27d882d4231191ffc0fff17bd0c0fd0bc805e5062b818b01c9e0ff643fe03fb91cf487e943d2a325c15bc09de056b8c1445f382c770f3508e6421b010d40818864c43272327d0c9a0c9e0328032dc1a1c0660047ba24b811ae8491048f85668473216a1188c8ffe07ff8bfc90c04062a062b01cb00ec2078e07cf01f780fea0ffa05ab816b80c480ffb43fca39f91fae8f4e464b82b7813bc0ad71766a2ebc17742cae57a9a10d8086a040c432621939193e86524326832780ca00ca6065b8337c1a6c0660033701a485b9a88f74294814b014be0530048f0235d08ac091f07bda283c5dceaec002f4818010be21e5104c701eb9133c896f02fb01488094809874922aa7387ff03ffc5f8a8ad6056b81c880fd807e847c383f381e8c873a47eb22778192e2fcb17ef8be7058ecb2ba0b508ab602ad010d40818864c43272327d25da864d064f0194019fc0d360350833ec1a7e055453f30173454bc2ee85ed4acae57a9a1a49086a416611ccafaf45dd0bda9223c2cae468f21a410d24af69432681940194c2f87065b819800ca4040c421a010d4104e0f3e58ff0ffe07ff873d05f368e3607c723e5d0f9c0736479f23e1d15bc0c9704ef0b1f40818843517ce0b1d8793425ed7b4c23995f06897b088f0bda55f0e2f8a467f21a050c9a06510326032f80cba040c53310209d63fc16a10aacacdc270d0fce47a3ab1f4086a103211cc8c46565729cf50b18058e04770313c48203f3a11cc85a84443811101d6c0ebf03aa2235915ae0cb7432ea19340ca20d1e03408653d217016a25ea60f4e079f01e941e8e0f46456b8b1f408188a8617ad0b9250b508bb602ec2c8f8473216a1082a2f1d102ea2ed80bb0b21e0b508c465723a2f1c0bd20bd705eb0bbfd1ffc0fff179da1cb00ec2078e03ef03fed0ff28e7e47eba325c15bc0ad71766a2ebd764c3ff81ffe2f011792238d80e9c0efa07bf83e390f920f9743e701cd91f0e8ade064b8b1f4081884aa07afa14285d92a4b723112f0445430bc7440ba85d81788839d9645c2399188c8cff4340a32780ca20684032e89988598c8b1702c7055d87ff03ffc175e05d81645a391c1d5e078403ea81fb50fe4a429064baec982d4210315dc842461ffc0fff5df70ffe07ff8b9c45dda8ad6056b81c880fd807e843aa81fa80e74878207d303f59192e2ec9525b9e5a9760810310ca48ca603490bb690b50aee305b3a176176843ff81ffe072c03b081e380fbc0ffb43fca325d76c439f858fa1cea0b508ffe176822ebc0bb00b6747fda2b79764cbb3458fa0fce3f4505a8462323018180ea3aa0c0286fc46ff21a901aac0d47035a054c0220c2a1975c41bf11bf686a406a78351c1bce06c80a9811568473216a1188caea8174122c5c0b1c055d4683a1a110c9a0c9e068f033fc16ce85d840bb05a8462323ff81ffe060206030301c0c0a072c03b081e380fbc0ffa07fda1fe51cfca8ea464b82b78175e0601437e237ed0d480d4f06a38379c0d90153008ab214280f6c85150226013d1082c867a4328865582d4231195918864d068f01a7816ce862e42ec0309ce4d43ff80e1a8ade0e55040042d4a12840944261e0b508ffe07ff838d80e9c0efa07bf83e390f920f9743e681f380e6c8f87456f0325c15ae2c7d020622a185c928baf02ec0180516ce86fc46fda34790d480d4f03268351c1bce06c80653854c0082c91564226014287afc15595be033fe11cc85a846232b6cc5c6c8a1f028901f200f9a0f874268a2b5c19be9e45432682ed80bb092220b508c4656e48b8950bcc0c571713a337d0ce0864d064f01930197c065c1523840c8268a29584cfc23990b508c4656f1a2a185bf42e18458b816381fce2abd455fa2ed96974b2385c048fd7456b8b81c54888cb7432e219790c9a0c9e0653019b40ce0069d0d83a14b16e6c24b80a600a5e16e6a43ed5ed416a1216e1e554326832dc19be2a44452b9b20847321760557a2dea4326832f811ee892e152221971193c0654558506bc482d2353c1a9c54c20b508cfe069b015510b9a1e59452f861e82d4210310c988c9f4329219340ca00ca6066f834981a6c066e069f81a48360e852c02a08b734563a0b6742ec0aaf53ec416a1188c8c060603861c82d423119145e2dba026921345139c05e604c7219b50cdc864d0328032dc193eb6d219be86704326832780c98065c1331040c8473216a1188cad63423a011d4125e2d7b16cfa179416ac07e956b422b5c0c9a064c020622a184cc4ad3b0abd05a846232b649180c060405ab8b5a10c9a064c020622a18082a2d1a4cc508e642d42b22c0818864c43272327d0c9a0c9e0328032dc1a6c06a116b421a681a7e046c45db01704121e12ed49eb09f9830b416a10b5a05ae02d5017605ad0864d032601a7808188a861331219750cbc8651065301a040d3a28260aa90cb703320998808d8889612af2d000473231195aa08a1f028901f200f9a0f87456b8b1f40818841504ab040f91a3c864d065b8337d663c16a1188cad3a42f28315c0fd28ad716a2a19341a0e05410abd08e64326032f8081888f7454301054125c055e423629708342423990b508c46569622c5c0b1c0fe707e72aaf515ae0bb6055f22d9d24d4341e11cc85a846232b439180c0c07030202d5c5a2e864d0326032f8081888f7454301054125c046c432e232781a2e15d2196e0664068b034d80c3885300236210544830255e0b50ac8b020621931193e8652432681940194c0d36069f81a4816ce8bb64fb105a842d6816b859b00f8707e70b3180bb02ce5020622a18082a055442e68b3a10c9a0cbe034f040d1504a892e034ea11b1194c197a196e0d36094e046c83262327d0ca4864d0328032981a6c0d3f034927d882d4271b50aaa85cd25db08e6462322b5c59768a1f02890176058fa1c6d4206233fd0d028415064f019440ce0065d10da84d08473233f90d02864d032881930197c065d0206223dd082a555a11cc85d8163e8aaf438da840c467f21a05082a064d0328832f80cbab1fe188c8f2e479783c7d1e4c074503cd01e7015ae2c7d0206210d4150c2c9342ec02a3848be1c6d522d043e119fc864d034f0a095184e062e4637268982d42b22c55288bd605b3a34790c9a0ca7558508e642d42105412ac0b67468f21a410c9a0650065b819804cc4046c449708f782d42194932ac8ca602ec02ed88e1c2ee809d0a8b60800897b02ef018010be22b37435201ac40d7c0d8606c701311130e84220252012c958342c5856260b1590808082e15dfa209939cc88671627078dc0a0cae561c7e07d056db08e656260b144588a842e3c3b08e6442f0b0b90a0c0740582505a8453d814f814fc07d2456b841985534b1050a0c0edf16188e5f96198b0e910ce1ce60a98039995872397e3c6eac620e6c0e76073d039f80e748ad757d30eb603972acb52a60886739cd08e642d42b068583688870222023bc08f00eb6075f83a390e8088d642a0832dd0c9a0d1e05b3a2ed8ed44b0656094b0003bac239957ee2bce479f03d1c1cccac0c0f3d08e643b401db10ecc8e5f43b68150415ae043c0220223dd10ce0cbe4326833f81a0e0aa64563055e82d4224fc09400730477721101139c08670f1789bb95e722b5c57daabe84433811000e6c0e76073d039f95f4c1eb00f5c07a807ab0150554a4273808782bda464f032d80cb8045a046ba235914ae04d2466fa19340c98994611cc8c464327032fc0ce0068402062267d150c051202b022c5c47bc1ce90a82044044338af15193c064e032a0ab08206423990cb2065c043da24b8123e235e080088e6420281018105c08264e732219c5734882f020c8ae71574c0f8707e701ea90ed8843a04e7023dd197c864d065b8337c3c3c235e11cc8ad7043b821d80f500f56047ba1504197c9063154d079e443b8f468f1b8ae5557220f4e15c98f4683b901db10a820ad7264105a855a68ae25193c0cbf068f8411116aeae0a19fe2b8303d52150415ae0a8f154d09ce56f505a8465f8347c20688b67456b82a3c0a844c7e0cb80ce70687026fd08340837046ba295c09a48cdf4326832f83cd240d21dae87a2439ca3bfc1f8c07c2075303efd0f52953042830273839cc886715a3a21dc569a1037465f232fd0cc2864d064f01944196e0cdf067383378360e89bf452b8106846bc54c9125c08ae065ba12490c9a331e55f8843c081ba32f9197e86614326832780ca20cb7066f832d819bc1b07422d0295c46bc10011a8e0d57036881b5413fe84f044132aaed2a6010860b509e1d158c214b40a542b1c15862134919be86714326819401a3c069405b3a1508176c79f2188c862a062b03afceeacac550ee4aafc1e9d05a855862abf00e8007665560a2738176c2ae13ca305a8479f03d1c0f3c9e2e45db02d9d1a3e8690464f01940199e0ce70337012d8098c13820b508c465576230180c080ebf03f2a1eb90a8209ce0f28a32780c9c0d170206211342ba423990b50aae04477811e01d4c874844e7079453c5c8bb6064f111f82d42ab3c0fc007a944e707945193c064e03440345c1a3e040c456f82d9d150e044d060b857482d42ab05176c0b67468f21a490c9a0ca60653819480818956505430113420b4aaf43bcc8f87456b9e4587e722b5cf2741cb80e6007360737839d81cf40e7e038601ce50e748e66472fa2b5c0a0c054102d4220b808428422154a21290130e8d8f435301b5009f88449154e02d9d16fc095635bb0d1e4348219340ca00cb70330011b1125c41320b50aa8745db02d9d1a3c86924d8aa1934194c0a57065b819484ca211b239e876a24c7c16a60b28051d4c450b3702fa9af282d4a2e980baa1802169c8b4f42ce107882d4a36181b4e04f944fb22e3c2584357c0d6262220b528d760365036780da206d506f381c100908898f04e3227ed16f68bef0278218d50a340c1f02f6a63c82d4232f90cc0864d0328019a4193e069004bfa6c0d51741a9836a42399549a2a434334a19340c980cbe13e2840c8253013010cd2864d065f0998811cc88f7449701134236423990b50897f4d8189ba4081884b5020d054c816ce88d74348224bc934c16a1196e865d4326819440c980d1e066ba69e88458b678473216a1521685611508a1028102c08870222023bc08f00eb6075f82359196e865d432f219340ca20ca6068f0335c0d02069d04bfa6c0c16ce85ce50a508e642d42a6ed14f6053e053f02d981efc0fa703ec03ee8101c0b5e02aa233f919fe86804340a1a090c9a0c9e032801944194c0cbe0667019b419cc0d2f034f019c00d08067c032e81a700cd8097f42602a775132c0997026502639157e84dc14f0823dd125ea30a188c892e0298a31b896dc23991ffc29d014e0a10d8099808f744970a72811ae8be6048f812414e142399188c8bd70266818b940e688e64623224b80a4208d74298a247c18fe09be12dd04d0455fa295c0a58046c42b90c3e8473216a152682999449f012801dee0f06020302d7c0980866943352335d0cd8864d064f01944194c0cbe067d019c00cba068214cd823dd4c560a9702aaa15510ab2055a133f0436051784ce8473216a1188ca95214c48a619086a04a60260219a9193c067004cfa1339178e0a1f50810c46431683f7942042399188ca975450f81f204f5e279f54be025fd3606a5360cd2866a43268327846ea867005eb106982d42311950808bc705ab0a5a1529a097f4334a19340c980cbe148b040c94a9a19340c980cbe02062a57d0cba86510340a79f8473254c811ee84360517824bc09a088d7433821068193c066a12ff0cfe4f3f08e642d4231190a2405e6508108e642d423119173c083713c40103116ce903e032621939193e8bc702f301934193c0650065b8337c19f60660054ba98ac11ee84364f3d05a84623216c8180c0c0707fd0a4385254864d069b061d8326010315218097f4b7e85d1812cc07b643d723ded141c05f80291013951b3c86a406db01be40df823520a7908e6441b020dc12fe8cd74328819742a64a3b6094c04c048828cd782d42311951d285b102d903018180e062a062b03afc1fae8ad7147da4b913e14931b19fd08e654758155519fc86814341219340ca20ca60326032f80cba066c13d3040c847ba24bc46bc2a3c39d81876514828db1470219b1194c06821470a2b5d457c1e05453c16a112fe84c0449f8129945e423990b508a7b029f029f81efc0fa703e92155115ae0cfe467fa1a050c9a0c9e0328832f80d0c0684032e8a30411ee8436049781575121e11b211cc892e046ba247c092215920b508c465453a2b5c4d5085e402f28a2b9106e040c43262193419fc05410aad0555467f219340c9806860206210602b2c3e1c0fd20fce4e1f08e642d421028102c0887022203ad80ea888d6456b832dd0cba864d03288347819ae068104bfa6c0c0aaa8b9e16cf08e647ff0a101085c085f023d01c310e24071d0394a10105082884f1427a87e82a30555837081b90917c16a150aa286a468f2347d0d20864d064f019400cd20cfe069b033ec1a7e097f5412a17380a8205544d6b055682d422d9d50b6285e467f21a090c9a0ca6034f019b0504a85ce12ff05a85429217353cfc16a10d388651066b81a044fce25fe0b5091161425a7a19412a1a790c9a9fb217ac094e0d81a496c4cfc34790d20864d03280337c1a6c0d3f0866a146017ae13424cc0387e0b50a77f13d78a08c50328401054302138094c05544260219a519ae864d0328833e80d3c069c11ae8a0a9505085890edb05a8540e09e74152e85cd062324aa830f434794f10864d0212019a412fe88374f3f0ffe03c201f553a6c2399188c8ffe13f0216300b1a078403ea81fc91ceca66003b6a213d401c2cdc169c8ddf437921a900d520de7038201bf93db49fb10c9a064c0346810314fec27f4434e219440a820cd702aa26c0d1bac11600a9215ea0a82055451baa152817ac094e060b876fc30ec16a10cd21b0304bfa2d9d173c9e7e4ab090cd45eb014600c120c8f0c7327d14d7da1931193e864d0328034d81a7e05a8462324bb52506062e463f0309d39f49ed50cd28cd74326819440d38054109418155127c68c1746eb05890e83153240e725cf489f0a0e1edd048452e784418398a2cdc169c86f0437921a980d5206b006b381560c4444338930c16a13606097f45b3a12d44dd210320b508cfe434121934194c064c068f019b035f69a7a12fe841a046ba24b8125e23de16ce854802a08554851784d082d422138086a04a602aa213010a900669433522d9d0c9a0c9e05eb034180ca80684069382e19155c041642b90abf868f21a490c9a0ca603348194835f6040c425304c0856b89aa10844084f0d7da19310ca4864d0653033f81a6c069213b8216240eda9d124ecc274f43a203bec0f0a078a0398a3b1d4ebc85081ded075203e081f581f6c0738476b29d790a101ee2420427564352035d8090890ec4831043ac5a7c15601abe06b106b78377c0884917308730ffe13a221fc91cec94b20edb0b4e42ce02d39169e8b261354906282d4215040aa48a8e05b3a2538ebb482e45b3c23990b508ffe07ff89b784e1e07a103bb038b80f488e6643d323d3c1e8c849d04ef0325c15ae1956134ca33f90d028682432681944194c0cce0343034780cba066c10f889a214776892e046ba11b1115c0491048f81031082a097e44b722e780b982b3a1ffc0fff027409aa00e44075503c103e980fd80fcf03e201fa10fd4073a47eb2127413bc0c97136a214d80a6426b2137501ec90a340a36132fa35d91af686a406ab01be40df80e0f132ea18d5190e97e64d06311a0b50864c432924bb50c9a0ca6033481a483606097f42e70b6787ff89b6509d026a8121987e887ff03ffc0f488e66456f07a687ff03ffc4d9c07a103bb038b934bc3ff81ffe04e8135401c880eaa078207d301fb00f8807e843f501ce91faca6be1330876c83dd29a1c4d6607aa4291014f11b6c86a4036503678131e990a470699ca123c047c130ba33c85a722d3d0b380b2705930997d30e218d60b508ad70cab09a6519fc86824326832981a3c066c0d81825fd09808b674253108b8aba92e586171ae083d2239990f4c8f4f07a322b5c32ac268851dda8165125c068143288197532a418e061f499803b2c31190f748a0e03d92550d188e9942272a8bd63525117208e1091e023e244f820622a18086a04a60260219a9193c0654020b2112932d4150446ba040c48e105d190aa88669466ba15280c9a065111baa1a70129c73da4c5608f74497914682c4948082c494b287e781f10242442280b528558212b08e6531488e0c4c6208f744970235d08d888ae0226840c82d425bf52a868669466ba4f8d191c064d0328818301a3c069c05b3a309c30f414880a7884e244bba56185ffa1740300c14f11b6c8db7435201a981aec070902422165063dc1981359e0cbe4330219340ca00669034821f18497022bc46bc32dd0cba864d0328819301a3c0cd743e305ed1157060182202122427e415600d6206f9037e0110117fe886f0be125cf4c1705a942ac10b69300840087ff04045192e0706439f21dc51a9e0d4e20f925ff530121250148c0735483e216241a8e92c4169d059d4c01042a104d2271250f25fd45230ecf8767a16744bf28461265d0558468b05020537814e414cc25d1456b897bc0ee025eb1cbf05080287028580a184ece1ffc25e503b8a21580a10050e35af25db12f021420142c046e27f307644214854c11a8e86a44b35097b030d088d40b3a25d24284028381d9c846147591ad71d9f076c428413b287ff0231c48ea256912b1a140814de0a6612c201fa80e748fd642cea5c1864f065c82002966d105c0429020f01074490c8f2e424aa1a900d8086c1435881a981a9e04404369036b810ce07ba4473228380f6484f00280a309825da040c422606a0d194e8654432683278197c065c047ba24bc236495500800855803570357c0d6206cc06d781bf00880843944132215d1a9c86aa4261014281a9e0d560300218050e0c06f631070ffe059f096014a3a3fde4afc25734903040042ac01074107c0495436021b090d4c06a9037101b98917c10010ab008264352a35390d4c0d4f036001b941b8c929a1ffc1011464b83fdc1fac8b3e49ad24b542cea56089f3040092ae2299c13bc04ee4a992523128ea557827809fb85570abf911785a892a701ce94aa686a4490d06b106ef811010b4ca33348f9253412a4095250d4806ae085924870e6b248152a1816991bbe86a44a0705581255015601abe06b106db01bf00880853c421ca26b818f424d605ffa2fb831ac8e4c169ca5300b4d06f624c305581281a1a901b6c06ed0f3d053c82ac036d80dda06fc029e216610c7818060a6405260523094740e6a85064a3925010fd507ba4200293580c6aa503435201ab81bbe06fc03810169918ee0601525b8215d107c250a091ea4fa82ac01bd10dea86a606a781b941b8c48be0800855849ed05a945e7817a02114856a437e21a90372410010ab024f343520351c0dc206e4499705a942ac0357c0d6206b506d381bb41bbe0def037e011010b4c843942c8093580c6a8b26063b02f78114e24c84300a2ffd15de097b02e8017890b8a04fc48a1040042ac01c150e0c8e0e43530353c0d5206e506a70371c104c8aaf041f056882d4a15600b3088a70577831d817bc060145ffa1740496e05e242a081714279284fc030687918a9824078872c3ff81fee073e47eb22cf80a0c24a01130815604902a4a54352035fc0dc206e41175849583588377c088085a64587247c87ff0139814ce111e44eb813a80f4c87ad51c183de9490e86a406ef816990b200aef02a088d742792840c48e10305c2e8ca3ad0aa90d1e16cf0d7f38cf040046a3835fc104c841d092b040045a724ec51bbe841d2463055806af836d80dda0439429e214702cc42b5c32ac1e754283246b86a3a1a900df8108a2a5d0a0f02850f5e8473233f90d02864d0328832f80cba81ce188ca45a0feb2323c18de30fa0d389cec4328810040d02816e0b508c4645eb02f5c3f8e9fa725b111ed05a72169918ee79ca47503d7a1ffc244847fba39ed192e0ade04ef133b91c8a140814de053905330909948522433521d28eec48588a0f09dda2b7839ac3ff8486a8ade03b8a14207bd4397d0a101cd61ffc242f039f215b039d43ff815bc056d1fad0ffe039922b7879bc3ff80fe48ade1ced059d0473231191ffc23ba11fd216300b1c07f24627839d91f9c8ad711eca41382a0811380c1a15d21a2c9e791a2f0f2f520808ec83b6c3ff8109e1956102ca33f90d028682432681944194c06580343034781a5e065d0336087c44368087a02b221599151c2f9e479823e651f688fc1141e23f20e6b064d03049eac87ff08f647bd41cc9257e84610f25040051dd81ce9088292bf4358a1180918c8f7912f623b211d9a8f7c1d9c8a0e1d9f133647510ffe11e3214300ee28e5f51ea88c81161c1314276304414358a1ad10d480d5606f381c101bfc10e5477923c111e288f190a18076c456b9f9091d9076484bd88ec80ed88ad7446b23bd03dd2283826081eca15ae7a7e2ac6180215ae88a245e60e7611d8a8ed439ac494465f4283826081cd21cbe8a162969073545070118447581cd221f28dd6092a8d7f43520377c0a82060d02d3216409e4c1134573c15601bbe86f1437921a901a9e06a9037081b900df006fe055791698332019a4095825fa141e1cd61bbea34e0de50ffe117408cf00e7c873a464b82cf80ad8235745338275809dc23784352234282d4219310ca4864d0653019a40d2416100d818b67831aa2fb8f5c4377c46e22d3a193c33ee0b50864c068f04c70206415600e6a8461024aa1b010d8286c243530353c0d5206e20363036b80dcc0aaf02b4215340a980af704bd05008226810d4094c4b0e35f6040c4543055491a42291839ac2abc0ad0854d104d05a9430022ffd170e7a920d4806a906f381c100dfc4a6e25961c1a0ab023424352036d80dda0ddf3d9f0d4706bf81cd50800a2e9104d05f80ad52305464b82b7813bc059d118c08ca546608a460f7507ba4587011849d8c8cb50d480ddf46550d7f024aa2c3898a42c385a748299190410010ab0082646a3a1a901abe0db6103804398220a359d243c86a9062f01bc8407a8c770b4d040048248110545e686b1435a246b0124c06a406ab0351c1aae0d7f0362037d80e080dfe08f01261830693c987ff03f590ada0b3e117fa29d88bdc156044c422f344eb88bd90d480d5f0358810e443fc3ff81afe2284092b05580220a4b010d629314435201b840dc80aaf02be0568845f849587ff0158415ae222903f901cf945b285350808a1c150e0c86a606a781b001a9c7d92459e8ac2098a84c444af1024838221c190d480d4f06c7035388a4c3ff80b3a22b31165288a1158c3ff8223c058903b8a7a7c0a8222bb03daa8984450c0d5f0358836d80a7885193653060d022704f2522be05920ab28420924ce155a1ffc050602c48771913d21675155c16a50b880b8718f72283113122a88f309ecb87ff089f80ee2a228079ba8a14265a86a406af81ac41b1c0db606ef814f10b4a8c7a07ff0125510fc86c04360a74ec0d4c0d4f04c32373c0e0a06e00376018d51ef484b9030c04714e6cc1a9111bc3ff808c23dea1ffc0a67088f288a00ee2a27b4352035bcd40435fcd6ac3ff844e08a67088f288a00ee29a8046b7a167408b84cba0b3a0ffe113028988442a8d4f06a701ae40d901a8003b8a88a01e6e91491ef50ffe05230f7a82d4a3ff8448889260293018d50e088705438321a900d4c0d4f06af81ac41ade0d8e06eb81ba00dea1a8003b8a88a01e6e84c5426228418365284ae16f70ffe111ba1a901abe06b106b7836381b6c053c4d4001dc54450222b1e6f0d4706bf9abf82d421518222c10e14967a15080ca492ed4653018548e1c74f0262c7544262c325d0ed42399109e05040cab0816519fc8cff4340a1a090c9a0c9e032883298197c06650342019740cd821fa11ef06dc0378814f118f416960d521bfa080085a942da02e38104c8bfe425c020fc0bf28526092b040042d4a2cfc09281057429e218f017fc85d50f4405f9820026a9c238c24bc11ae846c422502258121e04860206210690f5c16a12e8c161004e7882a020641160206416a112fe897e4274012b10a8405c00ac106b146b321ad10d480d4f06ab0379c0e080e0606ff123d84732311943508b1702c6016381cec8ade04ef086b80eda850610d6a33f919fe8681434121934193c06510653019300d0c0684032e819b02aca044148d603cbd4368040c4543015750828082702602297823642a3c0ac884180417825fd14bc235e236e48ba40ba205b4cab2213c23103cbe11cc85a850220816041a22144072fa7a7c4142111e0399285ac40ba205b432621939193e86524cab24bb50c9a0c9e032803298108e0cb703320337c196c0660033701a4811ee892f039aa1168148c046a422482258121e090e024301cd13d32854205b3a255c3f448c270d838323c3d6a8e664304012b40a3204fc429e21b510d4c36de11cc8cfe467fa1a050c9a0c9e032881930197c066d0332819c00cba1565047ba24bc0e6a846c452301128112c090f0487012180e689e9942a10255c360e0e66428c814f11b6c86dc43520353c1a8e0de7036412939091233f90d04864d0653019300cd8059d02c4811703cfa8d6f435ca1a901a9e0704036e01bc40b4a873545230849509cc111a44eb013b035f60e67473321301094c470a400a853c430c14818200216a541fa111e03992167408b81e7d46b7a1ae90d4806a906a3837381bac0de706fb01b2421ca04c44262a841816f68b8e041327e5d097004203ebd05a945d701758e6cc1934687c16740b12045c0238a454c5a74100111cc85a844bd84b6825c8040c43262327d0ca492ed432681940194c0c26066f819800cdc0692047ba1cd5148c08b70f3ea35bd400a86a404eb013b00d8806d506e7037581ccc85004517810d8360e894e05b3a172812f4842002ce9cd9856f027782310122e103fa8284416e12da097207b840818864c432724bb50c9a0c9e069b01a6815de05a8505c02d9d0c2c8c8e060b8c3e85471f8e82d4233f90d04864d0653019301a3c066c02ce86bec414c076644e785840238484c042548b6782ac01490088286b24f6a0d67847327a7c109e1956102ca33f919fe8681434121934193c0651065301968197c06650342019740cd808f744978235d08d8845a422502258121e0486020d0158112fe897e42a1013a0256423990ec89e9f1037a33f90d02864d032881930197c065d0ab2823dd125e089708d905190a7908e6502e8816d0c98864e464fa65590c9a0c9e03280211c196e0cb60330023dd125e045a044b846a8543010982ab4559425b2103225b471b60a0a0506088f0814115bc11aa08c407648824136d839aa1cc91cbe88b70f3ea35bd0d7486a403548351c1bce06c9252705e91018a299c0a480526052301cd50b528ade0220a1ac50d6886a406ab037d81bfc060145ffa17402fcc7c30403884e6088d2275809d805050ffd8399d1ccc9faa10100397d3cfa8d6f4352035fc998c213c3f8e99560f8511c282d4231193fd80732428287ea83ff612e8461301cd5400a1e7d0ff22397d17ac04e8042787f1d32ac0cfe4f85019343dc27e921ade86b943520353c1afe06d1036a81b7013fc916309e105a84623217a818de0c8f061f234d90d38864d0328819301a3c06810d7d858445b3c7eb909921fb80ff2214180e6a8e5f445b9e7d862327ea83cfa0e5f4feb231bc191e0c3e434e273b10ca20a8f042381a042aac16a1188c8ffe0fe3a33f919fe86814326832780ca2069e069701a700c5c9fb90bd91fc445478211c2aac16a1188c9cec0e36a327d32ac86500213034fc3f44862e45bf93d686b7a1ae90d4806a906f381b2421ca04c54262212b8d9ec7d093ed89f8d0fd4a118439ac1cd512de7dfa19fc864d068f01a782e5e2d9e0b508c464206273d039348c9f45b3a1940184e72fe151c0a8f3d950d6f435ca1a901a9e0de706fd843945ff41518222c05410aa5040042fe07e10104c8d474352036380988896f0e6b04b80262236390d4806ca06cf1301820027de0104c86a54272a1a986cfc13951b3c8d9f436821a900d4c0d4f06c701a940de806ad089411498fb1a43950de886f64353035580d8006aa0fa204008fad21a90fa3c16a50c820ba70bf305a94f66017e5174e73660b528d8e06d7836d80df804c54262214f117fc85d5039aa1001204884b904af020990a3c86a5462f10c582002351c1afe059d0d5e8495820027c943e6686a406a3835fc1bce10e50300a37ed1a9e06c8026222099107e4cc60ab006ed06ef81bf017fe86014872a17780de886a606fb817e518bc0b3f3d411f1f435201bf00c0290e542ce9f1882002351c0d940d9e04c787a20271448c437e4379d0dea86a406a7836d81bbe06fc0383014f10b4c8bff463d1562856f02778f8341004094c1c6d493284c08f7a211050d628d67435a21a900d520d560382036e80de40dfe029e22ffd17de0635463d016742d347b553dae104806fb011051ace86b44354835580de40dfe05ffa17e5190e0c5e05a722c3890f44bb425b079c61a3c869243268329819fc0652020624b68151e1e710ec905a942e81d7288290601835301aa40ddc0dba0379014f10b4c9e7a169d064139b30ffe3d931cf416cf0ff7030d016a53d7c86a406a38355c1bce0b7b42e902e98f3dc16a51b1c0def04c322e982f0c1470d94c18d520ae191a3d56796a188c8c3e469b234dd0c9a0c9e034f01a880c7218ba191e4a220b528fff05e703fbd15bc0c9708249d8182ac018f02f842fecf45c15b8220c79cc5a741518222c1d4f42aaa185425da559621f085604547869fc683c16a116ce8957468f2193433243ffc0e488e4e0872a2b78824c21f908009e87425c082682ac0132008728fff026c214640a38053207b3a719831ac1624238c305c5c347300200431e8f3941934193c064c067f8559425b271b60b4c8b0e0b3115650aab0fff034301a380d2a0ace45cfa185459b42b5c56742619214c1b220c1230fa163c0b1f0b4d0ffe056f07e482d4a129009821d9145e70769117f6104921cb0cdf069b013490a58187a0c980d1e020622a1ced44333c19ce04b6137f08e6462322c5c0b1c075603b6a2af91a0e9e3b0d0908e646232287c0a24074c079f21da109a28cdf433821934193c064c067f9c6d82d4231190bc805e603d2a1eb1139c09be4853899f847327841110e044403a021d211d1c850602a0827383b508d1e4326832dc19be046a452b84d284732217c08600721438b238bd0a820ad704e701579133e8685465306728eea877993bfe8ad705470781825da12d8020622a182a9416a1188c8b96061382b390c5c93ca1a1d05a843b623d190f5489ce02a0877b825da12d8020625594089a0554420b22e78172e1273194f05a8462321738172c0c2704dfa18b92794339e3bac076c47a3215043b508d1e468fa1a490c9a0c9e0653033f819f60652054b855942aa42b5cee3c23990a5a052e0295014180eca84d2466fa19340cb40cbe066381164092423de0b509db94e4d273b039e80b6742a10305c170c8c3e4693232380c9a06990c2d076643b2a1504139c1da8468f2347d0c9a0c9e067f0341c199e0ce702a921579096c0562137f05a845b3a75d9182e571a080085a94ecb21a901a8e0d5706f39cc2868f21a450c9a0651068b01a2815be15d20ab006b1037c821f909ac2f7e080085a947ff075c50d480d4706ab8379c0e0810110ebea20993b020ff705bda1748e5e416a521ca8ade05e79d7287ff03ffc1fde10e50ff10a470309013c44fb416a139ec2d9e0ca034fe0b3a2d3a20a42ffe1ffc0fff06af81ac41ade0d8606c7036d81bbe0def037e01c203ac08ff747f7a325c15bc422a1ffc0fff0e9ca11f03a9c07f84872a1bd51a9e0706080887545148c1ef208e2921811bd1d3c0a7904ad36531ba639bd0ffe0e9e0751c0a788a460220a2b787bd4100120228705438321a981a9e06ac06a701bd4104c9abe2251087e42ac0135021cc3ff81ffe1cba07fd81ca40ebc0f1607cb81f301f6e07f207f303fd80ff09ccc424281f91160e749a08a211ca0b528ffe030d017850b9405d002e90745d140e050603daa3de90ee28451045f08de87ff074480ee285890e3404728e8822b58220c10011ffc05580e7fa20b839ac082647eb21a951a9c856d03530353c0dca0dc6055782cdc567c16a139d81cf405b3a150810fc8ffe043781e9925060c1739dd0d1e434921934194c0cfe03291c6d8623244d09ebc34d90d38864d0328819300d0271b60d4a8d4e43530353c0dac107a04ffa27bc247416a1222c122c4e36a1508848c2bfd0b008b0e0ae10a8f04238155519fc8681432681944197c065d0a9910828200216a509088d77435e21a981a9e06ac06a701bd416f685d20e5e0826869f862e831aa16703234108508c44eee1ffe05e002ef043950de886f5437b21a981a9e0d5603560367c0dac06da038081af01b2c070603550404427fc1c9f024222c78163e07ee456f05a6847f0727110de21fa131e1c9810fd12ed096c1c6d820023ffc122e048c0413212c90a789c7905ffa71e115ac0ade0613032181fdc07f907c701fb40fc48635430ca11880c6c19410210a3b790a8a050602c30150425b0154a0bf8110617fe8ade04e3871bc0c6a8a4e463da13e008c427fe1ffe0a470f79040c4ab29887843784da837e26e7c6fdc122443f4118424ac13c838a290e546f3a1bd10dea86f6435201a981a9e0d560358836bc1b6c06c0035e01aa80a7895300dbea6b1c43f4281c08008fff02ac070201dbc88560e0e06d613866053c46db236dd0db88dba435201a981a9e06a906a381ac00d7206c806b3820990988883f043f22379091210e60b529b830262a1311171c1c2b435201ac4ddf410011a8e0d7606bf82099371a083f05ff2321c092a0484448b8122810fc912111bd1c094257017b8098a9b2706c721b210a7886a406a7828dc1a8e0d7606bf837ec09088bfe4d5a8321c24ac6ee42d4c16a51ffe1bce4211054c132ac0d474352a1aa10d5486a4035301aa41aac0d8e06d7836d80df806d606d301bd80a7884f00df3a6fa416f685f405ff21354130e90240f7904ae02f71b688473216a11ffe1b58428f216f8090a1b7b0ab001ef116ce840c45470155519fc86180326813f913fc8656065f0259808ac041c443b08f787ff86eed377a07bc48a786f140a788db648a686dc820026e0c098884b904132351d0d480daf36fb04ae02f71b7782d4a6d613742053c4dd7217d016f68de7435201ac41b1c04c5426a087e8dd2813150d908d4f06b3037ec17fc89ae10fd054622a51b5b426a81a900df82ffa1b6c86dc43521b5e832692bb8328865d8dcba1a900d620daf06db1b8487ff8351c3720053c436e2353c0d906e3a37060fff08a487bc86fd21bf91bfc86a60354835580db00dba035a06df429e4363d0d9086a606a781b601acc051e448b887e834925a71194c06522acb04c546c72363d0d9086a403530353c1a8e06ca0366837ec17fc8bef026406b5026cc10f82a608d4746a721a901a9e06cc037e03658358213661a9e06c80d9e84c4826a82ff9367a4a7a366e1b500a980131509889b5143521b3d86c304b282d4a1560d8fc1ac01acc6ca6188c8d1e4348219340ca00664066f819800cdc0d3f04ab840550c5c843605eb9b078200216a51a8e0de70413225d85bdc16a50ab00d8e46c7a1b210d4806a606a78379c0df40dfb36310519025686c9c29e41560087221fa1b6c86dc43520353c1a8e06c80a9804c5852f04d286a3a1aa90d480d56037c81bf00dec05f005bda17d05ff434790d208692432681940194c0cdf067f019b80ca40aa6454781031086a04d24268a27384c7420fc413413a0129c13021a3c9af943268cb787ff83d9d140c6bda109c425a24da16a22d38892f044b046c87ff869d07b3c3ffc2e5c3d9e0b528558037081b901bce0aaf0567a15305bdc41f0142c04424917041681acc848446a7811440d7211ca0a7899663579086e157f195608190d4f0d79052603228121127562d3a142c4ece15ae2a5e08b812561aec0d7f358f0d76070b069d82424194064fc3ff80c98068606978103117ce0a8f159d0400443781211104c85a20230049585ff22fbc2644125508008460104d06f507030433831141170d3ac4ca8238c353c0d784c9e354e10020d9886cd435201a981a8e06b8354d117d1c1f047144930117822f412121a9e07060c6b08b6104d107c08e50c4647ff81618186c0c27076f21ef113be062e4284022f80c6c0a2e031aa13d50e0884490352035bc238416a10a2a04e8025285bf5272a931a4336210d4156e0ca60d3f01a0816ce8a8e2063094f05430416824221170238c4c6c206434790d24864d0653033f80ca410314547840c82d1064682d1049587ff85cb81dbc89370c9f22b580adc07e843f12651c2dfa07a44cab05c2d19fc8cff4340a1934193c0651065f019d41a3c069e06a3019500cf00d27034e0670433e00f574d0da219c296c1a3d435206934d1fc448c242410011ffe05350808a2fe80e0a870643530353c1b3e0d4e03de2139512ee209a34749a25346d040046a3835d8d1243ffc1b6c053c429107bc8200214c80a3809a6031aa1c150e0c86a606a78367c1a9c04e2441322598105c097e44a7840c8cff8c46824222099123c082e080aa1031129e0a86044f04168cfd8681c20f8194b0623267ad0a64051c0ca421a901b3c0704031aa18f817de04e543172259812fe8a5f33f90c4646a72353c0e0c10110cf5a14700c6a863e03172323c182c30fa33da86a40358821f920f88d4e43552353c1aac0706037b196584e781301129e470a1bce070432cb19cf0cf321b350d4c06b210fd0fff04db212900980897e44e78295812cc0f574ca421a901aec0d9e06f381211123c0524080aa13952c701599020622278aa5c3ffc20f88d4746a721a901a9e06cc06db01af01b2c04da4242213210a48615e11cc85a947ff8121410de0a37047ba668920f88d4746a721aa90d480d4f06ab036180d980db6037e036580e0c06f6080886594136c84da4258a13210b8a0bfe4270985782d4231191ffe194b0cc1866090be20bf60b1c02d9d2c200f5745f7821f90d6286b2435201a980e0806cd031aa26d90c6c04a403172130112fc859a02908297c0b9c19023292379e32fc8dfe46ab01ad043f43ffc3294196505ff21ef10a10196b435201b2810fc86b246b3a1a980d5206cd06dd013690a788522099105a946c301b30136c85c509630d4f0db905a842d4a31190bd205ee05ef02ded0c6a85ca031f02d9d0c5c84a802a1018385c3416a10c98865243268329819fc069202ab215550a840a8e16cf1011438221a900d6221fa0cd2866c4326832980c9806822e1704004244851bc46f46154314699364808a1c191a9e0d4e083e11718a92a640031f6192b437e237f90d480d5606a381ad020f8494a0b528fff0c650180117fe85e905c381f8916f685ca05d3061bc0f488a3705ef0643920f8846e06a3a35390d480d4f06c301b301b6c06f906cb01c18301e14f2088486b1435921a900d4c06ca06cf01c101b0e06cd037d018d5096214d621e90de74b7f21a90085006b124a518c30829016a51ffe18ca022121ac50d6486a4035301c100d9a07090c7301e91259285a942e8017e816f685c52ad305a9462323ffc0a2a04e8025285bf50cd2866a4326832780c98069e033801031086a04d242f482f5c0c02862e42e8018f80fc48b7b431aa5328314e45aa1ffe157e443781e912dfa8bd7030693e387ff841f108dc046d06a3a35390fc486a406a781af81b6c06fc038401c182994053c4322018d50c6c18a7024724e7c2afc87a442f485bf518f6860827c7059003068150415de4f260ab018724bc2241f11a8e86a546a721aa90d4806a606a7835581abe06b10366036bc1b6c06ed037e01c200d8006bc038301bd8090890110c43010e422042a182ab411013104060144d3987782d4a3ffc0ba00b7b42e201ef10a1008b7052304749237214f20b52922a0300a4dc817bc4b1a30da5e121c1e8d561af704e802529574883e2351d1a9c86a406a78357c0d620db6037e01af00e0c0484480882ffd08808fff02ac010e517bc09ae031aa14980f7885080a79082e02008600c30541784483e240780b528fff02ac041f11a8e86a546a721f890d4806a606a78357c0d620def037e0367c0dca0dc6038302abc2022060045ffa4338170e0b7b45d3011010872916904d381fa1138e157547aba273c8e143ffc0fc4980e483e2351d1a9c86a406a781af81b0c06cc06db01be40df80d960383040442a4a8bff4237011b40bd2157e0a65012390a788c770a6b063589b7010010d6206fc0221255f9104c85e906a722ffd1a9e46460b5085a947ff817c42f7684850b7f05f782dfa17460b1c01e911eae886f051b817d80bf00b7b43f4217b82fd2165605b3a34790c9a0cfe2e1905a947ff82fdc0b8a15694366a1ef10d4c05080291036dc29e423990b5085a947ff819a50cd8864d0653032f819cc0d1e0341023dd2f880b7b42df02d9d096a17c503f4217e01eae89cf051f810e84dfc55d493743ffc0bec05f507aba1fa1139e0967043b828fc4dfc3ffc2ea086694335219b10c9a0c9e0653032f80cda0ce6068f01a540ce006820bbd81e910a2a04e8025285e6d0dea86f646a7835580d7807060355012112022107c0bbe922e8473216a10b528fff0bc402d9d0b7c0bd605bda267909a485f504c7210d80fd08967043b826fd147e23de0b9404b50bc225dc083e44120bc0c2f5c0a4018ba1aec070409fe2404414cc0508267505a842d4a13242dfc04c60bac02ded0b7c0b67425a84dad1ffe06a546a721aa10d4c0d4f035481b140dac06bc06d30121109e007e242a5055d4173e87e84613017e00f78897a02840291827f43ffc0bec05f507aba1fa1139e0967043b84de82d423ffc2e8a16fe0b1c02d9d1a3c864d067f05c3d139e46ea1ffe1610025a83d5d17de05f803f421f89152c1619432681a540d3c0b9f420022099188c8d4e46a781c180c6a86360613862e82d423ffc2d0616fb428b02258125e046c465ba19710cba864d064f019440c980675068f019e019ae06810b7e81e912e1617064b3c01031105c16fe0b1c02d9d2c200f5742fc01fa12aea1f8a1ffe0ad602b701fa127141f8a2e081678081905a8441705bf82dbc0b674254154b88d78400827401294260410010b508fff0ac7057e02cd807a44b4e05ab02da6882e0b7682d9d235e5b7a095004c044bf2297814ac041a046ba32dd0cb8864d064f019d40cf009df060f04f48200216a50b940b7b42f7048c4080086fc05ffa404522561c1a0b5085a94b5d02d9d0b94167802062327d0ca00660080aa247809088d76435e235ed0d480d4f06ab01bf00dea0e0f05bda40440bdc2ffe095004c0452f829580c180c3e469b234dd0c9a0c9e0326019e00818844c13dd040042d423ffc2d18169905b3a12a0098089cf07aba17e00fd087e2441322b5c105c568a11cc86904b2c96668473216a11a9c86aa46a7835580d7806f60242258e0123c0b67499a88f787ff858401eae85f803f425a152c721f8a1ffe162b0fc50fff0242812682b1c07a44437857e02be295eb0b2207e282e7061e84a78113009808a5e052b011b1196e865c4326832780cea06782a970669466ba55290c9a065102261559868f21a410d24864d032803298196e06600329040550818892e0226046c8ae1a1940125c49a20b528fff02e5012d42c200b7b44bf23d5d0bdc04a40ab4a1b310d9a86a4035301c101bf410112ac70fff0b18210042a9416380acc825fd139e0f5742fc01fa115ae578e0b528fff02df012a016f684c042fb0273c7abc16a52bfa162b05bda16f8b0743ffc2c32864d0326032f808189015422605581125c0ad7023621fa10cba85f8032883d5d19ae58421ffe0669067f058401eae85f803f422b5c151c1556139e04b412ff05a847ff8568916ce8ad7068f21a490fd0864d0653017e00cd2065207aba1031139e094f09810fff02e5017d42b448ad70fd10fff056b015b80fd087e24af185580af4457b9202295ea0e0915eb0af0057703004379d0d4806b1088115a2420622a380c9890630aab12da467f25620340c3ffc0fc495d905ffa37f91aac06b4088105a842d4a17a4170e0b7b42e5017482b5a84010aa5056ed14bc0a5f0ae182d9d0c1804a802a1030f9170c8d37464f0d27868f21a410c9a0650065b8198011ae88ae202b05a84aba225fd0950041a05b3a34790d20864d0328032dc0cc008d74497101587ff8568915ae07e842ac011010d6286a4037081b90155e15a60b5095600206219310ca4864d0653033f80d244e1e0b508fff025a8259c16ce8f57468f217e00c9a07e8467f15758274012942ad084c04334a335d0c9a0651065f01974a99c20991a8e86a403570857828a9576821e09bf87ff8219c10de07a4428a813a0094a125c098104a509a50ad725b504c042d4219a50cd4864d064f034781a4e0b674306015085c3428dc4db4145409d004a52aab08470213040c898902fbc31ac14348d841130150c0556467f21a050c9a0651065f01974202a892e08d904c04334a19a90c9a0c9e0326019d40cf0040c42260277c4f3c19a519ae864d032881930197c065d2a690c46428a813a0094a04c04334a19a90c9a0c9e033a81a780cf009df03172305827a41031202a88ae049708d78200210a44134351d1a9c86aa43520353c1aac0702038301bd891ec54110b200916024605448088486b146b321a901a9e0d47035c84dcc46fc16a50c008bff432322e1c185e2dee1ffe0422042b01e650fc4854105838183427929116095804d150aa8857815cd14fe43520351c20f814b6247305080f7906b106c301b301b6c06f9037e01c2008828fff02110215820f8879943f1235390d548d4f06ab036580e0c06f60a65052d80a7894d6031aa4e7c0f48851502740129409808669433521934193c0675033c0277c0c1a13d20b528558062f019100a4a060045ffa1320170e04b102f8221bc4d7c31191ffe051d051b818d50f48863e02740129409808669466ba19340ca2069e034e018b9191e0c1605838c3e82841262824604408284014389c2410010ab0148044470223c08900480024081d7411f40e974a0b2142009e4047049fa235bd0d7086b944bd81a900d4c0d4f036501b540e0806b006c381b341acc06dc0378837ec169c8b4f4a42214c80c8a0522031aa132008808c77021ca136126e412c613fc853c4321031e831ac100128a8145b0a3722898144e0f6e4284014f11b6c86dc43520353c1a8e06b9083e011c508ba209a28b48856083e2351d1a9c86a406a78377c0df806bc05a722d3d211414550242250a909280508028713b3858f13e289ea94588246142b8a15229980a104cfe08f84f420ab00a1609dd02d39169e8b1f0a1f211f80c6013fe46db236dd0db886a403530353c1a8e06ee035c841f00b30845208e5142a49dd01468169c8b4f4246016502856907c46a3a35390d480d4f06db01bf00e0c053c48450191431ac44888b9c4ee8169c8b4f4a12041f020b44ff21a8e8d4e43520353c1b6c06fc035e01c1821140484459f812500c6a8c7a0a79040044470223c08900480024081d741d2c8a160238235bd0d7086b9435201a981a9e0704036a01bc4169c8b4f49ef231e818ec27da144c0a270a79127409170484842b12a789dd02d3927541274079b13e18200222380e8c850c042b045ac239435bd0d7286a406a781c100de20dfb083b8b4e89188db686db24ee06dd44f7462344ee85a7c4bb9124e04942605059c0c6b0669466ba19340ca2069e034e018b9191c30fa27740b4e45a7a1650164e4f3e0b3841ea20a41087484501a901aec418a193c34fa188c93bd0941830f9191c062e434f234fd0c9a0650068b01a24990c34d9264a34de1ffc3dea1bbe86f2435201aa41a8e0d67083e044189c2211b89d542d391bbe86a406bb035fc092a121220fa377e0e6a907c46a3a35390d480d4f06ef81af09d0c2ebc300c3ffc27301ef20b528bde063da2ffd0c0285c402e80b7b89cb0b4e85dd0f8687b71385828a813a0094a04c04334a19a90c9a0c9e0336819c0131c267a0aac92da0543040c82ab215085b3c167424243ff81ffe133f428a03e3d1f2c07cc47cf818c00c620e6e42c484da9088286b143520351c08bc4dae0b5285ee0300a171426c41a901a8e4dae2588351e104c1002080085580220a1ac50d648d6646b3a1ad10d4806a606a781aa41aac0d4706ab81b101b3c0dd606f3837d80e0006ee035c81bc81bfc08df45a7a40ec0b308576041324c3909c484e442fb010800c322bfa0c1a05410958018750aea845025030ffe099d23fdd1cf6905221150fff099821fe9266839fe20301bca202c1a420b12132b082d12fe82ce849589960735849384848352035fc24ac4ca898144c509774100108b8045e2145045c09090d561bfd064d064f0343c1a2e0adf15cd0a8f08600ace83462329867b415285b3c1934326419a50cd4864d064f019b40ce0423a124e43c224cc19a60b5286004300a17d8867c16a52610060042fca17540ba810860b5291d40210a15388eb418340a824ae22600498a131e138a0b1212fc02422167495fc35d91af686a406ab01ad41ade0ddf07078237d169c8b4f42ce01155164c18d620b412120c98929225c505a948e284ae454f44b6025b412e2020622a18109c155a188c864c464fa19340ca00d36069f92d18647062e821202a3c2aac311919fc86814326819440d3c069c03172323830f42b5c0a8c122c4931855586a786f583002180517bc05ee031aa17d05bdc1a906efc1059098092430ca90b3e0220a12550d6286a41aff0cbe11ef043611ef05d40c0108e6494784ac0256208f74443811182ba41648954c34591a2e864d064f01a781a6e4a26191c45b60c1a089f0aeb0a26051383e7c1cdc8f274286014f11b6c91770db90dfb483404c48298061e8872926186bb21af10d480d4f06c7035380dea10e52293064d0647834d830f432f90cc4864d0653034d80d401283219b0d36187d0db603768377c244e14f2191e060a187d0d36434e219340ca2064c034092758334a19b10c9a0ca6032601a0824b410320a1846de0c9a0ce6137f0fff02c4878682c483ffc3f14442d16ce8cfe43268d1e83280198047bc33f90c9a32fa0cd88ca60d050a86212d0fff0f7905a94300a18010bea0bee21a104d24922066a8212015242aa41931193e864d0328034d81a7e43360b1248fe0c9a34da0b5290e50300a18010bea0b7b42f682e380c6a84c5438221a906c74327833843278335443940988914922530fff0220873c88670180521c418020c8a2d1a08828d664919a353c08bc06b908e304004358a1a901a8e209a155e15a208f8045c24470ad702a3055282d4a180523f818020ab00b4e48cb85a6863d059887ff03ffc243e11900ff11190243705580359246586b3c3ffc1fde1048242f0b0f08ab0d4706ab835fc0d880de706fb01c10202204414359235991ace86b443530353c0d520d56035b01ae41b740dfe046f211c523d206014300247b48fbc18f00c6a851e42fa017b85bdc10010b5284954293018d50bda0b7b42ea817500842209a09280c87029e218f031ac2c3c23c285a2024a018d50a788a3608ab04e20bf304004413216a5092a8a4602930149023a8042142a68174816f685f922c105a945d304bc82ac010e523920495429e21470135c063546438bff8299014980c6a8bde18f705a942e90a9e83490b67867f21a090c9a0ca60326019b00818842404b3897f82ac031e8597c3ff81ffe118f423e046a81fde07f848d60441837b220991aac1aaa0d62916e22f3055808c822498124e04414358a1ac91ace86a4035301aa40e0806ee06dd01bc8202205a645a7214f118f442760d4c06a9037701bc80b30169a0e0c40460b1245b21ffc0fff08b884044230e0fef03fc245e4220c41680908844146b32359d1a9e06a9035c81bc80b1245ce1aac0d7b09091171202310a1080106b146b321a901a9e0de7036411568239224585a7c412038241ac41ade445e21184046191e18ba08e290a60d7305c418f705a94300215a517fe8b8702e905e2829e21255146c415e170e2ffe11cc864c464fa19340ca00d160330015d50b2423de21ca04c4481804c5886106f182830211c222c15560d628d6643520353c1a8e06c80200213110972209a089411b2108e045811af05a8488b01551108e0426020621931193e8652432681940194c0d36069f81a4886b416a10d3c8d3f4326819401a4c069005b3a2f585c34353c1a9c209a0970293a0b5289864210a17140ba42dee0a4814f2088486b946a78d66868f8b6787ff0446909da09de1e6f0ffe039f213b83994428c46f416a1188c8cfe4340a19340ca20d1e034f01a70219a862421ab05a842a922a990bb8084e02121092830ea194434e411090d6286b2435201a981aec0d7e02470484864f0d3783060b678326866982b0215490d088c9e19ff04e5026409af86efa41f424241105169c8d67435486f285a721bc50de48d4f035481ae41ace42920b5285de05df8b7b885a05a982d422ee80a0a0552467f21a050c9a0651068f01a780d3810cd464781879187c861503048b67831aa17b45bdc42a42d4c16a1188c90c7031723018180e1876191c06140c3d06a606fb85f9846f2353c35cc17b431ac16a10d0c8d0e43268327819fc0d1f02a921760176c2d9e0c7405c60be110ae05bda2e9c0be80620431d063582d4a17180bda06204320863585df02eec5bdc419c66fc353c1acc110608e4848908850484441321af11a9e353a0c9a337e0b1416621bce86f543520353c1bbe107a0b4d042408190bff430022e1c2f84103116ce86524653069284c704ce8823108783520704825a840c82d4a2f38179e2ffe0ab006b10376811090918166211cc8ffe07cb81fc847bc2c9c5a7c1a906bb410010850209a0d780706207305940c6b0b4f4300a180118ee0c870c6b0cfe467fa1934193c0686034202b1d0ab885f120a7094e133d0d4f0d91064d19cd1064158f060d1ebf068643268cfe82ce81670090885940246018d50884901a0e0910481aed040c4653065286bb01c1009088b3f0c6b05e917ff0dfe46ab01ad0220c23990e9c0eaf11ef08e6439b039d847bc379d0d4806b1088306a4038206358473216a1207c08f747ef03f9c5b3c16a10f9007cd16cf0589059b8b4e831aa1650242423990fc007c211ef08e647c383f3847bc2b5c553c10011a8e0de70413216a512ec044145bda1ad1171c0d5606ff06018200216a5097204ba041322ded0d548d560ded044146a3a1a90358c36e90d520d67088306500cc108e647ff83e380fda23de1ffc0fff080383fbc0ff087fa07c781fb80c90064a0c6b0ffe032483258192e07fe03e603f981fee18d6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17230 21325 == neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17230 21325 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 23 0 0 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩, ⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 25 0 4 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩, ⟨(m.bitC 34 0 4 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 2 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩, ⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 1 1 (by decide)), (m.bitC 2 1 2 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 18 1 2 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 21 1 3 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 1 2 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 34 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩, ⟨(m.bitC 38 1 3 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 61 1 3 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩, ⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 54, 65, 77, 85, 121, 132, 142, 155, 193, 200, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125
