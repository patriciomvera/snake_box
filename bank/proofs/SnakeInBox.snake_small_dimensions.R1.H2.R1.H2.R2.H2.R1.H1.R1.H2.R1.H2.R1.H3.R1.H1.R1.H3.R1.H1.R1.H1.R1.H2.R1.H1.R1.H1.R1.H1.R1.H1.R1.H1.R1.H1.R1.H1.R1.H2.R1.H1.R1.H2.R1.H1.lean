import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 2348867587)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 1122313)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95118293082253))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 97316511015053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801122309))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47832447000599) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48930482233353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 101715094462601) (leaf 101715094446217)) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 125906229469349)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56627600613383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458745999)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 91882494582086001678942224))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135802102669463) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127008023109831) (leaf 118211393151111)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805)))) (.fork (.fork (leaf 57729259986953) (leaf 57729796874309)) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 44535388921869) (leaf 59928820162629)))) (.fork (.fork (leaf 44535388872717) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941)))) (.fork (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 135804250415303) (leaf 122609976631495))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164807))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 123709622493337)))) (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202699579599)))) (.fork (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490641))))) (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961617)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 132507057660081) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204444672215)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8523833451) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4210959) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227377))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4342087) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4342105) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4325725) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4276581))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424121)) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4456903) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13825564750)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4305d14d8a615f236089314c7b8453c13a29862685c3a54530c4d0526878fa44531fd306654f0a63fa61eb29614c2dcc2c661e8a9214c78bc135e17ef0f028566414920b850ae482aa43ce609730fe9820cc13e60cf30f0c8948419d139c98bd68798c2d060a830afe82ff4432136c99d64875a24d93274904b94eb26582208189564c7f4c165532c98bd68798c572216830541857f4103a1e7d054e85c4c18d208470fd587e6a4e93083306794ed2654a20c0a95a4c20cc12e5334995c8821a46e62203096a4c22ec134935498fd58f6c24a9336910b418f644150531498f318234c12593e498bd68798c5dc228890bb88fa243c222a891118877c468620cb11ed885f043dc2091b0fd5859ac12761d7b05838211c11760b0d04d282d4c2e260d450b918207410061e7d06414fa263bd634890b3582b4412360cb09544c784447621ef10bd58c0c41561348984f5892263f5638898bd585e0251130b1b0fd58586c19621dc118f04dc262f5a1e630b4182a0c2f2617130ac2827f412fa081c9284c5eb43cba0c149484c56e416b131098ee487aa242131ffb0bc0875ac2ad536099d388e7c4636230091a0487eac2c362c098f26832c268130b1b04238a404189a25b09804c5ffc3efe08ff183885dc47b621fab1e388e2c43c220a5b0f78825ac1a3617309cf8c5eb42ffe3bb114808bdc43efe08ff11d885eac2ad61fab0eb587e6c3ff62b910634821a42d060a83054e82d7410392f7192b885dc462e21deb05f5859ac12d6091b0f7d831346f612571858d87eac13d631718f0887704189a31e110288eec452013a718f838c7443f5617ab11d84f1c613d61deb1a38c7eac2cd615fb062d8e2c260e31f1b1598859ac17f62b909bd8c2ac42be21dac9dd8c291c2cd60a6b11d8c77042f013db184f58586c61a135b18b698278a4b630cb1048d859ac50a131b18afd82fec3f56166b04f58586c3e3628d09558c7fec3ad6156b12404f2c63cba0abc9658c20cc135534b18668878a4137138b195c88e20410d130b18fd5859ac2f560c5b1b98c21a43c5217809d98c5a442c612b31858d87c6c3f56166b0fcd829ac4a63288104344e4c67ea21e21054a4c4c6175a0cab0b5587f4c186609cb0b65875b418fa091c9118c784413c229e11a18c7bc42f0217310bd58c0c63f56161a9018c58a41a893fd18664820725fa30a471480826924fa31e11048d859ac3bd533d18bff8d74418b216590f674d7462ffe1fff058b8296415cd31d18643859ac123617310b88829843e0e0c870b4387eac2cd61d6b058d8246c2fd628d18bb88c34647c217309068c5b4c3b453f5185d68598c1916168b0fe9828cc19960cab0f958ea442ac6359092a8c568c14661f2a94a8c784413d615eb0fd5831ac1636169b0ff885dc254a308330b954c94616861d6c9128c7f4c3ce53c51866a87c541716083305454e14612d209e89428c77ac2df626409028c5dc474821ef10b7d8e24415613b919e60833ea572317ad0fee878f410393d918bd68d4443cc535918b698768c17460c2318c8c590c3ad921918b898fa463cfa081c9748c7d4c13493691910885eb24d230afd04f14ea46175a16631a488278c130615830ad14d24615a61fc30ed14e2462cd6091a9448c2eb43f16084b0fe9820cc19160acb0f8a8ac4619ba33118f6e875b246231593044e85df25a2332110bc04d4467c22081d0aae827f43f4615930b894f8462f5a1e63044e879f43f4609530b894c8463b8217309108c28f417ba081c9608cf88411e534118be082e5248230c6b04354e046193a171d0b414c0462f2a0b95064e87574103937e18f0887bc477c317810ee087cc267c31ef11c7048f863de21e109ef0c586c15620cb10bc88e7863b8229e18bb88c7862f021f1b0b35829aa5dc315fb05fd87eac2cd609eb0b0d87c6c3c220ab10f7885dc249c3166b0bdd4e38617e208f49470c57ec17f61fab0b35833ec694209ac93b0c31ac12f53b618eb085dc256c30c830541834742ef93d618b34875a25ac32e8118c08ae045a8234c115108d8847742165919308de824cc309a504a282f8254c31e990b0c4c9862d62159f043f831c258c317ad0f3182ef42f7a0c829430c5a1c45821d6b05f885fac3c2137a19ed0831342b593ba18b5885ffc2f3e167f06384f6862d6229a1063882c9c634139a18ee6876b2534315a718d0c3134145a1dad1a50859ac14d62ca11c90890843e0e3ca18fd582c6a59430b210bc04d2863cc61f1b05238e60251430bcd0b894c2863b5a168305418bc86172617530b8949c8619160a8b0fe9820cc3f160b8b0eea835544a431f7d19604e486189a2e209490c20cc1095312184698269242431efd041a4f8863fa609f29710cf0843b5936218b58877dc1a1e0c709510c5ac43c3e1f5f06384f0864f8224209610c7e2c3fa60c8a9210c798c145a177105e682fc42e261e1115808211a4f83171b0f8d8326c18d6166b0eb585c1c14d61e470bd68798c145a171305c985a0c19060a5d1d60cb40410052ac18f8d85dc265831fbd064148b063e0e3cc18fd58b306163617709a60c5ac43cae09d706384a3062bf60bfb0fd5859ac13d6161b0f8d8784414c23a410b8887c443e612d418b5887ffc3bce0a1706384a5062bf60bfb0fd5859ac13d61f1b1320c784474831dad05f885dc2648308470b8948906106a0a55061a4b106175a099f042f875b2708317ad04ce83394103a0835068e87df41905278186268ee06185a15ac95c0c5ac41a9a0c9f06384f6063cc609ad049a82ff47303171305e685dc2630316b1062f855fc18e12e818b58857e4153e0c709d40c5ac43e3e08bf063848a062f5a163d0bee8207269030b35064a4920613c217809c40c5eac51030bc10bc04c2062f5a1e29049485e04103a27018ab5875ac3ff52b018fd5827aa6603173b1180c7eac2f562d018f7085e026a0316b10b4f82efc18e129018f3185ffc44021f7f047f82bfc3d3e17bf0f698574c2e2522018f3185ffc13a61dd30be982ffc3f3e30018f3f87bfc2e25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6b04b5857ec108e0ceb0b4d8351c150e17130bc88f7543fe120358ad6833ec2df61fab0b3585eac123617911b2a48f567ef21dc29eeac31545bca17609aeac79cc3ae61fd30519832ac3e563ed584f18bb5615a60ba29b6acaf6474a926d58af8828b46942166b048d85eec17f638849a6ac32842f0124d58f3185eac14d6156b0fd5859ac3ad60cfb0f8387fec2b5a1dad11408f5566942175305414d5563f5617ab16504e556145a34a094aac7eac3bd617ab0b358246c6cab31f90f984995610660aaa9d2ac598c7f2a3e2905d182b4c13c60cab0b5587f4c1866164b05258a2627f2b0b2b164c85caa6f2b17ff0fff88e54162d2b958411821f413c5239586268f65673422d95867d85bec3df61fab0b35825ac2f56091b05f58b2846fc126958bff87ffc538a0c210598834c4612a1f9f058b8e256738a2ca0944ac2cd4624930958bd68798c3ffe0c551ee28a4542f0608430fb687c5c594217ab0fd585aec3cf63d78948ac5b04422931159e50833ea422b3bc5165085eac10d60a6b0ab587eac18d6166b0eb585d6c19f61f070b7585e6c2db61f1b052387fec58c22be50f2785dc257cb23e5063785dc247cb32e50f4f85dc25bcb17ad0abe8214c19061683058e8879614ba081c9f72c2eb4199617cb0eb68288c19ca26589972c798c2b5a1dad0fe68dd9411ba0a830b4185d4c1726171317b2c77742e3d376596b28ad943b3e177095b2c8d942bee177091b2c5dc41a4e356496b2c247c2ee1356585d685eb43cc617710afc8281414be171f13c08227c166a08e10bf082f842fd235a5139282a643bfa0c03040e877a4183a1fcf0acc8292413521e730fe987e2c199638410eb64d6962f5a0a830b41877f43f7a081d1bbc87f3c6d4b1e050acc8292413521e7304b987f4c1066177306798e2962cd20b689452c566414920a7d04d48264c596209729392c5eb412ba1f289592c2eb42ffe09650f0a875b4159608330425828ac42413125991285b4c12860ba30f95828cc2d162a258ab287a52644b0bad0b318d9a410460a2304f1832ac2d561fd306198322c2d961e9504b2875b2778b1fff05f38785c1a2e3a189ee2c7ffc3d420ca105f38a782738b2b1905354a716175a1e630bff87ffc5bb215f905028349c2bee091f0f4f8767c173e1f9f052f8597c3fc60a1305f38793c18de16ef06268ee1411ba1ddd056e827742e3e1d6d0565820cc2be63845047087b842f820caf05ca826642b920b850f0c85eec3efa166b064382a0a708b17810bd587eac3b760cfb0ad6876b447322a849dc2c97e4410a36851b54876b471121fab0edd88e644212228098c2c76ec19f61d950bba876b26d0b36a90ad685e04550b17ab0ab587eac3ad6161b0edd87fec710b1f311140828341729208585d68e0143c2208e104f087b842cc2089f0657826642b920b8504a482aa43ce609730fe9820cc2ee609f30665833cc3c320819067e829a43ada1e05063e833a2700b09eb0ef582fac3f56166b04b5857ec123617bb0f7d88a043b5a0b9511cc820843e6125f98b8f8b5e43c6221f898fcc2b442f0121f98ee08daa42b5a17f5062a8e2243f5608eb04f585d6c2d761e7b0f8387a1c3c2233791bbc87d827ef3089d058e85a0a6ef317ad04be85a0c3e3a15e899bcc31543b863d798bb282bd25af308e114bc895e6185a397984f08baa252f317ad044f82cd46b721fab04f58586c19f61f070f0887cc43b5a16610f3a85b34517217810435831ac2dd615bb05bd8761c17c23169068687c8c3bfa165d05414d6e62f561d7b0ac38d8e43c2216610bc087b8451720caf0b66857243b5a16fb0b358f5a412360a910f984e2e63bfa081c945cc7b84195e09990ae482e1412921565049082aa43ce6097305b987f4c1066163304f982e2c3d161e1905aa87b54192936398bd6877ac17d617eb0b35825ac3ad6091b0f7d85a1c3e621dad0f3a85e042f820d0d0f91859742aba0a8295ecc5d0c3cca2aa90ec8821d25bb317ff14ec87bfc45822c6094ecc5ffc55b20bff130c823fa5db30b1b18f087eac3b763410956cc5eb43cc61fff17cc87e0c10861f6d05768204c15fe1f171d2c8253473c217710b8d87c6c18d6166b05bd829ac77320d0c92acc598c159616cb0419830cc175616ab11d48278a4cb317c9062e4e9662ee20b1b0b8d87eac18d60cfb060387c1c2e0e0abd0541898a44f02080297ccc7ffc733226190f0b4ee662f82178095ccc5bec49c20b9491ccc5dd42f293d998bdd88a0443d1359986418347415793999914c8d862533309430f514c6662cc60b4306a4824741352087d05e28278c10461ea2914cc2b4453c13c998eb585a1a59331fd304198312c3c96289984da82ed261331e7304b987f4c1066177306798f58276330bfb158cc59ac558133198b58825247ad209210f3085aa418e229199e14879ca623317ad054185a0c3bfa3e909b0ccffa44c330c4d1d0cc5dc43cc60b1b064d87eac3ad60cfb0f238e0662b5a1dad0516857342e253fe9866785fbc16de2ee9046e8777454521e3f0bb882c6c3e361fab0b35876ec14d621e985ca8fba617ca17809774c5dc416361f1b0fd5859ac13d6161b0edd829ac17f61e110bc687cc42cc20a910bc0898a42f8209af0ae48f5a43c7e228105ca4f5a612921565049085aa47d520d4094b4c20cc126531698bd68942475520c149734c292414d136699134899a62aca09210f4a4a9a614420ae50b4a489a62cc60c8b0b4587f4c14660cab0f958278c40d30ad30ed14fea62cd60bfa97d4c2a0c2d0627a98abe825f45753171319d4c27f4103923a98fc28794a7b5308fd0eb64b6a6129a22810afd8a30453531fab067d4c6a61a8221a984d48faa6569209329754c56b46d532489067d49aa63d660c709d54c757415052aa98b258792c3fa60833065585cac425124a985698d6c271531e630ffc820142cbe1e4f057c8dca6134a27298b9d8d1c411752b298be28768a66532b911ce448ca616361f1b0fd5859ac3f360a6b05fd8ae446e6121299d488f8a62da6) (ReplayFast.packedGroup 6 0x167b05bd823ec118e0d5b063d8291c3ff608551c81826947b0630e38be685c4a41c71f071aaa8a1825ec733a30fd585eac3ef62ca11b148333c42c60c870b43859ac3ad6091b0bf58df8242c728631f248918c1562091b0b35877ac117624810f088c5243be209a49231c7bc47d121e109431c249416f2179114a8859843ac21781047087b84485133a38bd68798c13d6161b054d8266c2eb6173b0b5d879ec180e16070f838251c60461e111b14859843ac21ef10ef882384199e1e2f055887cc43c0a159905248309416f223b11dd8890a410d60a6b0ab585fa418d6166b0eb58c2642db60d5b0ffd82aa43cd209c9054c85ff43bfa1713040e8c464163a1e7d04294c08e2d6216630f3183154184216a10f5082c8459420ccf0f1f8bed410d60a6b0ab5831ac2cd61d6b0b75856ec2cf60b7b047d8231c1ab60c7b052387fec10aa2a831c81826947b061d850b8987c4c5bca1e2f0f0285664149209a90f39825cc2ae61d730fe9820cc18660a330f5982fcc2c160ccb06558302c16161f2b1a808278c15a61fc5040489e0c12b21f59046c82a44148616f493c1c2eb410461f390f5185f2464a13d838bd68798c18aa15e30fa98251415060c8304b4834742d92177d0eb0827a2550716630f3185814130a16850b89878bc18a615990524826a43ce609730fe9820cc19560cf306058278c12860a7d0b6c8290419d139038b588598c184a092505bc87be412620d310bf7877746dfa1ff10b30875843c5e1e050acc8292413521e7304b98c2643fa608330bf482e142b921eb30b05832ac19e624291a80833a414120a7d0f9c8208c13c536fd8bd68798c2d9a08e11dbe85f342e26347517be8c5a417c20b0d0bfe8348c6b320a8297bec2ff419a61ff5049a4edf63cc61fcd1abe8578c1726251d04964d5f6175a17ad0f3185c4c18a6175305418320c1a3a1fbd0f1682074157e0be104ce82cd4512a17e915928bcf4192a26bd0fe9879cc10161d8b06aa833543daa0a4104a485aa413520bc5056287d642db21e3904a182d0c4ab21d6c935ec2eb42cc60ccb0655875b413c6094905a185b4c1a0a091d04c98772c186615aa979ec2eb419160a8b0b4587a2c3fa608330519858cc19960cab0ae587cac16e631990eb64f8f6647a239d041b8767c18fe2fad180e4c8f63cc608dd1cee82dc43ff2080504ab82e7c2ce22fad1dee85a843d422f650f274ef76715208a91aee826942e763dcd045d4d77616f21ef914e24e7763cc6315d046682b342bae0a7f0f3885f8c3b5a2fad067d82bec2df61efb1f5687eac18d6166b04b5824943df217ab0f2d857ec19d61f5b0f5d825ec130e17bb05f582a1c5942314d0f084c5763cc6385d17d68c7b4594217ab053587eac2cd60cfb0f83856b43b5a2c611eaa4e1762e221f11061b894b42eb2318d19ce87cc43d421ddd066b4ce76681a1e6291cecebb4723a17110f888224412e21571061b8320414ae0b7904588586c12361fab0b3582bac2fb60847045d85bec190e15ad0ed68ac743cc61eb904d28354c3f261712958ec798c11a616450b8982f841726251d8f1a8320a723b1e6317d68b7b4603a1ff9040285bbc16f209a50b9d822ec3f56166b0bd58246c59420cb1140ec33442f01301d98f68b2842f560a6b0fd5859ac19f61f070ad6876b458c2395496f6c798c119a0bef0ed682de47d5931ed9b148f6545dd93eed85f88ccb25ddb232d05bc87be45bb13aed85d6828e47cda1da505d285e942eae091f0baf87b7c5f5a206d061087a8459421e5f0bd587eac19f61f070ad6876b44f021fcd0b668557c166a27211a404f9b6779a252d17d6875bc3ede0c6f10368b28478db17ab05358d1b63f56166b067d856b472aa1dac9036cd8a47b2a399897d6c798c11f23ead0ad6833346d5a2bcd0b9d822ec3f56166b0bd58246c59421f9105584fab619f62cf50b7d4dab63cc6232d16ca832142b5a1dad05f882f34665a2ca10bd5829ac3f56166b0b9d87c1c148e09a516308234c2e25332d93e88dec2465b39c51650886d25a5b17130fc9826924a5b1e630b8887c44112209710ab8830dc18ae08f904588586c3c36091b0fd5831ac2cd6084705ed85bec2b5a1dad1d9a8798c3f261d930fec4ef362eb239cc95e6c798c3ff2080504d24f7363f56166b0bd58246c61e939cd8f318228c689a08cd056682c4c2bae0a7f0f3885f8c3b5a0cfb057d85bec3df61fab0635859ac12d617ab0f2d857ec19d61f5b0f5d825ec130e091b0bdd82fac150e2ca10f088b134629b2e4d10a6c8a047c9b3b9905ca4b93618aa178117da87d843dc21f7504b48dde43b852c4d84928c3d2689b2b8d0f4b857dc4b19284d8bd5829ac3f56166b067d87c6c4f1b1dad1dc6c77342ee12b8d94868c6344b1a0b9f0f278d6362d4238a892c6cf654712a362917ba4c6362e221f1104b8830dc19020a710ecb82be42d4231d105588586c3c36091b068d87eac18d6166b04b582bac2bf608470f1d822ec14b62b911b848e724134a0869044c82f82521b1e63045489ad443ea37f50b8887c4412e20cd7061b87a845b521f311a06c586c12361fab0b358211c2df60c871850856b26feb3f750f3187fe4100a0d2705cf8297c2e3e26951ee288214134a31f5924485cea43eb1e63050a883d43ff2080504ab89a54134a173b045d8b3d63f56166b0bd58246c594230f591d8832c241eb2b751fbace2545eeb2cc11f5a87eac124a3de095bac5eb43cc617110648830dc776a15cd1a3a87eac108e17130516856b415f61efb0635825ac3d76097b04c382a1c40e934758bd685aec3cf61f070f43881d65f6a23d5057a4bed62f5a0c551c0885d92776b17ad062a876b415f60c6b0f5d825ec19ea08f514dac5a742ec931b59aea8598a436b28890bb84fad62ee22889061289a524d6b0a710b388b6542b5a1dad0bf882f34566a1e63165085eac14d61fab0b3587c1c148e2c611d9ac28b42e252b358fff8f6541a2e2035051687734626925358ba185a343cca36d4989ac798c3b5a0cfb057d87bec3f56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3efb0f8e8f304500f1e630b0d85d6c2e761f071dfd87a1460f53bfb84d282fa42bd221fb16508284414d60c830b3585c641ab6096890fdc8a6419613efb966087eac2c36173b0f838220c2d061f7d045a82afc5af608030b83831ac2e361770907dc59ac148e171297bdcb2841561377b84cc857243d513b7b8f028566414922b2b04b08c2625af72e7b0f3987f4c7dca17ef05bc859142da2327a973dc5dc45f361f1a933dcc7e419613a7b84a4855941a81327b8f318269419621e851650891ee2e260a6b0b358291a60f7286b0b89481ee3ce609730fe9820cc19960cab0ae58f96a6777098d043b48eee128a17129eddceaac10ee0c891a8d834d4116a16b5055f878fc46362b2b0f178fcac19160a8b0b4587f4c10660a330f5987e2c19960cab0ae587cac4fb60811131d8ccec2e4a3e9a999dcd0ec3d0a16630f3185dc419361d6b0f2385c4c18a609e3171dc5b4c12860ba2931dc5dc43e360c9b0b35875ac17f61e471f2d4d0ee70763cc10bad4e0ee17d20c4904d482664135e3cc10b9d89e6a4fb716b10fb8875842d0a0c7105d68fa6c41b6375b0fbe8280c77161d6d138583394135e17fd0b318798c11c21f19041a877a4105a175b04f187eac3e263240906dc7fec3ad6156b1ecd4dd6e76b63d5b0f834ed6e7f363e5b04418b56c7ab71fab18ad4b56e2f5a355b84cd85d6c17d21f1d0b644c56e2f563d9a90adc59ac11753e5b85d685eb42cc61e630fde825f42afa081d0b898267418a61d6d04f18352412ca1f43048e4fe6e148e2f9b8b35829ac7b35279b8ef482c64134a289505bc85fba7b3709490bc0826a43dc2358a9ccdc7a542d2a09650672875b27d371e2506528a4041606084706238291c2c8e1fab0635859ac12d628950bad87f6c13b60b5b0bf7877a41ab20969068c85b441571231b85b9858cc3d163f2a9a8dcb06c3ee2321b06528a404108e0a470fd5859ac14d62ca11dd88f6c26437178d12894886e3dc216c91c284b06e5cd63895062a8b3043f5608eb04f585d6c2c761f070f088ab042cd60a6b04ed820ec17f60d591c3585dc42e36089b064d831ac12d61d6b0b8382d6c3c8e17810f7082f0413c21f6104b482afc7ed6228119b5878fa7ed717ad0f318dc242d0637790abe8aea266d717ad0f3182974103a0803144a8dde412a61f530bf7824942d712e6b966087eac3e0e2ac10b35829ac13b6083b05fd835647f56386b94808a1ae2ee2306b8f23875ac19353fab8bd682a0c19062281068e878fc103a095d0b2e85e0413c21dc1055f8a2542fde0b7904dc4faae14fa0c4504f14daae133231089355c5f0c13c53aab8ae88e32c46561e910b84858c411660ab30fe9828cc19961d7313954fcae1a6a16b51512878fa4e570bad10158f52a565715990524826a24657253315858f12c3c5e284b16e582eb42f5a202b0eb6826742ee20b1b0f8d8326c3f56166b0eb587c1c17f61e47040e8a40412fa0c829015c352413520bc5056282d0c1746172b04198302c132216d896e5c2eb453961d6d1d8c8ee2a5397270b04d78e62c3c7e1771058d87c6c19361fab0b35875ac3e0e0bfb0f2388a044f1538cb85d687dc43e1225330f178758456163d0b12c58a12c78963b8b1ea5c75b41292099104d485aa43b8a0ac50be4858c411660cb31325c7f4c10660bf30605825643eb13c4b8f39875cc3fa60a3304c88c54a50970ccb0b6587f4c186608b30ad98f14a4f17290118e94ee2e2f5a0c1d06a48207413521dfd1ac5c2664135d258b97f98c4ca7317248b0fe987acc6a02099111a982c24166a1631055f82acc3ffa0a3304d7875cc4e15248b8f398322c4e1609af0ffe82afc166a0ce50b4a49c2e13320bc90f544ac2e1a6a16b511a9878fa7a172e0b14808211c148e1fab0b35827ac14d628930f084b82e481631330f0885fac3ad61687064182a0c450225f30f1f4902e5fe63bf3054187c1c40171fab1ff9c5eac51252ff38ffd875ac2ad628929df9c8a043c7e25f306418321c2cd6176b1249497ce2f5a1fbd068e82074133a26f29f79c24742e5608330ae549bce46a60b35055f85784135e099904a48caca69e73133143982a0c2d061fbd0b108bdca7ee71e0517394bdce5ae62b731769826343c7d2b738bdd859ac3bd62d330f084b5ce6ca636730f08859843ac21e2f0f02856645ce70a4906744d9ce13d61deb0fd5859ac108e17bb1ce48bb4c157e1e3f059a88d4a50e717ad1140878fc1a422d330f08827ac2bd61fab063585eac3cb6159b0fad8bccc19060d1d0bc085b244a661e2f0b42827a475671ee104b44aace166a2a689959c26a4175a1e7304b987f4c10660ccb0ae5875b416860965048e4bcce2f5a0c03052e820743e3a3d331a9948cce168217809e99c5a1417d12d338eb08d4ce3c5e25338f0285664149224529899c57ec3f5609eb0f08875843c5e1e050acc829242c4224529e19c5eb43b760bbb0bdd87eec3f560c6b0b35875ac15d608470acd877ac2cb631d31ce4878443ac20be105e087ea4153a1ec898e9c798c623217fd0b894bb4e602217ac9b69c57ec3ff61fab0eb5876ec2ad63e4c9e69c5cf42df22f13054185a0c2f020bc1043487e6c14b61fab04b5857ec108e1f871ec848d4e132215650f4a8322c2d161fd305198c54e3d660ab31a8082c242c6136538479833cc3fa608330f59832cc78a7350105848d14e132216309229c26a43ce609730eb987f4c10660a330f5982fcc18160ab31a808264416121f5904188794412b139938b31878142b320a4904d4879cc12e61fd3041982fcc19560c0b04ac8278c128608d89249c5b04174138938f9085e02512716c10bc04c24e2ca220938584828c27e2717210bc04bc4e2f560a6b0ab587eac2cd61d6b05c38291c3ff625489a89cfa245511251397b1857c417e217f110718b04c3c22295504f54984e2f5a0a8306418334c1a3a0d23040e4b04e3cc60c55061085a843d420b2116508333c3c7e17ab0435829ac2ad61fab0635859ac3ad60a9b04cd85d6c2e760c070b0385bac2b76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98d1edb859da703f0b9105584a07e2f5a0ab5061e87844103a0bf105fd859ac148e29010fc6876b27bdf0a151af74b7be2d0a1ec89af7c5eb42ffe08a3045e8267414ba165d0f2e893bc14f2087904bc823bc103e167705c885b442e6124ef8bff8c5bc2cee36090f9a8313415620cb10f78827c417221ec9187a877043bd20a6b15eb859ac16322fd098b7c5ffc18aa15d10bb28bebc1a6a0b3504df827842f02086b0535831ac2cd6167b063d8215440df0c2d049a4febe1386085297d7c2eb47e5e24af0eb682594435e1e110f9a8dd3c11920c851d678c93c4e5e09a490d7c5ffc3de21d6105f882cbc455e0a430ec685bd2455f0ba30b698c2ba595f3e2906a18c2ba495f0ccb1c57c7f4c191625369857c598c62623ed49f97c7cac1466168b129b49cbe3cc61e111ba78b0bc785e1e451b1787fc43bb21ed90429826e42e261fdb06358311a6c5f0cad05968d284161a166b0bbd488be3db21ff09e17cef3c7ded2c2f8f3187b84128a17810535859ac148e34a10b8987fc43bb208529de7c798c1a760b3b0635859ac188e177b136785cb411a60b2d068685c4c3fe21d75042949b3e3b1a0b0c9d67c77042f02086b0535831ac2cd616eb050d85b6c1ab60be104e8879a42c8a0a989ba7c7b242d0a1de91d27877042f02086b0f35831ac12d616eb050d87f6c2bb60be104e883564163216b89d27ce13c134a324f948087cb4155a0c47063582dec1619384f858c825a412b60d5b0635859ac3fb60d3b04ed8fbdc671f0d5904dc48e3e2f5a17ff0bb885c6c3e36089b064d831ac2cd6096b0eb587f6c1a760b7b0463829ac13b60bfb05ad8791c103a2901061e829742cba1e5d059f8cbdc55ee167704bc8f43c2f01230f8411889a27a1f1e630bff898a43b8209e104b4826fc166a2df70f088ffdc501e08251f7b879141372171304ec8214c195a0b2d05864a03e3cc609a5054288fda7fef1e6306ac87b2413721de91f7b87a1447ef171305168334a5bef0c550fb08232415d20d5904d2826e47def17ff06a28207c18a63af79c9b894da55ef0c4d187a4cbde2ffe1f0d04c6899ec2ced34f78f3187f743e7a2b910efd82fec3ff60c6b0b35875ac3fb60d3b05bd823ec2e0e1f1b06ad8291c2ad6290115e68a9dc2ee208cd066685efc3d6a09ac953bc79c468ee16851363898da58ef0b1904b44d1de6e6e1e11069a822d43d6a177f067f85a7c177e1e3f16db87c34131a08771edbc5e4415612db794db821dc3d9239b785c88b442536f09790bc08798c3b821ee10f6483214134a31491e5b82d4c526d3cb78f3185c4c1a8a1f13179b82f0c13721ed90be687fc25e6f2269129b4dcde3be2178104d28d4dc3cc61f53124087b841005353784088320a4a6f1e2115124e4de50ae1662949bc5f043b82170d0586831d410a21ff0931bc75843bd13a378be087d72546f1f071a1b8321a446f17910b984f0de51020ba8961bc316c4a6134378fd58d75a486f1fd313544e0de2cc608b30b5987f4c2c660ccb0655822ac772d3bd785e08af5e2f020be10435831ac2dd52dd7992b8d4026baf166b062d821a42f5a17ab0afd85e041a52081c9b6bc2214119209a50b9d822ec3f56166b0bd58316c7e260c689c6bc771419d128d7866585b2c3fa60c33047987dcc4eaf09611dabc33a411d21e990b3448d5e3f8217809eabc34845aaf178d043b4d55e2b321e4904d44e55e199622570fe9822ca42af0b6f063c8e15a5caf16b106908c95c18e21e5110494c95e2e123b30912bca12c2e121e910b184d15e156224578bc885dc270af3dbb05b74a15e1916168b0fe9828cc19960cab0f958ee5e472e09e295cbc5664672f164904d448e5e175a16d30ed182e8c144631909ccbc5eb418aa087b053d857ec10aa0935134bc5f9410393a979650823e43c2228890ef585dc42cd60b91048d82ac2512f09a510ad8c91a412f371704fc4fc5e2ee231150ad64dc5e11f22694938bcf3042e753b17859a82792562f206704c6821dc16f217ef1f0b8758410222694948bc332c3fa61e32908bc57247ad13e178bd68a99c76ce28e716508d79c3f561e5b183387d6c18d615eb044387844110608b50fbe85ff413fa0abf04d782074133215c9060e8e39c3d5135e78bd6827ac2eb61f070f0882fa4110608b5062487df42ffa09fd055f826bc103a0999060e826a471cf22511f724a39e2f560a6b0fd5859ac2eb61f0706ad8bc9a76cf17ad11b38959c2f552367965085eb472ce2cc112b3c7eac6ab539678bc88e99c3f561e5b183387d6c18d61e1b1df04e99e2c363be09533c57ec17f61ffb0fd5859ac3ad6175b06ad855ac60cf36070ef44819e3c463ca70fd58266c2eb61f0705c38da9c17f6166b0f8d8356c76c21de905f4825a42ffa0883051e85b226d4f17ad1b488220c2f4609fd056182072794f0b1b0f2d857ec6d223b611b93859ac11b60c871793cd71c3bd137278bd68766c2f0e17a305618207413fa08830443831ac2ee21f5b0b648f4ca424f2847152387dc43ac2168515638b09a544f08db045d877a4748e09a49613c5eb4131a08770bc88981c7a661de91ce38b2842f560a6b1aa387eac2cd61f1d0f838356c6b8f08830bfe825a2738f0ab10b0d8246c3f56166b0f2d822ec4d8f0969058c82692558f097d04c6821dc4a261791045a8981c6a8e2ca105588586c3c36091b0fd5831ac2cd60aeb0f2d8566c1176221b13304d51e2f560a6b0fd5859ac1336173b06ad85b24134a09e91d23c251412d12a4796238ceea648f0bfb0bc38da4418c52c479e608586c712a21fa9c23c81ec5cf528478f318263410ee28871ec38b3043f56099b0b648a01c2afa307a9ec3c798c3ac216850bc88aa1c59420ab10b0d8786c3f560c6b042385a6c710d2a878f3185eac14d61fab0b3582a6c148e3887987187fc2510f17ad0f3182db4183a097d1603875842d0a17911303877a47c0e1fab0b0d82a6c15621ff1165085f3448f53e078bd58796c6c0f3ab30bc04981e2eb61f5b0fd5831ac2f561e1b17bd4b01e2f5a) (ReplayFast.packedGroup 6 0x95d05d487e6c10b60a5b0fd5831ac12d617ab057582c6c3cb61d7b042387d6c3c0e0d1b14809f0445a02096905d785dc43ee2081105f087704a2227d110b0285a14165e1e9906745f4462ffe0c5504f482cbc16fa1e990674833143c0a08ef175f924462cee71118626832c2a2230bad047982bcc2de61ef30fe9830cc1466163306658772c1196178b0eb685594123a0cd506a18590c13997c118b308b40412d217ff0bb882584165e168504f45e046d02263e1127f5a0462ffe63e133f087bfcc02317d3163087c1c190e1fab0b3585eac18b63c36b3f0c5eb42ffe5ae12cf0820745722099d0b3f97382c7c31ffb20f0875ac2ad624813630537862ffe1e7f1d1f85f4c2bf629a93930567862f5a41e1040e82574175223010fcd507863ff61d6b0ab58b402ddc315fb05fd87eac2cd60cfb05238a40452815ae1b9709ab863f564ae18bd589202e5c317ad0fcd82ea412ba2ab1040e573862f5a17ff062a9b184747e081d15c8859743cba095d0eff87a3c2f3e1f9f0eef85bfc137e0ba91b1482cd43f36085b062d859dc3f560c6b0b35825e42f560b1b0ebd8211c3c0e1deb0bb88a4043c2223b10ef8875847abe0b2f05be8bafc11dd51618f4c87862c2c34261333097982fcc3164305d1579862f5a17ff040e8ae44187a0b3eb330c57ec3ff61fab0eb587e6c2ad63c36b930c798c119a0ccd04d6509862ffe1eff0f9e834fad8c315fb0efd87eac18d61f9b0b7582ea4b0c30bc105f05a1862ffe1eb5055a82cfaa0c316b10b3187acc19561dab06388278c2f86082d047e9dc828f4317ad0f318315418921da91eff82ef43f7a7d41068187cf457223c710481857ec3bf61ffb0f0887eac18d61d6b0b3085ba411c208eb0b0d8266c2e7616bb0f3d833ec2c0e1f07069d855ac2f022fb50f6487d84579a177d05a0827843dc20c851cdb879c43ee21ef105f88578c3e26159304d2835143b0a0a3920e09908496426bc10f1f5dc8615a61e52ab90c23cc16560ce90f628768ab6430ccb0eb29cd02964347c1219087c343b5a33baa190d0084af820bad0b3182cd49c42712129108260c2b061e771f97825e42b4571218b588598c169a1f4d0bdb87d5494420b8aa710c5ac42cc61df90bfc85f3c2d6e08e906799288610660a8b129b54886ef8216f50ec6878bc10ee09af0f4c825e4e5822f36b210c2eb42cc609bd0ede824bc2b5e1e990b0c8b0442ed14021866f8557c51c20b350fe699b02ef8367c12be0daf04157d67c1859a9ef028f836bc10ed35ef0697821dd735e0c763452814bc1aee0825e410ee28e10fe687bd4e9815dc185d6856d42dea1d8d0f7a878bc10ee09af0f4c892bc5e6e1d6d33a082594de8141c185d6856243b121f7705bb87a6475921768b360c2eb43b4a0ba50bd287c5458420bd4b960c2eb42cc61f9d0ace85f0c3c3209e3132a857cae98316b104e285714198a0979065b833a411e61fd30b9987acc3f661f512fa0c242418e16f418fe993d063b16174b2ba0c273419a967418639827cc125608290f0c82bf42c45734185d6875b46c7e0d431f795f5062ffe1dff0f4785e7c3f3e1ddf0b3f879fc2dfe08ff25009f404167e17ff34809cc04137e0b350bd68798c2ffe0c5504519ee043f56173b06038581c117a1d7d05be826742cba15e30bc982324134a08ef053c9de042ee226290b8d87c6c57ae0c6b0b35877043fb60d3b04ed93e06671e0d44bbc0c5ffc7abe167706268f61af70317ad0bff85eac163617db049d857ec103a099d0b2e879749902081124c0823bc14f26b010b3b9300455ed49818bff8315411920b7d0bc08781c1a0e1dc10f70831ac12d617710f0d87cec3d360c85157b826942cee09791f7b879141372362f111753206175a17ff062a8d8a42cee097935808232416fa1e070483831ac2cd63f2f125785dc42bd609bb0abd875b43c22176504b2886bad60317ff1eaf823bae6031f3504f08922418aa4500be80c5eb418aa0ab5061e820742bf61fab2280c27ac2c0e68010f085a4062f5a17ff0f869d804167e0ab5061e820742bf629a914a05d8062ffe098d2400859dc6c122fff04089700294030c5514808774c108e1d7d0fd58581ab8031771160f930063c36091b0635859ac2d36159b045d8e37ad00316e905be5200616361f1b0fd5859ac8003161b05358cbda5fff0c55046487e4416fa0ab10f03831ac3c353dff994f87eac2f560b1b0f2d87b6c2fb6093b043d829ec3af615fb04238a404747e30ff127f4f3fe10461e211c9b87a5249ff17ff0fbf8ae4411fd30ff8bd685ffc447e08c90bc085f0413c21dc1199f877fc3d1e179f0fcf8777c2cfe16ff0f7f82cbc137e1771040e83214133a0c3d0b2e82cfc166a2bbf0f8682634583e16770f0d8d82417221dcd0635820442d361ff095dfc5ffc5b7e167704bc8bafa5b7f3609157b82e4410221e1b063585a6c3b9a1ff0975fc2eb43cc60c551f97892bc3ada0965136788abc145a0a430b898763410a21dcd042982d1c2cd609bb0abd85d942de9333f8bd68798c57221eb50bde8344c19060a871430825ac3df62e3f8ec6876b26c7f0bad1657875b2747f17ff053f8ae443cfd223f8bd685ffc18aa2b9f15c8820743bfe1e8f0bcf87e7c3bbe167f0f3f85bfc11de099d061e829742cba1e5d06ac82154167e0a7917af8263465ee16770f0d8246c6c120c6b0b3585a6c2b3608bb04088e37e2ee23b9f0ee685e44104a1ff097afc5dc42ffe3a5f0b3b8f57c137e1f3510374f57e175a1663059a8fcbc495e1d6d05a182e8c15a616d304f18e2bc19553a5f9b048204455ee1e1b048d831ac2cd6159b045d8ee7c104a17810f648d2c43dc22a2706a24ee7e5bde09a495cfc5eb43cc617ff0bde8244c1a261eff0f5a8320c110e16870635875ac2b3617eb0f088ed843d91329f8bff823ac13d6161b054d8266c2eb6173b0b5d879ec19f60c070f838251c5a3e1eff0fbf85f4c3d6a2c60968fc5ffc69ee1dff0f4785e7c3f3e1ddf0b3f879fc2dfe08ff11c78a07c167e3def0f868b07e2ffe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b29a99498ca4b7921d5ea994d6f242c1d63298fff98f24da525bc9060b5b4a62ffe53c92de4876fc197e089f055f826fc155e504934449b224f7920bb733e4876348c520b4133149fe2417c16629a01482f828c530bad0ab2825842c9209a90f39825cc3ae60b730fe9820cc146616330b85824cc3e561e8b06a09b5c42d22099104f293e242f3a20d0a014c2bac2dd61fab0635827ac19f6171b132059f262d62788925d85ef26189a391cade4c2cd4aa122a24a5e4c5b0457ad73c98b9d82692a79317ff36e458f262ffe17e93ce49eb24db930bd70b1b82cdc2dae498930648325af3931fff0f0b8305c93121f6728248579c2c8a16d104d2822ec2cd6176b048d9c4448d9316c10ed05eb262ffe1ee135a48c7d4579a09a5064c85914e0920b3524c4961248e9240c93c6494124103d78c98f319e1243bc61f1330648c8942fdd60c9862688e7281931e6305438e9c412d608cd066685efc3df609aca3a4c92242c0d7b49865f8227c2ee16b49b9a490d24e0917349859a92624ba9243498b229012413495d498f3196124594217ab0535879ac3f56166b04b58266c3bb6173b0b0387c1c148e15db15e682694193209453a248778c17c61f1305ac9b12419061fbd0f3e964246d4a0ac90bec9aa22d89317ff19128207ae8931e630bff9e12417fe3000bc24cb184d0915849a82482adad09317ad062a8ad82e0931def2824d4424572d6049a944832da8093200b0b9d5fe262dd60c6b04358a24a9f1316b134449b22418e20b090b188559412c216490ac8826a43ce6097318da87f4c1066098b05c587d2c3c561f9504e68230c18fa08d4a4c4c2cd4b261718985d68acac73261e730eb98c6d415a61fd3051982d0c19961f2b0eb685f0c3b456a8984b787ebc166a3224a944c30bca9e20bcea144c320c14ba1682ae44c261413496c898f59856cc3fa60c330f3985b2c8761788985848254414616889845982acc3fa60a330665875cc87617f098f3e9c1c42d056f098b94826e29e1309c10f60826e2ae130b35129b8322c2d161e8b0fe9828cc2c661eb3066582acc16e62e5721d88287c2c8a17aeaa84c7a2c2c92163305b9826a2b21317ad0f3183154462171099bbd944262cc61e730eb987f4c14660ccb065587cac472e660984f18208c40d17a098bff87ffc520217d3052382c5c2cee166b05358b282b81308a10bc05b02616f21ef9047c82be44d2964098419832ca88131fab05b55e0263ff639c8ac04cfc4c4e022b90a404c332c3ad970098bd587eac3e0e2c6117895ffc63af21f790fd75bfc62cc647f1275885b4c19260ba2a3f8c2eb42cc60c7d053e894dcf1622268a9f8c5ffca9e2081ea1f8c5ffc3ffe75f1058b85cd4182d75f18bff87ad43e6a09bea2f8c5ffc3ffe0ae70f5a87b3a93e317ff0fff859fc3d6a0a16a0f8c5ffc3ffe0d21129b8322c2d161e8b0fe9828cc2c660b330fc58332c18560ab305b990ec49b620ae105ea87f5419ca1efcaa78c2cd4996164f1b9d8831c289e30b352fd85e3c655921eb2ac78c5acc706e163305698208c11561da2a078c5ffc3ffe0b17057393dc6e6e27590bbb8cab243b4557718ab2825841322174906189adc61a82296906595cdc619f659710f7d58dc614661d72a1b8c564412c2164918d45b5c612421565054a5d5c63fca1780aab8c5eb415060c83068e90e42b2e31fab04b5857ec108e0a871994585c67f520a46a0b8c7eacfce30cfb3ac8579c618aa17810bd587eac11d6173b3f5887d82f4e30d211bbd9a9c63ce61d730fe9828cc3d660ab3172b5f1c618d2086906648c20298e30847052387eac2cd61f9b05358dcc2b0e309a50fd585cea90e30c4d0b3b5c1c62f5a0b1d068e8214a80e347a12898900c2bf6316b10690859e44a6e0c8b0b4587f4c14661eb3055992ec664ae0c70b9d8c7ee464ad53b1867d8c2c42df543b185d689c2c133261b0b6d8c77142c614db1857282f543e8217410f549e6c63b8a0a30acd8c269417b60c6b0f9d5c6c6726e23971187586c613520b490eb65fac6110a09a4af58cf3042c356eb184908c8929d630bad0b3185ffc4a6e0c8b054585a2c3fa608330519832ac10561f2b04f1859f4143a2ed4a658d92c45e6e15651e7f592c62cc609631d7b5e2c619161fd30665832ac4d561d6ca858c586c12361fab0b35857ec190e2b9104415dcc63cc60a29043487e6c18b61fab0b3587b6c2fb60847045d82ae42e2609a50542835629a6317ad0f318254c2aba0802a298c59ac586d7931924487c1ab2631649129b8b0a413517131846182e8aa26317ff0eff87a3c2f3e1f9f0eef859fc3cfe1eff047f96b84137e4231050a9ed44e6a2082504519f0c2846363912f305f0c6175a17ad0bff82854166a45d11b1496784c7221677040e82674b9c2161d1257875b280630bad0bff9e644131267910eff85e7c3f3e1ddf0b3f879fc2dfe1eff047f929441a6a0ab50f9a9a184137e7b5139a882094114645d18bd68798c18aa66510fd585eac15d60b1b0f2d87b6c2fb6093b0afd8211c2ee2081d0b2e825741752085b062d8296c18d6166b04b585a6c3eb61e0706a38346c5a02096905f0820443b8209e905be9dd4413721e4506ac8d2842e261ff10aec8214aeea317ff040f821e47dee4910bda8ca40417a608470fd599942e6a308a30bd685ffccca21fab0bd582c6c2bf61771040e8267412ba0ba9062d8296c2cd6096b045d8346c134a0c8504f88b44411de1677053c8f57acca317ad0fcd8301c1752095d045e529462ffe36290b3b96b84137e0bad0bd685ffcc7225e61040e82cd4133a095d05d487e6c18b61fab0b3582c6c3bd617710f0887584165e24af0fa4875b2cf234b912ac851e46d5c21f06bdc8c5efc3d6a4de0b5c8d4e4497231f7f0f5a98042a7232b9131c8d0784d8c143918f31831542f26177cb6c8c25ac3df675918ec6856b2ab232b912cf096b84d8c17991b0b082854f0220d35333085eb42ffe3a3f127f87cd43d6a1dff0f4785e7c3f3e1ddf0b3f85bfc3dfe081d04ce859743cba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d970b6787b3c3c9e08cf22f885d3c3e9e1f8f0b278565c159e09cf0be982cd412c215652a428337419ca3f2f129b91fc478a20c8b0fe9832ac833217c304f18224cc151548585d68598c3cc64a052c829e4143f7a0a7d063e91fc43ada08dd066585b2c2d061fd3061987c1c110e1e330b5587eac18d60d4104f182c6c108e0d4704c88314c2e260c4f0bb882f34130a3faebc82d1fe4920959058b489adc464ad490585d6918143ada1edd1f97894dc455e0a8b0b21820cc17161f4b2ba051816199628d70fe985c149e814a058b5882eb43c821f492102c75b4199616cb0fe9830cc116615b3192b910162c620b090638560163bba68058acc9bae2900b16b10b31826cc19e60b8b0bb4855942ff20cd505a6831c2aff308bf059a9c4828ff30bad2efc87b743ada0ccb146b87f4c2d8a08b33efcc56442c615df992579cd02dbf342890bd6537e673421e63067d82bec2df61efb04fd87eac18d6166b04b5875ac2f561edb0bed857ec108e0ceb0b4d8566c17b61e0706a38316c150e0abb267c85a14134a1e450b8982f345bc94cf9aa7c87b446d5154f98bd69bde4103a48f935f483564a1f148f985e682614fe1150f98f3185c4cf0921f53059187ae2def317ad062a82db42e46657904dc856e41ab2082535f482f34b2f22b911b9885ea47e261ed926bcc5d843fe175798616857f4732d65798bd68257416ba0a82acbcc3214d7d2497985648214413860c38b0bcc798c2b5a1dad05168a282dcf3089106488320419ae6bb905d687e34c8f2099d0ef285c8c3ada0d0d063e875ec19d21fab0b0287814ff720c56b23cd21a483320c5705e199ee4104a7fb90fd582e6c2fb66f08bfdcc5eb413361ddb05ec87f643d3a0ac8b3dcc7ae41076166b0f7582f82d7730bad0bf4941a42cd20b45058285c1486b250610eb6536e63c221f8d1d20556e62d620c710584858c4128215910baa82d5414fa09ccb0dcc2acc14661d7319cb57ae63f1a2ed2b75cc28542d620bad381c82b54817217010f8083444162217b10fd885f5c3c6e0c31045982acc2d661fd30519858cc19961d730b45822ac3d5235570eb687e74d6b140b98b0085ac4175a5439371c826243b1209f70f07878042cda09a90f39825cc3ae60b730fe9820cc146616330f5985c2c19e60ab30f459f8e418e2788904f285a54152a1e5504aa85da2fc7315610582875a2dc7316b105d68598cf87209610b24826a412e60833067985da43ad21ebd0efc93562f87316b105d68598c2ff21dbd26ac550e6175a166304c18560c2c9209a912a8875cae0730bad0b319df64130615830adf82cd49fb33f2f0ad15df6699b27dd929ec82dcc2c661e8b39ec82cd44cd173d985079f362a7b30bad0f548562485b17dd98b5882eb43b4a0ba50bd28587c16be155f054a82cd419160a8b0b4587f4c10660a330f5987e2c17160ab3356c831c42ac2170905aa82bc42c616ad98b5882c2414620a090f0482f5285b35bc93e6cc7c7c2d7e08bf32b4533662d620bad0b8087c041a220b110beb82b5c18620b35045982acc3fa60a330665875cc2d161ea91aab85a5410ba1d6cbdacc30049ab15b59847285a52d6b341990ed1832ac2da61fd33e4c50d6618fa1e491aab89b242ed14d5985d69a064e2326419040085594124209610b2482a5413521e7304b9875cc3fa60833051987acc13e6170b04c5832ac3b56093305c587d2c2b961e2b055987cac1a8264592ccc92664189a17b6b22cc5ac4175a166321b885a441322579905a687d3416c608d5063e875b41186179d0ad155e662d620bad0b3187e54bd320c7104f282c2410ba1d9d0bce828c414121e090b048786461321ec50b829e6663ca609e2acccc2eb4e53249998fca97a64a33309e530ccc5e748333166312548768abd3316b105d68598c2dca5e190eb6831f4123a08d5057892a66152609ccb94cc5ffc3ffe0d0f0faf9bfa2f9330bad0f39858ac16562b2b1aab87aa43ada085d0fce82a542b461e65046154266189a3e3cb04cc7ffc3f6e1f370adb829dc3ece0c9705db9efa48e336ae1067d5ec66189a0c96ad8cc5eb42ffe0c91061b858dc15ea081d058e8e722ba330c6f15e6855e42ddd751984cb82fdc161e0c2d1f8b5e4662ffe1fff0f3f8f8f42c2d71198f45858cc16e65818a08cc2c242e120c70af0cc2eb4124209610b2482a54135216e50f39825cc3ada1fd30419831f41316093305c58572c123a1f9506a0876d411a96419866587f4c3ce6581984908ce5ad03309212de45206618aa08eb04f58586c19f61e111bd887d82dfd3167f050b88e742f6d57e9944485dc46a2625b0bdf4c56b4145a71e8b5f4c798c19f60afb0f7d827ec3f560c6b04b5875ac163608470f0382a1c157617710b899e124190a2e90b8f4c798c2b5a1dad0ae6936a448415ee98eb68350c17454ee98bff87ffc3c5e16e7205482cbaf5d316b105d685ffc3ffe7fa932b4820bc2eee0a270f1785b9c165e1f2f061785a242cb217d3059a899a41916168b0f4587f4c146616330f59831cc3f160ccb055982dcc876240a9172b913c416120a310b18859443c120a090f2085aa41852085d2ab4c2e74106965698bff87ffc2b325bc90f5385b5c2c1e1d5f0edf832fc113e0abf0f5f8305c137e16890b2c85f4ceb525ba92ad48798c90d2096f064282a14f6920b1b064d87eac3ad616070f838791cf09217130ba99f9c290d37b290b315c1a63f3a1d6ca834c25842c92309904d45fea6ef5215992de490fc4157d77a98bff87ffc3c5e16e70f5a82cbab7530bb728249ef22975336a939d4c56b43b5a0a2d0f31877342b9a7b4926d4cc1ac2e2575a98530916a2ab536a7115cb596a612462896a2d4c5ac42cc617ff0fff9fca4105e17770f1785b9c165e1f2f061782cd4815244f1129b8fcbcdfe21eb1058482a2c2d161e8b0419828cc2c660b8b0fa582acc16e616310ab2879041482159104d483354178a09cd3054c2a4c174540a9b064832dafe531599359496f242cc670492824855e412de7b299cc98258ce311) (ReplayFast.packedGroup 6 0x1ebf060b8583c3abe09bf0be990bd43ef2174904b750bd68aea1e3d2c0495642d9eb17ff0fff9a15482ea0d35059a879543d4e1dbf055f85b5c3d7e0c170b078757c137e17d32dba915d411ba1e3d2c0491e84ab215b758ebc87de43bde096f2c8295dc413221e5106a09a9d475014d7585d68598c1306158327ec515d62d061f07064387eac2cd617ab062d8fc4c4a6141758ab29641494e95e75a3d099e42dceb1f0706439d9d63f56166b0bd5857ec18b63f131c585a9d678521e32a53ac5ac4175a1663243a97ad4169a1f4d05aa8762c17161fd304198332c15161d6d066e894da90eb0bad0b3185ffc3ffe1e8304c18560c17061567069b82e3c107e15ff0eff833fc2e2e4fd90be987ad411ba16830f838321c3f56166b0bd5857ec18b63f131c5887de419de1e0504c8823641a820a0b0519834cabd6b0bad0b3192ad43fa60ccb0655875b413c60cdd0be18bcda956b16b105d68598c3c6608b306458762c2e960d41129b822541522159104c88237419ba1f6504e6875b416aa0acb0b65820cc18660a730af982eac2b66158b0b55831c43f2a09e3058487b5413aa16d506298291415a61e53051882f0c10460a513ff8820a4a2c217ff3eea9bb54649e5a352b1a87ad42c6e098f05ef9cf52ac6b1fff0bb38339c3fce5234ad1ac5ffc3ffe0ac70f5a8599aa46b1fff39ea87ad417ce1617068b87c5c3dce15e70514859142b7277310bed87f6c10761fab0635859ac16d608eb054d87e6c2e76086b0b8d877ec188e0b3b0ad0971542ee173d58bff87ffc17fe1f9f326a5f7563ffe0ba705eb87c3c15be1e1704d785fbc145216450adc85f6c3fb61fab063587e6c10d63f1304345bb562ffe52d50f128a4042fa60c4705d78207c18d60a290fed856e2a5ab17ff0fff97d5417fe16670b1b8263c3f3e0bdf326ac79fc3dfe0b1705d78207c145216450adc9dcc43fb624111f8957d562d061f0704438321c150e1fab0635859ac12d617ab058d85f6c12761d7b0afd8211c19d6169b062d832ec3df65d1939309e954ccaa4e5528aa82984d4a951558bd68798c188617af050f859143d714e558bd682e242f1217a8b32ac5eb414ca5a54bd2ac3244b4ab1d8d06865a9562ee217812e2a87fbc3b5e0b290b22856e2b8ab1e63062a85c4c179a09850ff8826942ec23f1319a45a1562d620bad0b3185ffc3ffe1df90bfc82c9c3cae1df70f0f85a7c2b3e179f042f8317c3bce1f1f0f5a85f4c166a15653b4a8237419ba16830eb687c1c190e0ccb0fd5859ac3fa617ab0afd8316c3c663f1306a08e2c413221f7904375da563d2a3f2f0545820cc12660cf30f15835043ad2159104c882f14e2617c958b5882eb42cc65ca52f8a877e42ff2099f042f87c7c11d20b350479938843fa61edd066e92022be2b0bad0b319da94b22a15bd0ede85b8c2d7e0b35228a823cc19e616f30f7987f4c10660a330b1987acc196608cb0bc5956e28a2b08e9056285da2b22b16b105d68598c2aca65652b0a82d343e9a097f2bfc823543dba70c4ab0ac598c2ffe1fff24f2967943d061567069b82e3c14be083f0ebf857fc2ac61dff067f85c5c2b7e17d30f5a82cd48fca73e50459832cc2d661fd30419858cc2ee60cf304558ed5c3d8a7ea4a3f2c2c242f8a1dc53f528a944900973e58b58828c42c62159104c8833bc3ef24f410fe987acc18e21e5136d28307ab3cb0bad198898b9293cb16b1066585b2c3fa60c330f19823cc3b16174b0ad987dcc2b160d4106388ed5c2b220b0939b285c14ae8162e5bbb287f4c116608f3064582cac152a1e95059a963942d8a38d6ac72c28c4d8ca3a8104d9876cc106616330f8587aac13ca09f520cc5dd962d621eb30bb98262cb6420c7105849e414e6cb0b35363287e5419660833067982e2c3e963b572e3282352cacb16b105d6829b419ba57f92cd287f4c3d66177304c5832ac18e20b09223282cd43f2a6c650659820cc12660cf305c587d2c1a823b57046a85644b8cb170504e65b1962c620a3104c887944ffe25fa4a232c598c4a6e3f2f054590664106617c306798278c2e0a3b56afd2c5ffc3ffe0d35059a87a9c3b7e0abf044f832fc2dae1ebf060b8583c3abe09bf0ef785f4cdb4b1d8d26fc85dc43e36307122d2c59ac14d63f12acd2c2eb419160b2b054a85e74ae420bc50ed15fa96175a166304c18560c134576a585d68598c160a62a50674823a43d321dbd0b34960942ee562a58679820cc19663256ae52c5ac4175a1663062492f14136215b1058285c24d04a6f250ade85afc166a1565192b90b142ea96f2585d68598c2ffe1fff25028260c2b061dff067f85c5c2b7e6bc50be987ad4166a1fd327ec85dcc13e608dd0ab2879042e9232570677832cc156616b30fbc820cc146616330bd9833cc1716168b045585bc42eaa089504d185b343daa09d5046282f143ed21d8d0b34876b43c3216fb04e4859ac18b617a8ac12c7f4cd789682585d6831b414da0cdd35e287f4c19561565192b82acc2d660a330b1985a2c11566199054a5af1611663256a5e2dc5142d6216633ce2877e42ff21e410fa48b10419961fd30459823ccef0979c585d68598cf98a15bd0b718758c2d7e0b35236287f4c3b16174b0baa87d543cca09cca362c5ac43d660c710ab287904161217550b1890b16c8120b8abe62c5ac4175a1663306282d343e9a097f045f95fe4166a1edd0faa9c3163ada22290ec5583162d620bad0b3192814130615830ec18558c2b7e0b3522a287f4c3d660c710ab287904161216310659820cc17161e4b0fa5833543f6a09cca2a2c22cc165609a30be2925163c821630b8a2c2eb418da0a6d2a2287c7c117e5785066e855943c820a950bce9b1143fa61eb306558ea0483320b090455858c42c6616b2b622c22cc16562b290b18551162d621663059a99e143bf217f9066e894dc1516168b0f20820cc14660cf305599de16db621f68abc2dae142d6167858b5883374aff2253735c2c322c2d161e410fe9828cc3d660ab32202576162cc617ff06678209c2b9e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6d0518856745651423d846e87774889a1f4f05659b9d410660a83042587df43ba9583d8f319f074185a737105fe8fc4c135a0a6b05c9883eadfbb0ccb0b6587f4c186608b30ad99feb4ae595bdd9cab91132d7bb699d226e830849dba61dd0b908fc4cdcea086b0535855ac15060c6b0b35875ac2dd60a470ffd8e724a3bb31d305f0587762d82178105d0910242f556edd8f839afb29dbb0bb9336e87d3cdeb966dd8b5887de4ffe2176f0ab78215c3c4e098d22269e3b4199616cb0f2887f4c186608b30ad9993c289bb16b12e0e9cd748eba0bb937ae87de4ffe2176f042b8789cfa396f5d8b588565c159e1fc7318e8313a8ebb745d3d768565c159e535d06275cd762ad27e9ca9aec7e3ca3da1e1121f68758411c20a83131487df4109e16b104bc83374131a444d066582b2c2d961fd30419830cc11660a730af9856cc3ee67fad05348788414627c5d192b831c43ca216092a765f176168208c12f38876141231745d9e389b9d4f83a6aed0f0882a0cfd3a1661047087df43c5e0b9704978309c185e097904c691134166a0ccb056585b2c3fa608330619822cc109615b33fd687884f09a0a31057283544106a0bcf0fe694ec4eb21699d8bd68798c177a16cf0fb787de48ae97e9d860091274e23a15970eeb8215c3ef23c713e0e8784415ae097904c6911342cc20b3523268332c2e2a09150fe98a2443b165d2ca24ec2eb42cc61ebd04de856f43b7a0acf0bb787de478e27c1d0f0885afc12f2098d0b3082384166a0801281682454c9da29210bea58c762af20a4f3e8ed1134131a0ccb0b6587f4c186608b30ad99feb43c420a31248edcec480d9711d8f10825e419ba444d04c68332c2d961fd30619823cc3ee65a1d250289d5ab43b1fbd0b4187c1c3f5617ab124088cccf5997c1d9558972b2b83b16b10b3182d343e9a1fbf043f87d3c2ade1f7922ba8f1c4889a1fbd0f088332c2cc21fd30ec5823541a2a1f54abf6c253cb8da09b6a3f6c92a42cc57bed8fa7971b42f6d6bed8fbe82a0a97db0bad0b31825b411c65f6ca1f6c7c1c79423b60aef6c5eb43cc609eb0bf587eac3ad656eca2f6c2fcc2fe61fd30619822cc2b6652eca8f6c5eb43cc609eb0bf58f1c43f561d6b0fc795bb62bf608470b438bea2f5db1fc706139abb678e230713976ced843c2152edbfd6858c2c5db1e9915308b0443ed15ced8b24825843ad14ced998085914134954ed841482462c9db0cf30420823a2f1db0ccb0b6587f4c186608b30ad99feb4146140ed8fd585eac71255f6d85d68598c2ffe1fff0ab687a0c1306158305c18338c15c61e670ab3834dc171e0a5f041f875fc2bfe1dff067f85c5c2fa616890b2c87ad4e4da416d0b9f545b6196608330f25505b63f1a4a6d37708bb64b4da0cfb0b7d87eac2cd617ab1ecc569b62b5a24210ed6529b649aa3892b936c2854d8da1e772e3687774139d5c6d8b508d8a2d8db15d104bc976b2e8db3f130535855ac2cd61d6b2c36c291cf011686d8b589feb42c620a310f48901b63ca20c70bfd6d04642d615fad8ac887ed43c96083306598c95c2d6215910b1887ed4161224370b2554eb62df26e7538048fc4c79a55dad8eee8273cf95a0cef0fbc9b9d48aea0a830400878849d5a3f130bc08c1c478e21e1104f08ed84a7994ead8535855ac2cd61d6b052387fec955a39c9281652ab63cc636d70abe87d4c2e2542ad8ec69efa2f95b1e213a56572b6dcea0a8305fe8cb22e95b09913056832cc2d6608330b198302c11560cd90f628268ac15b16b10b188c95c161217c506389e3c4fd49572d8b588c24c2c621e91063856cb6889a2536b596c5eb43cc615ed0ef682ef42eda5e7522ba574b6dcea4575054187ef43efa08e1066a820d42d9a1fcd04d6833ec68e216fab096c7634f7d20cfb057d87bec3f560c6b04b582c6c3d76097b0f0382a1c2ee216830ee687bc4b2122fb50b7a570b613d60beb0fd5825ac16361efb0bb8877345c7d582d8bd68798c10865a54b816de95417ad502d8bff87ffc8c9a53cd043385bfc13fe177f048b824bc2fa61eb50b2c82584e69a5805056754f362ffe1fff22e6877fc2e2e15bf0b9785964166a7acd26ba517362ffe1fff2566834d4166a1ea70edf82afc185e0c1704df859642fa67acd04b09cd34d00a664cbd66c7774cc9a09613d8652b362d6250cd0eee9113467a2664d066585b2cf09a1fd306199c534116615b30f3082584148217cf2202543362ffe1fff29a682c9c2d3e179f062f8779c2f9e1eb50be98596412c2734d34028593ae69b08a93c2654d362d62514d04548cf44f09a714d129b8322c2d161fd3051987acc15663257052091012e29b09610517545362d62166333269eba42e9a1f4d05d887d8c83e208beb326ccf44bb09464d8b5882eb41a220b110beb878dc15ae0c31059a822cc15661fd305198332c2d16399b2226cac441759784d85d685ffc3ffe7b0d041785ddc144e162f0f1787f3c165e1f2f0bcb834bcef52172f0be7824bc145e16e7061785f4c166a15652f8696414e31a1d790fbc981243b9e1edd066e826443ada291706a05c636dcea728d0f4a8fcbcdfe20a8b0419824cc17161f4b06a0833542b2209910b66942341399728d85d6823743dba0cdd0b41875b43f7a0ccb0fe9878cc3b160d41066a85644132216cd27a0942363b9e1d8d0f899afa43b595f0d8b5882eb43c825ff5129b87b7419ba4204bd86c2eb42cc67c950f5e87ef414fa0c7d367a831242ffe1fff3b068559c1a6e0b8f041f877fc19fe17170adf85f4c3d6a0b3526ba823748aea1f790ba4833baec1b17ff0fff987d4f01a0b270f2b877dc3c3e169f0acf85e7c18be1de70f5a85f4c2e92086f0fbc915d4b0126b90bc06c7ffc2aca17492cfa97fd44a6e0cdd29fa8285c94095ff58b588598c1516168b0419828cc17160ab3192b95e14169a1f4d05aa54fd62ffe08dd066e928142b4e09d7068787d7c177e167f24f885f4c8ae959f58fbc9ffc42ade4cb1066e92812c3eb17ff0fff834d4166a1ea70edf82afc2dae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42033f3e5fc4e3cc61f07054387eac12d608470f7d85c4c179a09acad89c22a481e16b13b6fc87ff4103a09691bbc58c4e2c5a1712a189c7eac3e0d7d13a5f19d20cda27080128165344e5c766608ba89c2c6c108e61790bb85144e2b327b58bc89c5ffc3ffe08ff0b2c8785ae22717ff0fff87e7c2cb20be6bf09c5ffc3ffe098f0b2c8339aec2717ff0fff82b1c2cb21666bd09c5eb43cc617ff04328319414ca1f57068f8757c2bbe0bdf0b7687634185a15ad067d827ec3f561d6b058d829ec3af61587042382aec126a160d0f0682ff43e4608b9065c85dc4b9121712b5f1c76fc97c71d8d12bc5cf8e3f5617ab1f8958f8e2ffe09573c3187e7abbc77ff130f15b78e77421f710bb882c6c19361fab0eb5833ec3c8e6dc2a4f1c221417b171e386a8963c4146161e38527855e4189d7ee3866082b0414621dc53fd68a4643d5166e38b318777419ba444d0ecb8332c159616cb3c7687f4c10660c330459877cc12160d0b06458762c16560a730af98212c1a5615b30fb985aacff5a47ed0b1899f2492c60cc106a885d043b1a64632fd285b5c112a16652ab182bd4148609a30b118294c2ca62240aab1c79ec12f61fab06358211c15f66dc2a4b1c5ac42ffe1fff0ab28c95c13220a411a6087634776a16090504879442d9a0829323191734d8ca16d70ab482d54112a1ed505349a30c12321d990fe25918e185a73710ad65e18e175a16632ed18260c2b060ce3053697e8c11ba5f6cafd1c568c16561f2b045587f4c146616330f5985c2c2d1616b333e4820049aea0b350ab29980abb471e630fff90f0c3ff20a050b9382a7c2ce20be715e685cec3e760cbb0fd5831ac12d617ab058d857ec3eb60a8731518793c3bba52a31bbc92bf49f067b48a951da0143f9d62a39f8989ca285476e752e515f28e148208d4ae51d0af4c7856ca385d685594726216e52f9187f4c3d660ccb0655875b48fda67c90b59858cc11567d22af91c5ac4175a08b305958c95cf1120c710ad9876cc186616330b6587aac3ada47ed3e91df98475215d23bc9182acc2d660a330b1985a2c11566dfcbc91cb95c2c621e41271182794dae21e8b0b1982dcc87620c290b545388e175a622336b885a2c3d160a330b1987cac16e641990fce85aa2c4470bad0bce82174833216a931b887caae8470bad0459879cc19160b2b054a90ec4df8609b30ed9820cc2c661f0b0f5594662df870bad3fd68b95c2c621e410b548217413ca0c290445858cc2ce553c38ab291ff2c787746d3e0e50f0e3dea0a613ae15770e185a09acb6e1c798c3b1a3818bae1d03f4f4064c43046e94d0c8b9a156920e15270e175a16dd0aee875b2c3877fad3efc5070e2d621ddd066e9113419960acb0b659e3b43fa608330619822cc12160b2b0695856cc2d567fad23f6858c413223257063887944d1866bdd0ec69030ad18716630f828258c2d26162304d15030e3ffe0ae70af38279c9bf208c90bb882c6c46521fab05b587e6c2b421e290bd454d0e2d621fff0eee9113419960acb0b659e3b4dfba1fd30419830cc2ca20cc10ba0822cc109615b306389feb43ee2163106789af74182e0b350ec68ee44d4855a43aa219090ad48715ad0fe68b304106a1fab376e5090e3b1a1dad3df487734e8854c4384009110ae88739c51f895510e19f676750b7d5110e3ffe45cd27c19320ad0870bad0b3187acc18960cab3fd6826d413c615912a8153e0e2cc60b351f979bfc44a6e0c8b054585a2c2aca1fd30419828cc3d660cab05c587d2c15667fad23f6858c464ae0ba30ac88290495320cd4b8c1c92bc1916168b0f4587ac416121fd30519858ccaf0a1eb3063987e2c15660b730b548b95c146243b106148782414120ce52ab45320e182e74838ec69cea48c060cfb0f7d87eac12d60b1b05f585dc43ac216c10f085fc0e2d620bad059a8fcbc4a6e54f12278892bc19161e8b0f5887f4c2c6657850639832ac16e616a920cc90ec43f3a0c28aa81c58c4bf5a16b306a1858cc3ada08ab0be190662a2070bad04598322c16566c450b1882a542f8a179d2f745980e13ca0a94a301c763497517a03861694bf411ba77fd04549a3f49bfa4203a87e9f00eeb225c038bd68798c19f60afb0fd5831ac3cb615fb042387d6c95fa0d1d064187ff417fa09690b8987a146ef14ffdb37e9f3f2effb1fff27b8937f415cd47fd85d68332c159616cb0fe9820cc18660c8b059587c2c2d566dfda8cc82a529bfb1d8d1cbc5d7f6a3fa1fd30f598312cff5a09b50ac8858c4a2da17b4a8fec322c152a0bad1d2a8350c3ada179d0ac89b112adfb0cab04f159bf6199678ed0fe98330419160a94a57ec5eb4eaf2081ca97eda3f482e242fd8afd963f2f9fb0ccb056587f4c10661e73064587c2c4e1609e536b8563f6108e39c8b47edb644150d48fd8fff8777415cd50fd8fff9a0142dcd40fd8b588598c3ffe0c5505a685d343e9a0bb105b187d8c142e64bd056a830b4f97a52bd0fa7941f42ad26a7d3f3e87c1c150e1fab04b585eac1636087b053d8211c3df608553ab88f602fcfb17ad0f3185a0c1506157d04be82ff42bfa171330b882072d4fb4791303e857842d5e68891b55826643b921e730fe985dcc13e60a692ade87df418320a190fa285d041461507db402828bac0fb1fff0ab4966f42bc216af344482664ab7a1f7d3ade87f4c166617330bb9827cc2dc20a69050c858642b921f450468828c2eb7b1e7321d8556f62f5a0c83068e905c4732d59bd85d685ffc19960acb125787f4c10661e7306458762c3f961f0b36b8827942c2a1fad042e859f42d521641046a54af6dcea74bd215ecaac457217cbd846e877743e9e6e753a5ed15d4b07a0a82b25ec22fc166a793d22e6855a42aca673d046e87774889a1f4f0665915d43fa61fbd0ec583552ce7b0bad0bff8fcbc4a6e0a8b0b45820cc14660b8b041582acc16aa0d550520859f42c620a1d0be282e8af27b0bad0572908f47e5e253720f88322c2d161f4f0fe9828ccdcea1f8b066582acc4e421dd505ea825942e82) (ReplayFast.packedGroup 6 0x96b05439662aa95717ab218997caa89571e630ed6856b42c5a3980a455c32dc2b32472aa855d4264b65560ab8eee93ba4fe57159926ac57cae14d6156b0b35875ac148e1ffb294551cae3b6e1ddd26ac56cae8856416d30ee52cae199616cb0fe9830cc116615b33fd6820c2da571ef10b7a534ae3b5a6dc30ee68a1aaca575e533329514ae175a5a2b33e4822cc156616b30fe9828cc2c660cab0eb9822ac8fda1ea920cc8d24417461f9d3819568ae175a1eb30ed987f4c2c661e73059587aac3d5241991d4891fb43f3a319105d1510aeebe6416d3ee5560ae2d620961063882c142c920ce8b015c5ac4ff5a0c710f28820c2df9716b1052487814565636a50f39825ccd9121fd30419831c42ee60cf30ab08ed5afb97612d2e1687842db9717ff0fff85dfc3efe08ff067f8769c174e1dd705eb85c3c2d3e0cdf05df8785c969608a5064487c2410ee1771058d87c6c1936768b0fd5859ac3ad61e2f0fcd876ec3e0e0a6b05fd8791c12f2168305418e72463a609af0f4c9ad2c199e474b0f1f8e24cbe655f4b861c87f6418920b590654827242b71474b850a87774131a508ab5a5cfc4cb5a54b4bb74587dc4da967d4b04bc821dafa975c6d0f3c8333ada97584b043b971b4199e444b3af99722c142a5e4b1d388a18411f20b6f0eee8b55c5ec55e4b85419822c1242564abb25c944c16dd564bb6258321411f24a4b0f8687774eb514a4b8f318e07c7c92161b0ba987eac3ef6092cb625c2dbcc8961f0d0eee8944ac8971ddd1c2b5112e16427df316505612e2ba2418b24c5828549b160ccf04c69f62c7e2617ab0535855acd2a61fab0b35875ac157e1f07052387fec166a528b040092b32fb1775f33045820048b994d8b845498774ebe6608b04c687774f5d1598b8afd8211ca515498b8f1f9602c3e427df31c495062e18421e212e4557a2ed1e61e3eb745d0fcc2d824bb2bb45c2c6c3e360c9b0fd5859ac3ad61f0705fd8791ca517168338e982a0a85170cf90b618298ab917580b0f1f5b22e2f5a175d060a5d22e195616ab0fe9830cc3ce616cb24e190ec2911708393b85830e2a1170d213bec5822ed2a62480a045c791c73917f0b861282494d8116f0b8abc856e29e171df5057a5dc2e2af20b58ab85c798cb01608050602857dc123e1e9f0ecf8297c14261e4f0b2699acc2f020be505ca85eec2cd60c870541823843efa0bad0be0827843dc21dc105e098b4c195e1fab04cc85f6c160e08032698826743b7216ef0bdc85724170a1e1904f9857cc3fa608330f3982b2c3ada0b493fc982aa2b017416d0f3190fcc17ca0b8d335982e543b7617bb0fd5859ac3af61f7b05838321c490223b1054187b849a620b0d0ba9824b287e717813ef9daecc2f56431328f9537ceb21245f2baf9d77b43c221d6125d9517ce2b360bdb2cf9d0e4c187169f38428820e293e709a5061c93e02a3e717810435829ac2ad669530635859ac3ad616eb052387feca3b97af384fc835643b716af38f318244c1a260c370fbf8b1842d121f07054385a1c3f56096b0eb582c6c3df617eb26dc5a3ce2f5a1e630fff822a43e7a55730ef682ef42f7a0c370bb687dfc1a2e2c610b44826843e0e0c8734ce87eac2cd61759058d8316c573e1fa905e09aecaaae71fff3a39921cc12ae0bf70f4f859c417ce168904d0831543f1a66b30bc082f94172a0bbb0bdd87eec18d6166b0eb5833ac3bd60c870b2d878442d061f6105e085ba43f5174738fff82c3c2f7e16170b4482684c3a67260a439c7ffcde660bd70f878785c134247b3045287c242ee20b1b289987c6a8f6752b30fbc82e34e3656bb3bc9882a0a97670c550bb882c6c3e360c9b0fd5859ac3ad608eb04f587c1c17f61e470f0885a0c150671d30fb05c6ce5db266b30bb88db4c7c9a17bb0b358321c2d063c33054159ace2f56156b0fd5875ac3b761f070ffd94f4aa56745751e389f074dcea2729183887844150617710ef88269419323bd7043487e6c2cb61fab0eb5857ec3f765f3385c68bb4ade6717ad0fff934cc1712178904cb8339c2d1209a10fd487e6c18b61fab0b3582c6c3bd616fb26dc534ce3ffe4e330bb385a24134261d30fc69b70c108e7bd30523544ce3f56166b0fcd87c1c17f66832b719c7e6c10d14e33ae1982224114a1771058d87c6c3f56166b0fcd87c1c14d60bfb0b419f34cb5a55c33ac199f34c2f560a6b0fd5859ac19f61f1b2419560cec3a66fd2b419d6b4c2d0548338b2689e32e0670bad0b318332c19561d6d0b218278adfa71f8d0ed6856b4145a75131a509ef4e3f56166b0edd87c1c17f653d38b418bb4c150543d38b5887e8410c20c6106138789c124e16270f0282e14c5d959d38be29feb4f1e20ba2b8e9c5eb44f521e62b0e9c33ec2df61efb0fd5859ac12d615fb0bdd82a1c2d065eb9054156b4e2f5a08690634995e4153a081cb169c76ec2c9a0b94be69c2a842f015cd38f318315410f60a7b0423821542e260bfd049a5634e3ffe081721e193a4c889a1d790fbc8332c2d9615e704f387f4c186608b30ad99a1b2f6a7164d2da9c76b4d6a71dcd166052d4e185a1f8d0ad654d4e86a6507d0fa750d4e175a16632ec98260c2b060b8304719564acaa758050b275154e101e15772c0282ddad2a717ab0535855ac3f56166b0eb587c1cb0d95e53867d87bec3f56096b054390bf2cca77a5321299770af4a75dc30ae6876342b5a779332295494eb726444d36515094efcfa1f07054387eac12d608470f7d9914e3cc615cd0b89858b4eb21685384058302c3fa608330f59832cca5d97f9385d682b7413ba1d6ca7c9c5734c6257793842387eac2c0e1f070f1a9e122b7270ccb0b6587f4c186608b30ad999f22872717ad054e82b22bb274e93049782b3c2b3240b8aac9de18c2b460b2b045587f4c2c661eb30b599f2b419de1f790abc8273c5cae0c1ea749c7ffc18aa7d13060b830b4bb460c252d8982b9ca1fa40930f8382a1c3f56096b058d821ec14f608470fa387bec2ee2085530bc9fc4c17fa0cd30afa824d28127))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8d26955b11e189a1f66a623cdec42ee174478fff855a42b324c8706849261c3e1a4d870fb39b61c9a565563067d82bec3df61fab0635825ac16361ebb0f0382a1c2d06590921c38915c771a16f4a1c3c5eb418aa0c9d0bb25b61e84f6733aa6c3dfeb43fa20bd10be887acc96561fd33fc99466a930f46870fff9ea1cbd0e1f67213d9721abd0f7fad0ad9830cc2d9616213fc99de6a8d0f1f8d3d43c7ffc102e4287314352a1e193a17a3060685652c50f48fd265d50a1e3ffe0921040b5721edfa666b3229d5321e3ffe0c5522bd87c34cff6339d398383084e6760817069087d9c9a560cfb057d87eac18d60b1b067585a6c68ae09253f85877342f224d78b983c7ffccc0e733b040b826343ece5507055885e44743155078b3187ffc124a7f0b047c923f43b9a09e715cb8c4d43ce60c530fe9832ac76f609e3053e953eacc0f4d2b1005833eaf40f1f07054387eac12d61efb3da95481e199616cb0fe9830cc3ce608f30fb9832a42b9216692e765101eff2643b104b9820cc2c920961067985e0419d21ec10ae0858141a1a15950aba917cacff71fff0b1282c94114a0a89044487d9c2ee20b1b0b8d87c6c19361fab0635859ac3ad6099b0eed876ec2c0e1f070fed85c1c14d609db05fd8791c131a168305418e72463a608170fde964245da61ee7269883084872654fb04f385f6416b217810f6082704de1554fb8524878149ef67f9304d49bf2c3ce61573042287f4c18660cab058591fb43f894f7b866585b2c3fa60c330f39823cc1a1616ab065482da48fda1fe90fe250dee15224b2b0bc090e4c18a20a5104e08a4242fb1457b8fff96eec91fa7f93040b8332c2c9a1fd30459823ccecf60c21349d9cceaecf71fff253d8229415124ebb0fb38d14c13cd4a7b8fff9ccecf8f61f67213dc935469a97c7b8fff858c41522099104f3934ac19f60afb0f7d87eac18d6096b0f6d8566c17b61e07054385a0c3f7a59090b248258419d243930b029222ab7771fff2f9d986e4a09215e724348279c2af21d8d265d93aec49aa733b1a6a87d9c2c620a91269582becd7d20c6b0ae682a1413860d4722f98214a9d771fff059282a2411121f670bb8858c416360a910fd58266c3bb616070f8385a0cb21259f2a65dc7ffc102e7b5932b4822242ee20b1b0f8d8326c3f56166b0eb587c1c17f6408aaf9dc7ffc18427b3b0b2687934102e0d210fb35ecee3ffe693b399d9ed64102d733bb359994eaa6770cfb0b7d87bec3f56166b04b5857ec2f760a8729e9594ee9a56453b8b7d859ac2f7621e8b49dc7ffc151208890fb385dc41a420b1b0f8d9ef4c102d4e3b847c82ac2ec7716890530939ac122217110f888224419221e5704eb820dca2d616790ec6858849e360c5722ad87774ff260add066b8332c159616cb0f6587f4c10660c330519878cc11660bb30f398342c3e66087305398782c3e16084b0ad985aac3fe67fad23f687964beb60a8d208d82a8c2f2e55630acc923ac2dae16b10b31820042c9209610f72832a485b64b2b0b48831c4c5b60c290422833843f8a09090b8296faac5b717850b9c50b6e3ba20d410b329136c11ea602b0b669936e160a16f0a26dc5ac42cc60c2904688211419c21e090fe2889042e0a2690afadc5ac42cc61e633c769986caac61797284d8566464ae0c710b04879443f8a0a570b0285c142af27fb904f187eac18a63240a2addd66cca5616d73bcd82004fe060cd7222d9d16c3ce609730eb9944243fa6083305198295c2ee60ccb0655833cc15661f2b0abc858c41482661b0bcb85664dcf1745b84d485664cc361796a22dc31242c921e410bcb858c4110a58f134448295c3f2e15790b22966c417b1779b85d685f143b8a7fad2ce987acc2b661fd30619879cc165616cb04d487aa43b461e1d38345d66e823617972ab185664a136419b3fd687acc3fa6519b8b24879cc1351419b8b318798c2c92096104d4879cc12e615730fe9820cc18660cab067982c2c8fda409b0b0285c1413c60c530b898211c3f56099b0eed8581c3e0e16832c8490e4c1071509b8ae68270c19e9409b8fe28598c61323eab067453c6ed7d6781b04c89786c2f2e411b3429917b412b27d1b0b1885b1412921f58be8dc2eb42cc608b30b5987f4c2c660ccb0655822ac8fda2e3b20cc82e8ca23709e30be18c9428237098d330d8335abc372b2b0524878143ce6264b04b95986e2f5a7cab36e18211c188e0a470fd5831ac2cd61f0705bd82fec2d060a8304be820743bca155d38165e06eff260ccb0b6587b2c3fa60c330519822cc101615b30ff99feb412b209910b1885a8c12920ad8adf5c20b413c56beba8f59fe4c199616cb0fe9830cc1166080b0ad99a1b42d4645eb32f5c2644965545eb8b58879443ba20c710482825242db151eb84c89e3ac99d66eeb28849c3aaddd70bd12ab19c3ac3ce609730fe9820cc3d6609330bd9980ac3cc209053cb585bc42cca16cd047a533ae10627fad0f5987f4c3ce670eabc75c2acc14661d733875523aebca64b52b875c5eb4572e377b0bcb87e5cf9566dc304238291c3f56166b0f8382fec2d060a8304be8e2e2e6d70cfb0fd5875eac6d70a8d05a896e4cff26452b2c789e6c2ead715991595829243c0a3098bcb5c25241a81596badc9996ac11ca49c30b4a545ae192e7b1920b5d5eac4a597e6b8f31876b45e4215aca735d05b4cf561f0d2d35859e4131a7eaaad35c5ac4c4d617b1044b949ae3cf23e3cb135df1ac3cf25baabe35c5ac4c556608b17d6879e473ba3e3d18f6826c43b6217cf04378308459422b2b0bd5879cc3f561fd3067d87acc5ac157ab863c8f8f2cf576bab0f3c97aaca1555bab8b5b942aad75715d10b3c9faac1a4271aab1d5c79943d2a0c8b0b4587f4c14661eb305599870acb570c8b0b4587f4c14661eb3055999f22e35750ab20d5986aec3ba75f2a0d5d954c2f9d7eab858f942aabd5716b7315585f3c2b32608b0f8f96aac82da0b1ead55c313473ba2fad2de48308463d962abbaf9952ac59417cab867d87bec3f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x991192b831c43ca275b70ee6876b419ea2761057d573de9c4e0d3f3579965dc712554f78bff87f5c146e09372713563ded56e1659207b8235c3fae0937275b503de9eee1edf0fef93adc3cbd4f77a3bb87a0c2bfe4eb70b9f51ddef2ee0b1f051f824fc3e7e0d3f21bb54dded1126c8933e450ddeef367db72f3b879bc2bde15790ec6934ac9bf23b90bcbbd09dcdb6d59778bd5855ac3f561d6b0f8387fec58c27e7791409389abcef16b12884928dcb1e20a310b188c95c3ca209390f20831c413521eb305e29ddc284ef17ad0f3185e0c3f060c5f0abf827fcf76e779b3edb921dce21247b6a43bd1edcd1120a310b18829441522164d3adb82f943b9a582d39b5876b28f6f1ee10bd75eede2f0217ab053587eac2cd60cfb0f8d87e344f197db784c89f46c2c616db7a75b87e34d14d75b78bd68798c18860a1f0577855e42ee20b1b0b8d87eac18d61ddb0fed87f64104a1eb8a75bd389c45021ffb0eb5855ac71265ab78fc69bb82d56f17ff0eff82ffc146e179f0eef859fc2dfe1eff059f9de6cc46e17ad0bff928dc103e76370f39875cc3fa60a33065582acc3e56164d23f6858c417460a9104c88290cdcae4d2b0477833ec15f616fb0fd5831ac2cd617ab058d87b6c2d36159b05ed85eec712617810bb882f943b9a0c850eca87fc49116171d0eb082b22ec6f17ff28ab87aa42d52159904cc8252489ad4a37a884963c4928a16a8b11bc5ffcf6ae70d70518858c4886e710905d787e34cacd44378b5882eb42cc61e630bff8207cf9ae1f8d256b879cc3ae61fd3051985ccc18e6177304f98332c19561f2b2695823448fda419905d1833ec15f609910b04828243f3a70330fd5831ac11de0c290eb68314c14a60b1b04238566c17b6157904cc85864183a17130bb8829a4130a156924bc52b5ec5ae09990f20826a2c5af17ff32b382ebaf9af17ff2dc9914ac2d32159904cc8264489af0b2f05d7823bc110a157926765c35e175a08b30b59963c4d1121fd30b19831cc195608ab061487e7483317b5785d685ffc3b921fc904609c78c175e78ed05188207c17321d6d05599f46c146608ef0eb9855e46aae0b2f0442933b2a2af17ff0b4c87e641352164905975b95e9a560cfb0fd585eac7126653aa32bc5ffc142a0d213bcb85a643f320b990b2c877fc17fe0a370f4785e7c3bbe167f0b7f87bfc165e0baf04c687774d1125bc9364499f24dbc6309323145be5e2f5a21e51ccb5de5e175a17ff2a8b82204131215890ec482a5c13ee1e0f04478323c3d1e158f0ec7878042cda4e27046e85aa43ce61d7305b987f4c14661633059987acc13e6170b0615832ac15661f2b0f459feb4131a16b10bff87ffc2c620a31054893c5c9ece788905a8831c42dc216f70fb887a4419ee45531a48822142af216fd3f8b89c5c13497f178ec28591412321f76a78bd1fb48aa60ba305219b45c13ca0b350f4a859943b1a5563269585bd419f65d178ee68f302da2f5827059a9eb9c141d5517af9385804175a1663330b87a0c1306158305c18238c19c60ae30f1b857fc9c4e08dd04c69564acc2f0bad0b319bd9c2d7a1ebd0ade85b8c3dc617d704ff821b418da1d630bb19389c11ba1ef504c69d79c9fce66e715599fb8c2d7e0ab30519857843ae636ab0ad753f9e19160a8b0b4587f4c10660a330f59824ac3c560ab30f958b95cff5a572d0b119870c118615a2baf3d2b9ccdce0c8b054585a2c3fa60833051987acc17161f4b05599feb42aca32570b189870c139a7ca2b373c5a54166a7ce6bd73c76348f225c03269552b9e91ce7ce7059a8559464ae74e6be73c5afca6a60c2d23c89f00ae9cf253731d582a2c10660b8b0fa5827341aa948e7845982acc3fa60a330b8585a2c762e2536b7b3c2804eecd4f67859a96d62eecf1ddd3cb38567c18be098d0ec6895e43e3e0b35129b8322c3d161fd30b198332c16e643b104579959e9a5645679180833eaf2cf16b10b319c99c169a174d0fa6821fc2afe0bb105b187d8c9c4e098d283e855a4b4ce1ef535335699e166a41f0b533c22fc185a6a7cb933c7634c8cd52678b42898dac4cf16b105d693a4c10021565059a913c4e3061e94b233c20049d4e17ad0f31895e4bd4e17830fc18210c18861f6d0edf82cd4131a16b1227895c244a6e1eb105848322c2d161e8b2bc290a9c3fa60a330b19876b43d660ab305b9877345cae0a310b5485dc4143e0a5104e485c6c3b720c6b0fed57a9e131a7f033e8953a9e58c21f07054387eac12d617ab0f7d85e043b5a16c1143054a9e3b8217c12c1650a9e18aa0cfb057d87eac18d60b1b0f5d825ec2ee21dcd0bb287dd2d14f2c610f8382a1c3f56096b058d87bec4f195f278bff877fc146e179f0eef859fc2dfe1d8d369356c9e16360c9b0fd5875ac19f61e470ed693e4c2b595d278fe99a10ada4f098d0eee820042ffe25793f81826faf24f248104df5649e2d6216a90f39875cc3fa60a330f5982accc0561eb1198c5389e3ffe702735638571c178e0a970f4b8239c2d12416d0407879e4d84e1f0d04c69909ad84f54271d149e09c2e6d5427a2139909ef8d61736a213c5744f04f0d2124135609e2d522c290b4a5209ec3564552b813c2eb43ffe1da505d285e943e4e0ca706ab85d5c2c3e0b5f0bf385a2482da1e5f0f3c87774fb8e5ac704c69371afb8f1f0d26e383134136d4dc78b5883484ca560a950aaf8322c1516168b059a87f4c10660a330f5987e2c17160ab33fd69ab642c620c71047882bc416a95ac79f1e826dad58f16b10fff97d1c120217a104388331c2d8e17a70f3385a2482da16a70ec6879e4818e098d2063857443bba61ab3fa35031e7c7a1ec6bfa3d144c184d5f4785d68598c3ffe5e4704c18560c170608e3067182b8c2ace1e37069b85c5c2d12416d0b9f9a51c3e1a4bed0f3c9e51c189a1e76bca3c57441a425592b4a3df91c2ba2167906908263497da5592bf23df1ac3ced5e478fff9d8ec16ce17670ef38285c122e0ac70f3c87ffce88e16e73b459f2acb88e7c47844485dc2b88f) (ReplayFast.packedGroup 6 0x98504298270c15ee5e1b3ab582a442cc21ff0b89fc798c2d060a830fde91f7cf07e08f70bfe85c4c2f2615930abe85ddc2b32643f057b87814149236a53fc98332c2d961fd30619823cc3ee638a4b21fc20e410a22cc0bc1fc798c18aa17e904cc93f7c872259090bbe85ddc2bc64d873cef53f7e3cc6157d0b8982ff417c147df8f3197a1cc7be157d0b8982ff4a7bf17fd05f058f7e3cc60c5521c8964242efa17770af185664e3be17e93cefd53ec10060af734f99d462e3bf08f7216f87bdc2c8a09a50abc82bdce4be0a493fc982b7419960acb37ee87f4c10661e730539830a4195142dfa8249fe4c199616cb0fe9830cc11e61f730b24825842cd21768b46fc5a0cfcd60a82b86fc5ffc3ffe525f048885c443d2e1e570bab8275c106e0c370b1b834dc166e17670be987ad42cb24e270ec69d57c1a420cd7332f9f9daeabf17ad2ab19997c45020cd7319785b5c185a15ad067d87bec3f56096b04239be5c150e0b6d0b8e96c62ccbf15fb05fd87eac2cd60cfb05239b70ae4bf5e873edb5497e2ffe1fff3f5782d9c11ce1de70bf38285c122e0d17058b85c5c3e2e17d33bcf830841a420817065a87e3478da6c0f1140994eaef3f1fff290f82374d43e6b9f390f56e7e815e2e56b5cfc7ffc196a6ac71e369b03c2d320a25069287c942f3208590f7385b9c2f5a1e630fff9fe4c13ba0ccb056585b2c3d961fd30419830cc146608b30f398342c2c560b2b0f05856cc2d561ff33fd691fb4eade4d2b329d833ec15f616fb0fd5831ac2cd61edb0bed8211c3e8e081b0acd82f6c1a8e17bb3d0f8279c3cb2751f05519b47c2bce64ef0b898270c883e1e7d21c98207418721723042890deada3f0b850ae482ce2ea3f17ad0f31828c42c620a5105489b87c13460bc32fa58270c2b86171319d49f6badc3f0a4304619222c14fa1705062493deaf43f16630f0292ebad43f1fff0fc69c87e91fa0816a90fc7ffcd8de09e72ab7876343ffe781f065a90fc4c65e0816a20fc573410a5781f8fff8f1b4d81e67ef040b98cbc131a75af0b4c85e6410b21ee70b7395fbe10024628b3f7c5eb43cc61fff11409f9dc2d320a25069287c942f3208590f7385b9cd9127fad2695994ec19f60afb0b7d87eac18d6166b0f6d85f6c3af608470fa38206c2b360bdb06a385eecc1de15e7327785c4c2b9a09c3042987ef43cfa4393040e830e42e46085121bd9101ac9df17ad051682c8c19a609fd040e82d947dd21594b077c2e142b92377b0f39825cc2ae61fd30419830cc2c92096105f98582c19560cf30585879648fda0d39204d87944160a2d40bab7c7a34c385556fa937919bc3ffe636b05468579cb7261579229585a642b3209993f3b85b9c3dce15fb044285914b0e1466f8fff8205c191a62670bcc94ddc3dcd526f8fff834d4196a43f12f978205ad8df1fff29d78205c196a16630fff87e34d81e7e770b4c85e6410b21ee70b738781456561e730ab99b2243fa60c333fd6832ac161647ed25d7d53ec7d561fc4a9d7c2854cb5e632f3ad75f6be3cc608470fa388fda9b5f0cfb0f565d6be87e2098d3133596be3ffe1799042c87b9c2dce0a4930d782644bc3561af8ae482644b24d7eaf8bff9f4bcd0c249f121f887ad41a421dff051b87a3c2f3e1ddf0b7f98cbaa55f1d610b6482fa2855f17ad068e87c74e0e20be90ba3825ac19b564af863585c1a895f08470f2387eac3ad60cfb064d8ee343d5960af8bf48edea815f6f2f0f5897a3abe5f0c8d2cb55bcbe2d6249c3058a8332c2d961fd30619878cc2b660c710f4887984f2d5632f8eee826349f057d2f8bff9473c3c4a1725065285a9452020bd30be98211c188e0a470f23877fc17fe0a370f4785e7c3bbe167f0b7f87eac18d6166b0eb5827ac3bb61dbb060387f6c16f60a6b04ed8326cb05e1f0d0fc685ffc167e0d210eee900bab05f17ff3fe782cfc1a421ddd04c6900be9f067926bfe7ce24c3c223e4d046e85eb42ffe17810bb88eec42f821ee105e087dc43de21d9505d785c74197a165d0686856e412ea0b59040f87f6411de162136449a224bd1d51cf8bd68798c2ffe46573b079a83c3e1a5d4f0bc187e0c10860bff0f9f85964a99e72cfb1678a134712562cf976c9dfdc3f5617ab0bb8877349fee1dacaa67ded3cbe9e17710ee6876b415f61efb0635825ac12f60beb11f0833d2be9f171b0f8d831ac2cd60b7b053594a9c2f017b4f9c49826542f560a6b0fd5859ac3cf61f1b1dc687dd2ba9f17ff342782cfc1a7e16593ca79153e78da2892bca7cf1b49a565563067d82bec3df647190fd5831ac12d60b1b0ebd82c1c3d761e072327c2fac150e1e111dc685e04a89e1ee10be08770419066df9269882c34145a0802aa27cbed42ee21d610f78964242de9684f8bff9813c3dfe165934535813edcae17ad374783494d81e3c6d1c49934acaac60cfb057d85bec3f560c6b0b3582c6c3af6169b0bdd9ad4c3fc2698f0b2e82074163a0b650fba87fd43b29698f9b5482f943b821d950bb8834342aea1ff0af47c2644c0556e8fbb478f1b47125768fb7709703c78da4d2b067d82bec2df61efb04fd87eac18d6166b04b5875ac16361edb0bed824ec3af6159b05ed828ec2f760beb055d87844da1e17ad22b385e042f821dc105e0876542ee20b650f78877c43ac2081d0564859744d9e0d0d0516825d493e56d0f8bd683094124a17810be08770417821d950bb882d943de21d61040e82b242cba7af30686825d49115760f8bff8323c3d1e1d8f0407859649d6d6a0f8b109903a941f586105f0877041371620f85d68598c5c76511aae07dd03c2f596c0f8afd8d1b417f5740f841e824f41039640f8bff963dc11ba480f0b2c9003a901f17ff2a7b92fb487ee400f85ff87bfc167e1f8d372b53fdecfee1780bbfbc27ac19f62640b3fbc5bec2cd617bb1a0856fde78da38930bc08bb6417ca2b992d3650fde2f5a1e632e7b85e0c3f060843062f87f7c2afe09ff0f9f85ac4ff265e87066585b2cf1da1fd3061982944116615b30fc6858c41522))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x632ee650c5f3410a58ca18f70898a42f0208510bd58aa1c3f56094539e4612862bb60b58fc50e78842c42f9210f1fbc28452026dcb046ebfc83e1430847052387eac2cd61dbb053582fec7126214cff90db72c4502163d0afd877ec17f617fb0ffd87eac18d6166b04b5875ac13d6099b0eed876ec2c0e1f070b7582dec3e360a470aed855ac71261e1112408b4050a421e630bc085f043b821d950bb8877c43de21d6105649222cb21209c304ba8320c2e2617530f0661487b2420b6efc90c7774131ac920ec90c5dc417c21f710b608d3cb92430bad2f4398cbca4a6080129e185594e8461fd30f59831cc2e160cab2e91678863e1a922105c6878fcbd0e1ddd31979494c157ec6210af0826bb8c43748b34449b2253442156527fe6688687621e730fe9831cc2e1632571a808c24cf2459221869082e343c7da2218f3185ffc3ffeb3c106a682334199a0acd0f6b8575c121e0b0f064f85d7c11be0c7f053f879fc3afe0b7f0b0b85f4c3d6a16593930833ec15f61fab063585eac3af615fb04bdb7f041a42163f0fc6a2f03bf831d8d45e0858fc2f5a098d2f4387774c65e725f065f875bc2bc21eaf3444858c414620a910528833d43c1a15c3134b62f0671262281299d6cf062f5a17ff0fffaed042b4a1fa50432829943fda0b570fab85fdc3c3e0d1f0faf8277c2bbe0bdf041f830fc2d0208ed0b7687f9c2fa61eb50b2ca3d056382084d7b6087e3412bdb1c1db60934acaac60cfb0b7d87bec3f56166b04b582c6c2ed60beb05d0b3b063c2233e10bb87db06c65e7a12db60f3d0411ba0b3d3d038798cb9fe4d2b2ab19e84c19f60afb0b7d827ec15aa1fab0635859ac3ad60c1b0ebd82c1c108e081b0acd8351c14760abb42608320dc98217130516858343c1a0b2304e8793063cc615cd0ac987dd309831e630601afd042e2608030ae6bbd0411ea166f05488314413e252af041783264bc3609a5051c827e37e831e6305168254c2c19ef4185428270c883dcf41f3a0856531e830c2106908257c3f1a1d9573a0c76ec2f761fab0b3585becea25bb418f3185ffc3ffe53ff0afc87fe4100a0c0505028595c12ae15f705fb8247c153e1d9f05cf87e7c14be165f0b388284c17ce71130be987ad43b1a17ad708087df552820c21069085c7cae160a5d7b206a5062f5a9a41046e829755c820c6f7b2085c7c131a632f31f18227c2af21ffd0b779c424195dae41b92f826342e3ef6419140857ec3bf61ffb0fd5831ac3ad60cfb0b83855ac96a63ac0cd20c5eb57102ed813fc98777419960acb0b6585c7c3fa60833061995c2c11660bb30425856cc71261f213fd685eac10d6156b0fd5831ac3ad61feb0eed830ec2e761dbb0f3d833ec3e0e0a1b0fed82dec2e0e1ffb15e6876b42b5a16830b6687f343c6a089f7dc085d64412e0c5173c0820742aba65790edc82944cbd5e7818bd682274193a4f0b0aca7ee062f5a0c6f2e8caf4043bfa081d04be82274193a0a9d047087f3c2b2a08390fb282a44106a0c35301585954c9b5ed81f48085eb5dd020caf0efeb46042e3e570b1c4985eac2ad645670fd5875ac2b5a1dbb0f8382e1c3ff61683040e82274950dd1818b589270c199616cb588087f4c186616ef0459856ccb73dee818bf482665e502171f24e18332c159616cb588087f4c10660c330b77879cc2be61f7305c28572419522e69060c7ca062f5a570b1c4987c842f56086b0fd5831ac2e760cfb05c38286c16f6170715e6876b42b5a177904e8878d410064d310eae85e8c2cea0d0cdc40e5404ae1638930f9085eac10d6156b0fd5831ac3ad6175b0eed85cec19f61f070b7587fec2d061fbd0bd6a0c04195e35a50efe831bcba32081d04be82274153a1fcf041c85664572e61b928249361c15221e7304b9820c43fa608330f2887acc19e6582ac180c5fa496a60be0de80c5eb418de157904e892d4c10064d310eae8343414ea1594ca80c5c7c131a632f392f98f8c113e0c6f0ffe855e5a201e901863790a2c19f2178710ad8af336203177932d4744062dde7a71065778407e0029c017f00858853c01fe01854195c2c81da1f06cf00c2374450215fb0ffd87eac3ad609eb0eed876ec19f61f070ab5876b4190638930f08859842dd217810be087b843b2a318506578599416ea0999041c831bc1322094910d49e5ab3803171f0690b100411ba098d392f98f8cbd0e0c6f0abc979dc2dddc401854187c1c150e1fab04b582c6c3df615ad061698cbcf691f0018fe785664e7fe1fab0bd5857ecd7fe171f06909effc15060a8704b587bec2b5a0c2d23a55effe11ba098d29515affe712622812b855cffe2c0e5afea9ffc5eb42ffe1fff386f87a24171217890fc4821242d2e09970efb87fdc1a1e0a8f0b478263c171e178f0540833b43dda0ce73f0985f4c3d6a16210ec6993fab5ff1e63067d87c1c3b5a0c8305c99a12285ff1607267f8781ab9ff175b0fad933fe3f560c6b057d9d44ac9ff0c5526959558c19f60afb0b7d87bec13f61fab0635859ac12d61d6b057582b6c2fb6087b053d82c1c108e169b0fad82f6c3d761e0706a385dac17d60a87055d82154e27e08dd333f925fc13d21d611660525fe2d0a2cc0b8bfc798cdcfe0c030bfe857a43d0a1712b73fc798c19060a990abe88eeaccff17770acc98efcf0920c832ab887c4c2b9a1fbd2c8491efc2c1e787f047b8da9415320af7061285f62f0ff166336449feb4df7e1ef715cb9f2fc3ce60afd0fe995bf2df7f54fb057b855e42fb157bf849185de410c547bf86169d464126a15e505d08bed4da561e10b1dfc798c3efa0c03225f85fa4d9127fad335f82ff4ea3217130ee68261410a609c3057b8acac3ce615730fe9830cc19560b0b23f69e87acd7f1e630401934c418a61f533e5f87bdc2d7215791cc982bdaf97f2b9705c2857243ce61fd304f9823843c3144bf8b318798c11ee17fd0b8987c4c2b9a4d3f15cb879cc2ae61d730fe9830cc14661eb3065582c2c3e567fad04f187e14104647ed0f5187f1414861605220f534fe5982) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e770b5b8225c18ee09c7064b87d9c3d8e17d37d6887ad4142a4e27046e9877547a2a7d0fbe8c27ac17d6d7d18fd5825ac3df67512d3e8d826485fe3c6d3df49558c15aa0cfb057d87bec3f560c6b04b582c6c3af60b070f5d9193b47a31f0d68e8879e5eba21d610f08827ac3f5615fb0423b97456ba1f5d1bf95832db6ba31d610f089b64417d5e5d1869685eb43cc60a2d0b89922ac3d0a1d610abe90abc3c22081d0bf58f264dbf1d1d18f3185dc416361f1b064d87eac2cd61d6b0f838251c17f61e470f3c9f9c41a5a0a2d0b89922ac3d0a2de4d368c7ffc151216890fb37eb462ffe1fff5968859dc12ee1db70fb385f4c196a4eb6d968c5ffc3ffef8d1058b87c5c102e17d3065a8253484f67e770afd82fec3f56166b0f3c8586c19f61f1b0ed6856b4988e26d53f857e3462ffe68617fa882cfc3d42094d7068832945202386b04238eec46a91e0d1e06895fa341a33eed0ed670346177237953f857fd462fa62a2957a882ee47b2a7f0ad7a8cfab43b5ad75114448fbb42ee1d7518f5082c7c3e7e526ad3a8c5ffc3ffe177f047f833fc15fe1da705d38775c17ae170f0b4f87a7c19be0adf05df85efc3c2e08770644b9544194a290104238291c3f56166b0b0d829ac5942178d187a79547a7c20d350b5a822d43c7e0abf43c8877742f1aef9105dc83094124a0b79047c85fbc16dec0910446830451ca1fe518f3987f4c19960cab7b2891fb412cae490c728f69442ee1f6518b318332c1956fa5104f179946175a1fad04b28bcf41929fa5185d68f6a47dc9da518f3182c6c3e360c9b0fd5859ac3ad6161b053582fec3c8eb0510b8987c4c6caa0a910bc082d04124216b10b3185595e0a21fd30b998582c19960cab70c88278c8fda1eb10f3087e142ea23a7b13c18a9441265f0518f398f66b60a331f90f9882a4500a209211c238ac5b00a31e2f4048855844c52211704d77be4618221771058d87c6def231fab0b358586c14d6267af3c8c7c6c2cd60a6b18fc61e463ee21e79060885e343bba0bad0bffa8c4416f208f90bf782dbda62280916048824842acae1910fe9879cc10160c8b0ec585d2c3f960b2b064a83394129216a904d482f14158ad19106518250c168609cd0b3e875b41aaa1ed50b6a89563a3231ea30f1c82363c3230bad0b3187acc3f660ccb0655876ac6a0247ed0bc2b9244129216a904d4a0a442f921dc5056285cac3ada2f3d041982d0c192a0c0b0ae582364123a16390f1c821f413c6082d0f29857541211829185d685aa4135217c90562875b4168631990f5182f2c3c720a33050582363c9230bad0b31825cc3ae60b730419828cc2c6615cb0f9587a2c192a0ce50eb6825241686091d15ca87a8b8123092110ab602462d6215990f028292412422b2b1dbd9b224e91652070f39825cc2ae61d7305c28d4048fda1fd30419830cc1466160b067982c2c3e56ebe104049e87ba62325350b4687b34dd61a311f708af844703e0c8505c88586c3c36091b130387eac18d6166b05758796c3db615fb04038211c2b360bdb0f038351c117609a50bd68798da4220a0326f98f61c12fa0b5304a28207417c258611d1b6f8461242ac1167088211bdc230d037b08b38463f56161b1edb7d8463cb61edb0423824855822381f064282e443c36091b1303831ac2cd6159b05ed8351c117609a56908c798d67c2171304a28791412d20b59293387f6417b215c305646b0462d620b6f1c2b8aa0c2f220ab1048d859ac117609a50ec28849c3c5e15990f028292456563b7b0f39825cc2ae61d7336449d22c3fa608330619828cc6a0247ed05f98582c19961dab06798302c16161f2b0fe2820241812ebe104ac8e64c11b20afd06518794bd7c3166313c18258517c309e3053e8fdcb67c309c3665074f86db9608dd0f3cac7841842b9e10fb885e34ec9608f91c0f8321474e23e490b0d8246c3f56166b0bd587dec1176248118a48269373c37f0b0bb8886d43e36166b05fd88a047aae1e3ed8f0f9b843c7e1ea11140857ec17f61ffb0fd5859ac3ad609eb0b0d87c6c2ad61e110bb887bc447622d570f9879b86142ad4e10bc6acd843ee2764b047c82e44190a9ce15e7087eac2f561f7b16508e9c49c763e49048d8c5242cd62d48de70c586d61c2381ece70c7584752e17ab0fd5827ac3c228ca125e475387c9c22ab11b4879387a6c21f0d4070acd843ee217913b25823e4190a4ae10fd58586c7bc2b0e184588b2842da21e6b3fdc825ad094180e1d9b087dc42d0a17910eb0b3d84752e764ae7b0c5eb418aa17ab0435829ac550e1fab0635859ac17fa1e2d060387c1c2cf60c7b06418215412fa3cb1049a6cd86fe16232ce9b0c855c11f2178d257087eac2c36dd610fc8822c3bac316d10af085fbce21209aee6b0c5eb43cc617ff0fff857442cf2bda10f5285894164a0aa561d0a51842efe1f7f047f833fc15fe1da70eeb82f5c2e1e1f0f0b4f87a7c19be0adf05df85efc3c2e1f090bb882c6c2e361f1b044d8326c3f560c6b0b35825ac3ad6175b0f838231c17f60b5b0f23af284db9608dd1140878fc1a42098d365198cbc157e8c61563085c4c2afa6b1306416b18617fa1e2d1309631863c5e15e10acc95fbc135d94618bff87ffc2d12088905b385d9c11ce0ce70ef382f9c2fce1fe7050b8585c122e0d17058b85c5c3e2e0cc70bb882c6c2e361f1b064d87eac18d6166b0eb5833ec3e0e08c705fd8791d77420cb521f8ab284102dbba18f3187ffcfcee0817069098cbc182e1d8d061685ab42b9a171305fe8984b87431fff056385a24174dbda1853085ac42ffe1fff7350824041a020b0104388331c2d8e1dc706938229c134e1da70bd387e9c14ce1e6704b3859642fa61eb53563823743b1aa1a0f0d0dfd1c2d4da1a1ef5085a9c450259771c499bb83bd43098d3fa39153c9a560cfb0f7d87eac12d60b1b05f59cbb3cd4317ff0fffa88842efe1f7f047f833fc15fe1dd705eb85c3c3e1e169f0f4f8337c15be0bbf0bdf8785cf226f8a15e50c5ad4116a1e3f055fab2861a42) (ReplayFast.packedGroup 6 0x9e2eb24c2214da2596498f318216c18b60c6b0b358351c117609a50f2285dc42e26b3e10abe9b44be493491d0b586c9263ffe1f790ebc8279dc36215e6e124c2eb42ffe1fff7824879b42d7a0867041b82a3c3b3e09df063f85bfc13fe177f048b859642fa6884929d69690c3ef21d7969386a12613d673e31e38621279ac20acef824c5ffd5b120ca50b528a404108e0a470fd5859ac3f360a6b05fdbde252f120adf0be982f7bef1317ff05ff85f4c15fd97898fffb2e242fa60ba705eb87c3c3c2eeb894dc4f3584199deb899f89893fc4a61cb898bff87ffc3bfe16670b1b8263c162e84b11f8989204131a09bf0f1093e0c11ba2530d6c4c5ffc3ffe858905ff82f7c3dfe08ff058ba12c418b2afb0c2c4fca259ac208cf0f278765c104e16cf06a78cf44199e15cf0ebb8273c131a08a37f44878848785fe898f10876349a56f271067d85bec3f56166b051da6a2414725de36d4482374889a5e532cc59bf748b99da89a7c193a4b351309f9052785d64deba54f127497ca2611520a5904518263598121f790ebcbd224154e08df056f820fc187e09ef0b37b86c4f425f4898fffaf82511121e830ab3834dc171e1d7f0aff85c5ddf6215bf059a935d411ba4becc444c29843ffeff090aeb82c3c2f7e0a7f05bfb49c42c2dff09c18487bdc15eee1b10f109494d7612444d066585b2cf1da1fd3061987944116615b3192b8d88376137d1b04009a1b4a7861eb30ed99f6dc13221fd30b199674cd88a0b2b0f559883b06131fff468482cdc15fe1f17050f82bbdc3626be2c684c7ffdf21217670f0b8345c13ce15e770d887884b1a5f909f88487dfc17ae4b4b0bf782dbc857ae1b1055f7c42702120c37052b8315c3b1ae1b1323185b5b0213d2710ec69a29b7c1317ad0f3187ffc16e2172704ab82fdc3d3e0b9f052f8597c14260be7063785bbdc362089f0ec6830b42b5a0cfb0f7d87eac12d60c1b0ebd857ec2b0e4afd05438ae4416da0a830f91858d413c209d11367730263cc6e80905b887fe4100a172704ab82fdc1a3e1e9f05cf8597cc7c60c211b947a0263ffefff10bb38339c3fce16170f0b8345c2e2e1f170563b6ac4b88dfff18bd6b37c43f4a0a65055387d5c11be0adf0aef820fc187ee3f122268332c2d961fd30619822cc2b667fad0f10858c415221d8d26959558c19f65d17047a78fc6f4261d8d26959558defa20cfb0fd582c6c9f060c216760737c62f5a0c5559b8823743c7aeb71427882e242f12084904cb82c3c3e1e168f05c785e3d75621d8d2695833ec15f616fb0fd5831ac2cd60b1b0bed821ec14f60d47062d8215417520c21040093e0c2c1e53c3061685595d5e20a950fb29734c2ee20bcd59787abc62d16dcf1051987bdc3e5671b0d978c24d4b9a60c0304c2bbd0410a60af705219674cfb6ddcf1864585a2c3fa60a330f59832ac15661f2b3fd69066414620bc30528826e309e3b8f105bf9ee4371e3a8f105eb830dc166eec70d478c5eb43cc6e7710f4185e0c3f060843062182bfc3b1af67112bc85c6c3b7e0c6b059a932c42dd61fdb050f9283c2c8a0a290b5c79dc7f6e22c6135969cf8c3e0dfb71ac048ae44854647a131c87adc63d021d7105d38319c3aceec70d9b8c29857ae215d7058785efc14fe0b7f2a219c9837ae3817152b8856042e220c9105eb830dc1a6e1e21329599b8c9f0616d6d2b8e25c43e1e168f272a87e6c18b61fab0b358211c2df66dc2c4b8c5eb43cc66dcb22ba82ef4a8867863061090ab302e317ad0f3185fb42f060843059b87db415fed6717b38c7634854e278ceb38c7c6c8b4a2b30f338c7995a762444d5d5887884ebfa15910f669749ca205aa71b607bdf445722ac70f938c7c1dafa20a86e938e11c528e2e271ce38827ac17d61fab04b58211c3df66dc2ce38eb1c5d8e3665f15c86b1c63b1a3c6d26958fc4cf956612d0f08651c618fe0cbf0eb7b86c417dd84718f31830b5df620acd06099c984f7220cfb0f7d87eac12d60c1b0ebd8561c150e0a830b1a857f413c21f2304e885c33df6342bd30456bec62ffe1fff0eff8299c2cce0a370b1b87a3c131e179f0fcf8777c2cfe1e7f0b7f82c5d29625c6d0b3b876357b61b3b1854e8214ba7630ccb0b6587f4c186608b30ad987884c385bdb18bffa26c4167e097904c6a36c39b6317ff4ad8636c62ffe257904dfa16c52b631f790ebc823bdc362081ec2d8cf1b47e26e9b16cd8c23743c424f82f4d8cacc4b4da45310b7d626c6142a09a1377096fdd23630d3d2f30786c6131a54f122268332c2d961fd30619822cc2b661e21343673ac612422894c758d05b445021ffb3770875ac2ad63892d358c573d8d63cd617398a10c3f56309795d58c7884a4a5dab18fff833ec2df61efb0fd5859ac12d617ab0afd8316c150e2b910b4196b4c18425c093e6987d9c102e097904c690f0b19631fff0573b35858961d4b1c218822db296317ff0f67a12c58963d3314218612c62ffecd610f676e2c62cc60cab0ed59e663d16390b10b0d8246c3f56166b042385becc2f190b19bd882ac43df61ef104b582fac3c21bf318b5887acc3f665f40f798c7734aac6b730e798c798c2e2653df34246dcc62f2208f4eb98c78d419320802f398c798c2ffe1fff69988584c3c261d67059b82ffc3e2e17d306268f6543cf2b360e998c29842ffe1fff529883294520217d304238791c2c6e1f9f0f3f82c5c3f561d6b3d048eec419363db10bb8694c62ffe1fff5898af8c42bf209570fcf82f9c189a2fad1f1e831e418ddb1318fff8575c193e1617393083134f2320bb91f566f8c62ffe1fff6e1885d9c162e1e4d5b18638c6b64e1e62fb18c31549af1b631a695833ec2df61fab0b3582c6c12361e791ff98d15c124a2b353f856a8c663f208b0e518c586c12361fab0b3582c6c108e16fb2255688c616d6161b0ed087b041161bc31f0d0982abb86317ff0626a30c43cae416b0b1b630c678da2ca15218b0344511223b112d8690c65f5a1e7918f6610c62ffe1fff0b9b859dc3f6e1eb70adb825dc136e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc899c3a487cdb113375190f31aac643f560b1b049d8211c89560afb0f7d827ec18d6096b0eb58781c150e0abb6d8c85c4c130a09a504c687cdc2f2215e1045885b441a89db198f318578c17fa7848d58cc33ece7fe1e350ad67cc67ffd21d7766b087cdd34320c215e8c70c663cc60c5505c985df37a3308a30f3c877758232160f3d7482cd44cd20c4d064585a2c3fa60a330665832ac3e564d2b23f682e8c3b4671b1057d9883c3dee0c6b057b82de417b61f9124f1704663cc6fa1913c0833ec2df61fab0b358211c140e0abd0b4182a0c17fa1ffd0b89823dc2afa0999500c7e866150e096b0f7d89e033433a2190f8382a1c2d0e1fab04b5875ac16361efb0bf5a5fa3443308a30f3c8777580320abd0b4182a0db032160f06269efa5efa20cfb0f0887eac1636205105bc823e43deeceb1057b760663cc60bfd0ffe823dc13322781067d87eac108e17130abea80669ab21776e00cc301d9fd20a06fff4e9fa415f216a105d487e6c18b6cfe98fd5859ac16361deb0b7da5fa63c220c4d1d2069fa795d21f36e3f4f7ba42d8e0d2704d3afba4b48609250fbc875e56bd258091f89ac4a42f560a6b0ab587eac2cd61d6b0f838291c3ff61683054187ef43efa31d321e96d7a7d8e275f33045a47a43e0e0887064382a1c3f560c6b0b35825ac2f5608470acd8351c18b61efb6934647a62d060a830fde87df487a61ee128f96fba78d621fc6ef74e2ba58d620acf0abb87d3c119e1e4f0ecba9ba3add32fad1f1e829e4189da6e9d574beba417725098fd74e6ba4189ae8b110da66ba659420c4d1e366aba7a962cae984bca162315d30bad0454bcda4131215890ec487a5c2bee090f60748237457221e3d2c04857ec17f61ffb0fd5859ac3ad609eb0f8d855ac3c222d010b30823843eeea0e90fbc875e419ee16f705c2a43a476c20b76c874c7a643c0a36c8d074d1e84ccc1c0e9d89482ddd58e209eb0bf5aa1243f561d6b0fbc875e42bf608470b43833dc2dee16830541878143f7a1f7d18e987ddc3d320b8505b48b0441831f369dab487c35fad2157161b482634192dc369929685d646319fd6984c6a35a415f216a11ac69510ce4c23608c6b4c7adc3f6eaa70dab4e15a5a2d20957054f8d63564d21eb6c2b4c35342bae0c7f39309510c11460bb9057c87de43af2f4890fdb745a62d621663793485d343e9a09d70fdf825fcf7da5c6d04bcbbec4117e0b357638ac4a43c4245cd433482d043efa6bb2c334d173415ca1dd50fc58212c3fa60833064582b2cb659f269d634b89c364d309796124749a65a0217ad0f318a18477ae09ad0fd4828b43d9217130f4eacec358d317110f88820dd50d20c97057c85a8463a217310b0d8346c3f56096b0afd8296c57226832d434c574412f2f048c434c5eb42ffe1fff77d4857b418ce1eff0fbf8345c2fa61eb53479b5d241a7defa98bff87ffc14c2bba90ec082f5c2c6e17670be987ad4d1e6e629066b7eea6196a0816ddd4c5eb42ffe1fff4ed487e9410ca0d1f046f82b7c17be1fe70f5a85a242fa6bda942e48257b7b531f8d6ed4c7cf59e819da98bff87ffd8b521f0f04c78339c3d6a16890be99a3cd84920c0ee2d4c5ffc3ffe8729050ab98a42efe08ff0f4f85efc3c2eb0a960d4ab624db961f091d8c8ae4383530d35045a82afd895217ef0ebcbd2a416ded6a90f848584446521770eb54f6aa5755208dd0f1e91e8480623f2f37f86eaa7ac528ca8ed54c30847e260a1127c185eac889a1fab066585b2c2e761fd30619822cc2b667fad0b1882a45ac9239c504d287914550d8ca99194b52a3e9531e212dee93e0ba9530b6f3e3887885ac929648e254d53c4889a1e21066585b2cf1da1fd3061987944116615b316eb6c2a6194a1ea51480b0924108e0a47045a87c0c3f56166b055fb58a43f360a6b0bf78fc4dc36254f1063482dbc889a1e21741461ca63ffe8d2906528a404108e0a470fd5859ac3f361dbb053582fed865217d35194fae243c2dc3298bff87ffc11fe0b17059f9a18413421f8d48d8887a31a5317ff0fffbb8a582528529058b85a24d0c2afb0c294c7ffd2252e929040b832d4d1e5e9298b449a184d1e6e270c494eb1c43b1af7d0d894dd7cca9563f12c894c7ffc2c2e9e290b1f704a62ffe1fff0fcf82f9c2e3e9e29b4309a3cbdc5317ff0fff823fc3c2e1e3f0b5a97a2bac530a4722d2931c3cc5317ff0fffa172417fe163704c787e7c17be1e7f0b7f82c5d09621689062cb09241a6a43f10f9ab36c42ffee6710ec6b66c51052290104238291c3f56166b0fcd829ac7e260c6926388207ca7e2e1b122268788411dee829bc76823241aa2502cc414c78843cc617ff27c191134199616cb3c7687f4c186608b30ec585d2c2b66f2493fd68207c2c620a9104c8823bdac928dc93e38931c43f36085b062d87eac18d6166b058d85a6c1a8e08bb04d2879142ee217131a5087dc567c21f130ff887ef4139a16610ab2833531b933f13050885eac738a2a870fd587734145a4daec2e4c7ffc2fa687490bb38339c17ce1fe70b0b8245c3e2ec1c97f6482295649243f16124707263ffecd6105737fb263ffe08a9052cabd241a12162505929f11c1636171b0f8d8326c3f560c6b0b35875ac3f361ddb0b0387c1c3fb60b7b0b83829ac13b60bfb0f238ae443c421d8d5e6490fc473920c16de64c7ffc15aa4f8322268332c2d9678ed0fe9830cc14a208b30ad9858c5e4920a9104c88579c13ce2329506485a0c1506528b18e9964249a62488b0ad4856e3419308ad0bc085eb42b8209c1058685ea42e463fd0d7a4f09241a6a43f10b9ab6d236e93cd6122f875d262ffe1fff0f7f87dfc1a2e87498b4487ad58491bb4984c28ecd3b693fab10f1085ac42cc617ff0fff93e0c889a0cdd066582b2c2d9678ed0fe9820cc186608b30ef98242c1a160c8b0ec582cac3e660a730af9834ac2b661f730b559feb5e49247ed0b1882644100245cd0414823442aca32570520855a414121609044a829a4d1861fc50ecc824643daa0afd0baa82d543d26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16db0f239a37ce2fe8e3105f0737e673420cfb057d85bec3df61fab0635859ac12d60adb0423825ec3c0e0d47048d85eec17d60a870f088758417e21ef10bbb87cc42b321e050524a3be411ba168305ca96424101a0cf4c77cc798ca21250490554857242f9208f7054c85ff42e260c410fc0acbe4148608530601833d4101a0b94d97cc8abc769216d8c97cc5eb5f9f21fa5053283135f071fcf9d96cb1ac559b2d6e904a6a5de359f390f96a58b35841a9eb2d94bbc905b445021ffb0eb5855ac7126d8f8dc7ce6e256ef1d8f9d3bcbdde55ef2d4b10be9b35841a9eb2d9507ca5de321f31d7766b087cdb41f3570b2d5b88a0301f315d15bbca9de5eef217d362bcabde63d02098163588209beef317ff6bbc6dde63e1e8a38ebbcc263d587197798607b1ac4169da7798bd682fb42fdaa6b0fdbcc5ffc3ffe08a974bc85694114e0aa705ab87d5c2fee1e1f068f87d7c11be0adf05ef820fc187e1fe70be9ae5e5f2f216a162bc635e618aa1771058d87eac11d609eb0fb0878438af326190626ba2c3f2f3dcb90adb6e5e617720af94434856dbd2f30a610bff87ffd3d7299b97bdc82d9c2ece08e706738779c17ce17e7050b8585c122e0b170b8b87c5c198e68f3040bbbee5bf72c8792e04bc9e4572215fb05fdb6ac43f56166b0b0d87c6c189a4c46f93cfb1e4546e16834e3c87eac3f360cfb2d6982fec2cd60a475fdc671e6108ef478f63cee1e43f5608475a3cbd1e7b562f878da3cc321c2cd6091b062d821a42f021fc116047e1e63c9a68dedc3cc5eb43f361f07063482a742d05c8798bd5829ac2ad61fab0b35875ac19f61f07052387fec5722bfb986269a37bbf731fff61dc87d9bdf731fff05dc82be50b121f66fbdcc5eb43cc617ff4edc85fb42c261e1304b3824dc166e1d8f062f87f7c2afe09ff05ffa0ee527721f8d0f9f64ee6142ac3b90626825db877315d1657460ee792720977749c8285595d19db9d7d89a3cd65b20a3f0b538203c163e08d70b9f8797c19ae163f0b8f8303cb8dadcb90edb666e63ffe0cff057f8769c3bae0bd70b8787c3c2d3e1e9f066f82efc2f7e1e172e36b72e410ed9eb98fff832945202f78904238291c3f56166b0fcd829ac17f6bab905eb87c3d4651bab98bff87ffc2fa61dff0533828dc2c6e1e8f04c785e7c3f3e1ddf0b3f879fc162e5c6d0b3bb72e612f2bba8ce5cc5ffc3ffe1f0d751cb84e509720b810be38263c2f1e0ce70be9a44e3097317ff0fffabce417fe16670b1b87e7c17be1e7f058babec4b8da29010b3b8211c148e098d0fd5859ac3b760a6b05fdb0ca35e7317ad0fff85f4de6721fa5043282a9c3eae0d1f046f830fc3fce9b396ed48257b3673ab3904c6856db56730af90b50ba2c47431f339853087ffdca720b670bb38239c3bce0be70bf38585c122e17170f8b8331cd1e6081704c687d9c15f2dab12695794e63cc691390b098784c166ec93904bb82635d2731f3f0f9e9cb3b92730af90b508fab45112a0d10bb8644e765b2ead8f09cc5ffc3ffe08ff057f8769c174e1dd705eb85c3c3e1e169f0f4f8337c15be0bbf0bdf8785cb8da08774d1c8a405e142b2690f1f668e6131aee28f51cfa0e5e4729b89451ce9d44199df2398fffab0e42fa6bc39055387d5c1a3e08df7a1c87f9b78731fff635882b9c104eb838d61cc5ffc17fe0bdf4a587d0e62f5ab8390fd282994187e0d4f66b0856ddf073ef311d0c6e0e78d6215cf596ca1b63d07317ad0bff87ffc17021e8905c485e243f121dc70be385a5c132e1df705fb87fdc1a1e0b0f0f8782a3c131e0b8f0bc782a0419ce1d770be9acb659ac20c0f0f9b87a8507b2e8b10bb882c6c3f56161b067d92064156215ad5ccc828d4630983d985dc82de411f21ef7057b87bd5efa21e110b30856d54bb2158d3fc9888a41295a5d98b31856d49a56158d067d85bec12960d4b05a587eac2cd61fd30419858cc1636091b0f598582c19960cab0679822ac2ee247ed0fb885e443ac236210f9885ddc2f0a0a510acc89e0d17c186d9e3588233c3c9e0b4f0ecba3ac3d5b368f36094a44a419ae0c0f55386cb662d621663050abc3642bf21df905fc85fe43cae1df7064fb336559b3c6b10b27733663b1a3c6d7be89b03de4e23f1315c885a0c15061e11589487ef43efa1661047085f3cc5da2d0104577c366175a93590ed282e942eae1ff7048f82d7c2ebe16df0befb4d64115257ed04bc82635df62155f059a9690c3ef21d79053787bbdb6b208dd449476d662cc61f15064585a2c3fa60a33065587cac9a25d359e3588253b26b3c5590b80824442d2e16570f6ba9564b8da089704c6825e5df62464d061087634ddc22b9158949f72b4ab3c6b10acb715662f5a1e6363f487a24171217890fc4821243b8e099705fb8343c161e0a8f05c782a0419da1eed798c87c35ed32b9990bbbace6514b21771058d85c6c19361fab0635875ac2e760cfb39ff85c1c3c8e1dad0ad685d4dae622d2cc52cc798d98b21fab0b9d833ece7fe1dad0ad685d4c179a17f10b8982694188e64af6b987316615d6093b05838211cc2f21e63062a82bec2df61efb04fd831ac2cd6096b0eb582f6c3d76097b0f038281c2f0e0a87055d85d959e6215e304c282f34134aaf9904c687cdb5f33e8b1061085a843aeed8996dcc9642419860c830b4182bdc100608dd79cc76e6614c617d92bdf8237415ee0d4579ccc31e4c15db399862a82ee591320af90f7c90bfde4e255632695833ec15f616fb0fd5831ac2cd61ebb050385d94157a16832c84b0c642dea179116606e6675d321771058d85c6c19361fab0635875ac2eb60cfb0f8385bac2db61e47346f9c5fc17c1be998f31855f43dd231210b896ba663ac216852e7f827a3ed33ca31794caaa642ee21d610b42827a42eb61f5b0fd5831ac108e0afb22556aa6616361fab067d8ee03e5331e63062aa226417727519217fbc9c4185aab196d8c856b43f560afb0b7d8211c18d6166b0b8987aec12f60a0705e685d9591320af90f7cb6266157a16832c8485e442de9) (ReplayFast.packedGroup 6 0x1ddf0b7fbd9942cee0af95a3287b3beccbcdb142586d9962ffe1fff05efa69143fcda6658fffa699419ce0be70b0b8345d18499a658bffa6914131e1f9f0f7fac893e4cb17ff0fff82ffd348a1f16f132c2c5c2e2e0cc75ce2609963f36173b0434826943b82089915eb6b1962ffeb4650bdc8a074103db465850a877742ffef8650477823e550cab224fc32c5ffd60ca081f05bca309550cb29013d048211def220a46d832ebe94194a16a514809e825ae0a0847052390fc43f56166b2000b3ac35f4b17ff591287c94124ad705069a90fc43e6a09216dd2a52946ef61ee105d776e97674a1e3179d2b9e442ee2caa54e527ce963b9a29e0d9d2cc7859b4adda5069885e042f561fab067db38943d59dda59c4487eac2c360c110f9873696165a17710bc8892242c360a9b0f98828443fe1c5a58bff87ffc16ce08e706738779c17ce17e70ff38285c2c2e0917068b82c5c2e2e1f17066385f4d184a0bb90f928249415f20b79047cb5c148be215e704f3834d487e21735065abeb443bbaaca50f1882b45854a0b2d6552c5fd4491217ad062a85aec3cf6c88514da833d3854b9ca50bb885c6c18d616eb0ef0672963b9a36a90f566b297764a1f710ee685e45b14adf050f98652963ce6fe510fe985b4c19960cab0ab2b9243b14b1e63062a8586c3c36091b0fd5831ac2cd60847067585a6c1a8e16fb0ff887ab43f9a0a2d0b8987c4c2ec2157d04908214dfca20a4304a4826a42e8a0ac55cc287f4d1449bb25ed12824843cc61fff062a85dc41636171b0f8d8326c3f560c6b0b35875ac11d6161b04cd85d6c19f61f0704a382dec14d60bfb0f2387cc42f020b61549282cb4145a17130f89a7215fca22b2b0b736a4962f5a1e630f56bc2142d9a15cd0f3a82055344a1713048682074ef52095304be82fa43e3a0882e712c5eac10d61fab06358586c2b760b7b0f98bc2143cea17c1364582433b44b39c5144966896572e1e057f2885b4d19098a25840582cad8b09b2258bffa69143cfe8c24f112c5eb5b84a08dd203887c7446ae0ba8ee12c8d5c10d19c258bff87ffc2c6e9a450bb3630962ffecbc54d22877fc14ce0a370f4785e7c3bbe167f6812859dd0962097904548316510d2d70504c69a183a04b1e6343e28586c3c36091b0fd5831ac2cd60b1b042385a6c2df65b530bb8877342f221ead051685c4c130a08110ff861f17778a2ca1133d6ef1614d6166b0f8d8f1b418223456e5e2c5ffc3ffe0b6704738779c2fce0a17048b82c5c2e2e0cc75ce2b4715598a0a5915c8b5c1417f61ffb0b018340c2cd61d6b285887c6c2ad65c091a2b6e7163ffe1f6760e4825e411520a594434b5c14131afba8e8e2fb31414b2d705065ab3b142c360d1b0fd5825ac2f560a5b2e04894c39d8bc6c52e04832c468ae0b1b0bc087eac3f826e32e362c5eac14d61fab0b3585aec3cf60cfb0f8d8291c2ee21dcd0bc887ab411620a2d0f31831542e26c8850bfa85d943d860cf4f662c7ffd598b0ae70f3ca9315220a0d25042cad9143b9a3a18d262c7ffc1a6a43f1065a8205c91faf2450512834942f3208590f0185c0c3dcef7450ee685e459e8a1fab0bd5aa8c43c360c6b067585a6db489cf45847582a6dec61f7458f3187ffdda8a0a2d0bb882c6c2e361f1b064d87eac18d6166b0eb58586c128e1fdb05358276c3c8e267b7c4285c4c184215e70f89bbd046ef6fe5104f37b517dc8a39c50bb885eb43ffe0b1b0b8d87c6c3f560c6b0b358586c3bb61fdb04638276c17f6267b0669be21418420bc306918579c16b2081d1bbd83075a10a09e70ae187e443fb1ee458f31912bc2e2615cd1dc887ab36c8b1dad067d82bec3f560c6b058d833ac2d3617716d22c5e45ec619a458b2c87ad5ae09aa45bb09968d5ae098a45ad1a82e9be48b1e63247e879e5e90a1f710ee685e45d08a8c4505588586c12361fab0b358211df0898c458f31a88c5208a1fab0f608211c1162091b0b35be116117616fb04d2aed243d59e8458ec2820951d0a0c217022822c415a290459244a88c3c08b1e630fff831542c361e1b048d8346c3f560c6b0b35825ac3db617db0423833ac2d361ebb04bd8351c117616fb0fb587fc5ec621ead0ed0afa643f9a08d30b8987c4d67c2085304f38356414861ec30bb2adcc417ea4f090af3bf945730a1fd3040582cac129209a90562b1616135216a905e2b4643730b16630665832adeca247ed04f1b994412ca0d490411a0a44135216a95c5885cac3b8a0ac50aea820cd7e620c0b0b1c823631d0b1e63062a82ac42c361e1b048d87eac18d6166b0f2d8211c19d6169b0acd87d6c1a8e16fb0ff887ab411a617130bb0855f567c208530f6185b2458ee15e8ce42c55f410a60be90f6185b23190b094314527d2162ee20b1b0f8d87eac2cd6161b05358a24c4cf5f8858b68822c43f22178106ac827041571c885859685fd411e9f0858f56879d43c19d0858f39875cc3fa60a330655bd9443e5647ed14cc77c167fe61fab05b591b235e0b17ff0fff87bfc3efe1eb5068b75c162f5a1e630bff87ffd220a09ed0af6877b42d7a0913068987e9c18ce1fd7061b8323c2b3e1edf043f87bfc2bfe1f7f068b85f4c2d122c610f8385a1c3f561d6b0bd585fad120a16cf66b0829dc5942a4310f0887c34129a43ed0f3c834fc3bbabc30c482d71b4d1e60a7761dc834fb220b1fff410287a9587429605057f82f5c3e1e1e9f056f85efc3c2eb8f936e5893fc3e123b18cb02c5ffc3ffe16890544a9b4416ce08e70ef385f9c3fce0a17058b85c5c3e2e0cc760e49a3cc102e098d04bca1723040b9cb97dbcae3e54ef2f77957bc85f4d900a940505fb8347d8d621e4eca02c7ffdf00a98050fabac0143fcdf8058fff8265d600a0ce6cc02f1ac519621d97580272016161e08df63588233b600b17ad567ca4be417021e8905c485e243f121df70ffb8343c151e0b8f0540875dd65b2977904a687a8501f20bb906128249416f208f90f7b82bdd9bf2177146bc82c6c2e360c9b0fd5831ac3ad6175b067d87c1c2dd6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb1b068d85dc503ca17810568888db502b81e512987205614d6166b05238a4042f1ab2e4c80ac5ffc3bfe0a67051b87a3c2f3e1ddf0b3f823fcd0c2a7e50626b67931fcb84b17bf2c7935a961b7e58bff87ffc131e9a45067369f962ffe1fff40f2acb94194a16a5148085f4dae0a08470523877fc14ce0a370f478263c2f3e1f9f0eef859fc3cfe16ff0f7f82c5c3f56166b34308586c3f360a6b6cf285744594232f70658ab195c44a1eceecf2c5ffc2ceeb74904bc8263411528868f8f2c7ffd03ca1ea5055285a25ae0a0d177f72607976cca0adeff72c5ffc3ffe96e5793285a24151249f105b38239c3bce17e7713265b963ffe0cff057f8769c3bae170f0b4f8337c177e1e175c7cbb8a4191208a943b26cb962ffe1fff59b285dfc3efe08ff067f82bfc3b4e0ba70eeb82f5c2e1e1f0f0b4f87a7c19be0adf05df85efc3c2e79135c7cbb8a5ae0a08a9045a82afdb6ca87650b50bfd94738a5eb10658a0395b84a3cc10fcd60396763224feffb2fbd9411ba24ff0f1ea83a3decb97650fd585eac4cf60d1b04b58296c4a6197658b0d82ac4196209f1413261d9610ee097904c6a21a3b6cb0bb9057c875e43ef208770bf7b86c416ddb3658bffaa915384af2655b32a999417721f256b82abc1493e243f17ab2a69143cfef164fab2c5ffc3ffe0b6704738779c2fce0917058b85c5c198e0cb5040ba25943eceb2495ba4625962ba2c5a4f8b2c5ffd348a68610eff8299c146e1e8f04c785e7c3f3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f0d6b8ab045571f1d715fd0a822a415f2cb15067f8769c3bae170f0b4f8337c177e8869043b72c562ffe43f124f8bb454d0c29a450eff8299c146e1e8f0bcf8777c2dfef6650b3b7b4563ffefa1505b38239c3bce17e70b8b8331d10d21f66d28ac5ffc3ffefa15630aa045416ce08e70ef385f9c142e1e17058b85c5c198ef1e553f2831357389c115dba4bdf93022bfa15430ab18551c2ab8f978f2a69151fcaa7e4c70ae0795f42a8615630a822a5742a1ea57f7271857384a0bd6c30aedf943e1dfa15f93282bfb742b90154d2285ad419fe1da70eeb85c3c2d3e1e9f066f82efc2f7e1e3f43b285a8503cac8156a0a8237449fe1e3d0afd91e843f561f9b1e1b75057502a1f9b052d87eac12d6) (ReplayFast.packedGroup 1 0xfffb0254154a16a519e89e44d65ca08a966b09b11c2ffec095055285a9467a279135972822a59ac29a452438702570c2ad7055782a29154a2a0bb904528329565ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), ⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [16, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 30, 6] (by decide)), ⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 15] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [33, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), ⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 33, 57] (by decide)), ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩, ⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 35] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), ⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.upC 60 1 [44, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 1 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩, ⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 0 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 0 4 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 0 0 (by decide)), (m.bitC 43 0 1 (by decide))⟩, ⟨(m.bitC 43 0 4 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 0 3 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 49 0 2 (by decide))⟩⟩, ⟨(m.bitC 49 0 3 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 54 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩, ⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩, ⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 61 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 3 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 0 (by decide))⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩, ⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 2 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩, ⟨(m.bitC 42 1 1 (by decide)), ⟨(m.bitC 42 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩, ⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 2 (by decide)), (m.bitC 53 1 3 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 61 1 2 (by decide)), ⟨(m.bitC 61 1 3 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 65, 77, 96, 121, 131, 132, 143, 155, 158, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 5 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 131 ||| 2 ^ 132 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h5, h65, h77, h96, h121, h131, h132, h143, h155, h158, h193, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b48 b60 b65 b66 b71 b77 b79 b96 b106 b107
