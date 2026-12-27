import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 48929945329673)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 1482805)) (.fork (leaf 64324987412501) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733)))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 103915996881045)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65425170161687)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135802505322647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120437257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107668906181) (leaf 128107668971721)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625501773))) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (leaf 130306960629901) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 52232238784527)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 65426781003799)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415255) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568856)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 141302345490649)))) (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (leaf 66528440295513)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4276503) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4342095))) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522461) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))))) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x40045eba3ffcb282840c04c70263c09940ec703b281df81dfe07a803d483d5c0f620f6643da03da81edc0f6f24a783d69aed48501028101548154c0a9f03d2b3bfd9e5a088e2b0e0131816f405c503cc361c91ebed44c45c3049247ff964dd08ca049803b083bf80f208f2603cb57de87ff9643114be076a076b81e180f5407cc07cd03e9c0fa88fab03eb01f600fb2592624a78f9e82bf13cb41e6e84c603481647c4c2d64521b5e8694035d013180a54050604471645914b5498e0f8488df5bfd55ae1f84217281e6e852a2c86a296ab1bcf8d03e1560e916f4590643b201eb00f715f320802892647ff96355082804480226022680942076e03bb21de00ef20ef703be13e21b1e8494f0ee105ca02e283b191dce86900295098591b5e86d9436d32fdd0d280d2e0697810d81a7606b2035d035f80dd206a50358837380d7211bb026302d18140c530603b4a296a17241005124c8fff2c522105808d408d603b001e240f228f2703ca03cb81e5e58a542e5017141df6878e4348014a8140c5690530b236bd0db286da65fba1a501a5c0d2f021b034ec0d6406ba06bf01ba40d4a06b106e701ae4237653060783a141814b45542293b8782a4a78f17ac50a1fe4140d5dbe1ffe589c43f121f940fd15f7a1ffe58672c4ba1908afbc3fea1ffe587e07fb83fec0fc20fff04e395fe81faed88c0283588587ff814900a5c0a5e03d0a1a40140d52760cc40690050303ffcaa5807a16888523cabf0961ed1ded5f7ab0f28fb6afbd586c24a782818aed487ee43d221726b474ca704d40269e215f040187c1b2d0a0b94494f03f601fb8140d5b7a0bd88cdb47ff82ff80c540c5b062f019f01dde0fc707ff01ff1098c585742e5160f27d943d19140c569064a783f690b8a0b4607f5a1a404c2c852a06d7a1b65111c0506034a034b81afc0dba037481a941b9c11bb293b83dfdaace49bc0fe305ca03110fda82f635f74b04e8bff0300018a80ef2079407e383ff8afec0f4664a783f69088c09c7029701418140d49061ffe581d477503c7c0f640fbf03f003fbd1fec4c23af950fff2c05a1d980f000f5603d603d9d0f70577e6bfb014040a04079943d3213180a5c044522654a668200b6009082c0789079715fd8929e0f1768854e9387ff95fd41ff407e103f115fd80f42d7f942bf4a6987ff93b61088c3f5e121d5f360802d7ec420a01db81dee57ed64a793cb43b855f60763410050bd8d7e342af01588158c07ce03f41253e61ad5f38afc08fceafbd57de64a787ee8503576a83b203b6c0ee80eef2be74a1087ff95f350edc078903d603efc0fc28fc707e70281ab8c415fa77fc295ebe5c281abbf4281abe4d253c7eb43ffcaefc57c02be1218a80ef00f27aef95690461fd7bf83fcd76f8200b5ef1082d5df60bd88cdb47ff95e3517fe0c5b062f019f00ef207fc43481253c0a54261647ed21b651a5c06a508dd95e88168c5779044701418af3693782099055c055d15e38168c4bac444715e4c0802ca9b437e2377c1c4e0e5e04eb305ec80e4376d0ddc0e361adb929707bfc167a5d6419881ffe578603bb01a40929e052aa91b040143481253c0a540c462a0421dc108293c161ed72cce0f295dc60fc807fe2b878ff78200a2adc97ea8ddf06ef0389c1cbc350a7fd5494f277f8f1787ff83ba81e3e0fef47fb15d850ee80f1e03d883efc0fc007f803fd1253eb47c1001aeac840c03bf03d5c1edc494f07ad33cb40f30d11bad1d0bd76b9122fac190c0c87032201de80f2a07da07e795d28929e3f6e0d204c1845bd017280b8a0f4743fb214a80cd086e146e321b910d280d2e034c8351c1b4c06de06a30d7a5086c4cdb02630141814ae572e292ca30fc3204fc500b3c07f25d2890aa089748ddf037e0383c1c9c0e7f25a388c7820035c610810040a076d9253c1dbe86620348154b2b0142f5dae1685f403c901f90ae1e07a264a793cb43f65253c0fd8d68e42e4cc4aab7d21e141f3607ce2b4835bf9121c494f07cfb442c0d200c46029553b583ce3253c1f3e85ca9da756f442bf12834929e855e031156a6820021249adbc88170233023380f100806020303c59ad20d6e5077d217288ba53a4e138e56e1434a036bd30b434d81a7e510da7b756d942af01f71a2160690aa7b56aa461f95adc1f6e4cc06b6722438138e06900331014aa9e141e79098a26164348014b81b5e86d8436ca1a500d2a0d2e0359035a81b9c0445028310e15200c85e603ac277301bb41b1a1ef556b528844cc0a77fa2de80b943531429501a40188c52d542630141814b54cdead208fb74348159baa9b43edd0cc406902b46b59b80a500524029483ce91f0e84c52b4922ab80ab806910803311c00eb49f4306efc3fc828302cfa456d5a32b44c1a42b27c1a42a9641a42ad7c249909420765a009069007ff959f108ca0788078f01e411e4c494f078b22d189e5a31c8ac310401449323ffcacda8416025001d801dfe079143ca1253c1e2ecf2d077da14aaad7c17b119b68fff2b2ba2ff817fe0cf707b501ff1098c494f07ed22d18ac3085240295014a40a500f46689601f290a0d48f61ffe564c43ba01ec40fc00fef47fb1253c1facd52e6795552c87ff958a0ac3085242b20a3d5c1eccc94f07ad33cb40a541e62ac66d63a476d8d9941dbecf2d02950762ab1c1253e881415fab1ac1418111d498e0cc4552caa6d0fff07fd81f8894d2857e0331154b00a5207a144470141a91e43ffc1676425f2b0e1588094d285a127810fdf85a301688929e4f510fd30fff07b33253c168c3d6a1ffe560c2b00a1df81eae0f6647b51253c1eb4cf2d0331154b03cc410011ffe0408076d83bad1dde066224a7954b09420cf2d0ec555ff43c455af8200212491ffe55b745bd0f57423bc55ad6ad7a119808d0078503c823c980f2c0806024a15028098c05ca078da3be94c18a86218000e821707a8a9e0370a1b89086c0694034a81ac00dca0dd6034f035980da055b8458b811484340bf0d2adf01e0509d805040ee609a804d3c55bc107aa37d91bb40706052b8336d91a4d5bf453d033e96286068520d325ff1e0d432c1439063e86ef2377c79b855960f0351f60f190fff2ad7a1e140f208f2603cb1253c9e7b56b60cc556ae0afd44360cc44a0d07ff956390abc078907cd83efc0fc28fc707e701318ab3a857e02e082cf987b43edd9e5a0b462a0503ce90fbc85c0ab271f7a4370a1a522154271c0a0c088e1f18a295e99bc17b119b68fff24a7954f4138e555f45ff0316c18bc0cf7033e01e500ff88fda6abd022381e8c852e02835253844701318168c05062ab883fad0b8a478642cf4edb82e00e8210dc2869403728375873a807f16ab3910a47bfd1e010a8c04de06ef827f91bbc071a4a02b7d987ff955681e2e0fd747eb553787ff9555c0f2354fa080289266a9f211a811ac04a0079781418111c4e9345bd017140f1cba08452b81b850d2806e506eb1550888521e0a09bc3379439030ba4390d54b2a9ac3ffc0f1407e243f281f71aa594482aa59243e111d458e1ffe09c704471458c0f42852e0283524187fb148447eb41001124c8cdb47ff824380a54549d45cd02e780ee807b103f003fbd0ff00ff6067583f5999968b7a02e283f9d997054d30dfa8e821897611de23a50c00089d04a6a4370a1b89086c0694034a813180a0c06a80358035b81b5e06e506eb01ab01acc4ac212270295c89748ddf037e039a81d3604644463a227808b454ed6a262237c7c2c84297cf90400424922f5da9a854dd5f0b3527908520608048b213d111b60a96029d01269a89c25baa9b20f7b685509179270d5295189e05841bfd8e9b07ef510a4276430fc0c400621130b32f681b5e86d8436ca1b6997ee8694034a834b81a5e0436052b8355c0d6406ba06bf01ba41ab60d6a035281ac41b9c06b929aa846ec489c526f026302d180a0c44ba46ef81bf008c888c7444f01168a93c54a7693b84ecaa52827dc7bdc137813ac871246ed01bb06fb23e9d1fbd43da08010bd747ff9523517d40eee07d701f900ffc0ff743f6331290b8a0a57026301418111d499208008bd747ff950d5131e04c80264813281d8e07a907ab83d991ede0807040703d69a8da4eff45bd07e081e9c8a5a2a39a10d8a21e511573cb20114503912e91bbe0e0f083c44b8861f95189a8cc91bb46a3a1a500d7544729dfe8b7a02e2951307afc3d3914b4545a044710ac516f405c52a290f5f84bd124f00a0c088e2158a2d180f4a85c59f95544c07a722968a21f51360bb8339a0a0d496a0924d11c446f8326c0d748d7646bba1a500d2a069906a381b940d4006e20369024590cd088f6065782d9c09348ce642e88b5787ff9502c1ff60eeb07d501f881fae89c72a07298591b5e86d946db21a501a5c0699069f81a940d3011bb2a0d210d89d268b7a02830295ca4dd4c12a830d40d927b0fff03e4229680a0c088e2749b33ac9fe2526e05bd52b9a88622de8111d3b62138f50220b8a42b59d270400424934f0908920896076b03b6c1dec0402020283b7d098c0b460283022387c628b7a02e283b99a7b48a9e052b94f911b5e86da434a034bc1aae06b2035d01b840d723a0869e2218840a12a01e4c2c313446e3a34bc1a7408770bcd03b399f94ca9210eec65214ae53cc130b0c4d123bc0dc74697834e810ee091a4bcd0237c1d9ccfca0ed10daf436d21a501a5e06ba035c913149f7c076857e6526f82f62336da76a8601067b01fb9098c0b4602830223884ae8b7a052bd294826314cd8080285ec69c7a1588158c0ac702080209817ec0bfb03ee330f56504088e05bd14431a5748daf436ca1b690d280d2e06978295c1a7606b2035d035f80dd206a50358837380d721b1108dd94c183e25330116f4510c695d230fc1b5e86d8436ca1b691b6c8694034a834b81a5e0699069f81ac80d740d7e037081ba41ad406a506e701ae40d3011bb052b81418a6a8533703e2b4cf58f880436214283de978de84de02a30377c13ac875a0389240181bb40abb471d01c800a6c05081c13a982d66f28656023c019a1142c245a87b2100214b45337299ea10d8a6840f7a64cb81bf00eb410062446a2cec118e84644d8d237680b3c394d0fd33c6f426f1250c401e05469dbd04005be72123111b608de0d8c31278447530484932336d14ce0534053501f381f3eced345bd022380a0c0b46288634ae9187e0daf436ca1b690d280d2e0697834ec0d6406ba06bf01ba40d4a06b106e701ae42376530607c3229688974bbe806ef81bf008c8a4624389238991bb406ee03900613d09c03af00a41526f696f244e87ff94b0ca5aa510c695d230fc1b5e86d8436ca1b691b6c8694034a834b81a5e0699069f81ae81afc0dba037081ba40d980dd70352837380d72069808dd94b580f90c4ba46ef91d051ffe478007efa167a6b752f7097448a9602a00150809d80ce6464ba5fd82e2d25a820022f5d157c056102020203c1f0e88df064d816b11b3e86d0434a01a541a8e0d370350046ed98043ffc99d64ff1295ca46ed0d4a8d2e036c94adc4c2d44321ffe52b6693087e1a886230fc4c2c8daf436c21b650d280695069701ac81ad40dce07ff912e91bbe06fc293094a858f000fdf42cf4ce487ff81ef91ffe5299267183f7d0b425010a4c10fff059d81678a02047331fbf05ec466da3ffc191c0648077b01e580fb20fce07fda1e910b8a0fee4348014a8a2188c3f130b236bd0db286940697035f80dd206a506e7046eca4ea07c16893a2a5a939ce0a509bd362a65168a87067323259f2ac237ce7ec3ffca4d684c61ff70fff2934213187f7c3ffca4ca84c61f55478578cb525c667593fc4a22b3fbe080285ec639aa377e5af4bf79187e0b460493312e98f880ddf037e0383e5c443ffc121c52452926218a80ff051281fef0fff2920a3b681e1e07cc03f0a3f1e8b1c3ffc0ff40ffe28940ffa866da3ffca45a5223a4790509a44d0fff290893a4d16f405ca05c703bac0f2007d407d501fd10d2051b042849445e90dc336d1ffe0679077b01e580fb251631ff70cdb47ff9486d19ee0eef079301f580ff885ca288d21a42884c3ffc99d652112749a17281f5444ba65468377c0df9483a0ee80f1e07d3d11387ff93a4d16f405ca05c703bac0fa807f4434814761152e0a9b07ff947c0a3f285851f06a1d291bcc06f22399d1f787ff947d41fbe859e9ddf05a12397acf481bb4071285ff0fff061f898590c420daf436c21b650d28069506970355c0d640dba06b50375c0d620dce28df83ffc0f7c84ec23c00f3590c683f7e1ffe51b9461f898591b5e86d8436ca1a500d2a0d2e0359036e81ad40dd706e71470c0f7ccc0e46ef91e0093783f7e1ffe44ba46ef81bf0865e8b3b02cf06c691fbe8dda8e5f0fff1d042c0000dc28694037283758a0b244290f7d0fff03e4214a019360a6e0262146540f7cd1a618005059930b236bd0db286940697034ec0d6406e1037481ac41b9c06684276032bc19cc8c671ae0a5fd820021249a2d64a8d2217298591b5e86d8436ca1b691b6c8694034a834b81a5e0699035d035f80dc206e906d381a941b9c06b9034c109bc850a8668522702069195e0a1a46732235c08e00c670340a247909348b4f023c02599491c32d80cd086e1434a036bc0dca0dd6130b4429a8aea1728a240512b2749a3efe88ec1e900f40079c079d83ce81d8c0efb2749a1a4016f405c52260344c50a120528064d81318168c050627e4298591b5e86d9434a034b80dc206e906e7019a114ae44ba46578377c19cc86fc039201d6819f60c671ae081191200c0f3e52f9c4c7879b22968a21e511502834fbe84478f468493212841d8c85ca9d27049242aa214e40a74049a46732177248bc3b780f1407e8a2330ff6a2270c9b64db057e9e0742a18f0d4c3d42e50f3b855b933ae144415709fe2401a1ffe0f1f27908fef87ffca9c855b933ac83c42dea77fc14aa87dd440e7954223c77dc167a78b41318168c05c504470141a5c7c172661ec3ffc1fae87dc07ed03f581e2e07ee9f57066203481253ca142d0f503f74fb282f62336da1b2860106470192019ec088e026302d180a0c4e9342e283fb9741086e1434a01b941bac0a57221481f0570528721439121bb81bbe0ddb9d2d040142f63431d0ac40ac6056381f380820082605fb02fec8976088e02630141814ae1b1112ff87c4a66021714124c8cdb428302238098c0b462801a14d014d40a6b024f019e01f4cba084370a1a500dca0dd6052b912e91bbe06fc071b83a7c118ed0a622148f7685eba1964195e151517df04de04ff222ec7ef21b1f36890fff07fd83ea80fc44a69428302238a0f4d02306d7a1b610db28694034a834b81afc0dba0370835a80d4a0dce066b219a923760c9603260295c19cc8d0e0657019600c7c8554520e813c0897489f606ef940283df41418111c4ed86811941b50dbc8d2e06e3033590cd48bd74e6f219311f0c3ffc169c0a57282ea1b950d2806e11d04033596b3a87f4464d82cec0f90c4ba46efd04887ff940bc0fe8d05766072377e805410050bd88fff03df242657c180b3b03e4341211bbe0dde071381d243ff2be0d96b7040145eba1bf0118ed012437621bc91bb40de603890396c0e943e0d04eb2275d0864099b1e612309c0af20bef4587219300c64056429db05b22803a2e5d0dc286e2473da1a500d2a0ddf035a0359814af40621ffe055a1e32a383d99d60ddf03e421d246c803e0d1e3787be87ff940280f7c9099459d940401ffe4735a01106ec4379237681bcc074a1f069b1a87ff91e006ff63f7e19ac866a51f99f6083bccf888348014a823bc1bf52274046ec89da8436028313fcd156c10065d3a93fc44bfe4fed0f8d4fec452d4fbe83ad333a475b512e921b73f420b3cd6da9fd435fe1f1d049244932e8210dc2869403540295c89748ddf037e0383c1c9c0e7f03a28231d08c8cb47422d012b812b6094727c6a2aed093485da053fc2a2a25d2377c0df80e4e073f83a1a3d9d0af87c1b2e960a0c088e0503113149f6a079a6217214900a500f36625d333ac1bbe06fc0727039fc1d0c074503ad47b3a15f0f83414af2d3678be07dc07ed03f581eb60edf0503133019f4e8b3b02d14f8e85bd13e8d1f563c5f1f3d0a061eae83c580fb80f9f07ad81fb01dbe4f8a4487013180a5405061cf1a40190eb48ddf06ef08b987ddc3a75279b07e9870781d1420f017a6368c069092350401449323ffc104e04140224011301134089b03b083b5c0eec8778077b81df09ea68b7a27ac93dd10afcf17e0ee085c502e503b9d1d8c869002950e8213f0042af037221a641a8c4a6a421b0131808c2850606fb237680e340a06052b90b90789e07695b200ecf859d93d58168c1dc20afc05a21a368772a4a793c143b853d211dbc078a03f281fa00fb8cc3d42e513b6c79dd3cd908ca076103c283c781e4c0796078b33cf50b944edb1df54e9362e922d18098c42b51f842170078dc24990d2021a02795a12800f280f17676d83bed0b9404469d2706629e5305c999974f2607eb13b6e48d53b6c9e184f1f43fc83fd80f4085ca99974f1645bd017289dba079c1ace21490111c05069dd14ed32787a3d19098a044605a30295e767d32819d2684460f490926425081de40ef80ec642e50111a74541df0111d3a2a0b933bfe1ffe0f6703f14efe84474e938348129a5434047d707ff81e859dec04469db50fff05bd02e380fe8b59c454b82a6c6ff6cce21fc3836ed19cc869503753f86a76d93b80923485ca1ace21e900a5244c4923305c91a369b4686efc83d82e503d190a54d6da94d2857e07ff81ff01ff60fef27450fd787ff83ea91f5e0fb69b390f4662fc0271c0a0c4ce410d00881821124e995f89236e91b768dbe434a01a541a5e0d5a035a0365c1b5e0dbf037281ab01acc06ca0375035580d8206341f60920789d448a97029401f298ea0903d5f458fefc1bbe4a64437e0266c08c8889e2dc70bd75fa7088297c3e37fa033522a1c56968bda0cb90f7f674b2377e74a41bf01c1e76b609bc415e19b68fff2745233d80ef80f2f07fda2d18098d095e1ffe4d8e27412297c1dae078603ea3306df20c3ffc9cfa8ef70797130607fd43ffc9cf087780793930b07fbc1a400a0c0a060200a24999cc6844c044d0103814ae4e6a66f92377c0df8118a08c48df6437e237681bbe0e8f26dccdd187ff936649c4c079003c883d981f5407e126cea377c0df80e0f052b91d9c1ffe0fdf672801e85851129f61ffe052a1e3281191118eca772714a30fc4c2c8daf436d21a501a5e06ba06cf81b840d720d9e05a702e189c6c05a42614b38cc0ac834a90f910fff23a001f210802ca9b6614a1bb1108e0dda038901ca413ae84d50ae50fff23be8ff843fa41005124ccd9f4234811a811ac093f077f81e24103c0411049b824e89bde0f1a452b93849200c875a46efcdf28331117894c2c8daf436ca1a501a5c06b2035883738098c4df246ef81be80df80e4e074301d14899c04644463a17a9117e85e157ec8227809f20685055da13b019cc853662870e27072f01d263ab42c5c098c4de0480321d610eb28dda0377037ac1bec06f902322231d08b2bf62117f4dd34292014a00a540f07477db0be92f9e8e06437701bd81c7c299f08b34dd002cf4dbe9f06cdc4861f8295c9b764dc446ef81be80df80e4e073f84365118eafd5363905ec472b039783ff285894613057290d0136b46b3a3bee9b728ddf9b6105ec4713839780e923e0d02c42162513ac8adb7c1d0dee037e109982324247d2f9e870247032381d1bb406ee06ef81be00dec06fc022ca231d9b1222fe9b384c1b7c630dde9b21078503d483e6e665c3ffc0ec00ed60775b261c98363641212fa30fe59e439780e9333261ffe0b3b26c422d183c8d1e104eb414ba661c28181ffe4d8445a307d487ff9336c168c0ff7077581dd80f200f6607d501f840b42069007efb33889ae085240295014a00f42ccec0f914cf166724d398200212491ffe11bb266801ef99aae05544537814e009348ce645dd0ad790cb00665066309138927abdfa040d2f8580834286e152c0a57225d2137813ac8ddf038921d681bb40e3a039001420704e865626a0833994a628d0f0333084e94c16bdfa7c2d0cdb47ff833ec192e0cfa4334232fc0b801fd20800849245eba4224434010831bfdb25386cbc8dba46dda36f90d280695069781a681adc0dbf06bb01ba80d8205062679a46ec0b8023e0453f82a5884b6244e052b912e91bbe0e0f071b83a7c9a084cd946732c3f9192e05d20667a28690934865c59bb81224083c096b030b0185410bc206a124c8bd747ff831dc0d0a066e1298a2a1c64e88c9a03df2251c17de84de04a32309c08bcfe261ffe4a970f430fff03e4326780f428a5b02834cd78707a1c211bbe06f103a487fe57c1ac46e93ee985a1fff33460dca8dce434a034b81b7406d9130b37fb87ff82d187fd435d80dccfdb6124cc4ba65468377c1c1e428832d14a5c0f7d0c7f463303399150e4a310aa94cc066118fd69f0692cf90b1285591f3622b798dd412450e04cc0185670926466db32810a680a6b024f019e0996e3e7e188d165699600f764503931280f38c5d10262cbeb827c930d00f38c5d10262814b8168c05061a60a377c0df406fc02322231d94ee4162092106902630a2cec168c09c7026313179155c0558055b015700d240691080321d610eb2875a475b23add1bb406ee06ef81bc41bcc0702038901c600e980e36074f037780e920e2f0384931ec0f3c9f43559b4c6202d108b980fd2b3a11bfda420c69a6382d06dd236ed0d28069506ad01ad00dca0d4f06b301ba898ca8634240f481f87bd2f1bd7ef2fdea187f0bee9892cc4a02954c5d852bca9e826301418989e8c3f052b92a79200c875843ad237681bbe071206ef01d2617dcfc217ecaa3ef117312651adad30d260b531150ab404c5260d079e9f2081e790a5c4a9e4222814188bf018586ba7040142f623ffc0ac40ac603e701f800fc484c67c734c182611930b097f0b65605a312f6d0d2130ae1f5d2fe2984c052a98490589654da410872dc46ed0b3cd53a0b3d2972124c8cdb45cd02e6c098c0b4625deb30085e7c1568156e3e7a97eb07da03fd4bf8a60821f380fc03e4f04470131a4c7d2fd0111d302e1bbc07491f06bc6e84932336d97fe8b9a05cd8fe2098003f8265dea3a1d50e6f836168cd6427c82855a055b841e11c1e8ddf05a334c182633e419be72236cdbfc2ae9ae74249919b685340535819e01eec8a071b2b01318168c0c77052b912e909bc0ddf037e038dc1d3e09fe431d2fde45c04ca9b48210712a12dcba2a38587d184932336d17340b9b03f001fe41fec0fd64623098591b5e86d8436ca1b691b6c8694034a834b81a5e0699069f81b841af406a506e701ae40d3011bb25dd02238168c050697650b7a02e283f9d11f40cb6251832df4852e19a28be48e8743a2a37681bbe06ec967d05ec45ff02ffc0fe28fda61508223a37142d18111c4943969b0492530b236bd0db086d9434a01a541a5c0d3f06bf01b841af406a506e701551207e0a6f06732985424d4249914ae44ba46ef81bf01c1e0e4e073f83a180e8a075a0463a1191200c4b47449b0256c4e15131e092488df25ac024591a7e86a04350a1a500d2a0d2e06a3835680d780d76036101b400dd406c01f4b12d81152c054202a0909c819cc849a5f19832780ba297e27d1c1bb34c350e2703a487fe513ac84d4026aa6ec846f824598f068d3f4350a14e00d280d2e067321b000cb12d2e4d40269e9685054023c1a40fc14deb676124c89464547025d88f562aee78de8ddf037e0383e4a3c1005966c17b2080285ec4447041651bbe0dde0713839780e92f8a2080285ec47ff820b8132c099703b301e001eac07b207b3a1ed80f72081f020902fdc0bfc4ae0461f92ba4124cc94f130b23d6d1b5e86d9434a034b81a7e06a5257822de80b940b8f02e281e650f60b5e9421b02d18098c05060274a1c491c4c8e27438aa37680ddc0ddf06f301c181cae0758039501bf00e8a073008030231d08c88afb0587215c9164c0456086b05e985a312aa90ab2055a1b268a489219213a60a483b9564a7814a80a5004c507ada3d3d0b952a8a95b6494f07ada2d1814af2aaa16f44aac03481253c37ea11de07ada17280b8a079943d831d283f0004c61d04312ec93ec86e1421b014180d2806e506eb0295c89952aea080088fa1f3e2237811be081a4507010a9f0c4295c36c487124713a37681bbe0706037e03938118ecaad4bfa110a43d3497fc7a7cee55929f1306954a855c034901a44929efb56954004c602834a2f84478a80c275413180a0d298a1e2e050694cf088f0f4304644463a91896c8afece121c4a85459d8111809883f8b028312a34092084826bed07024382237680de206ec074781c507c1afc6694de4a820447c77f82970223c0b3c3f93028301191118eca770248a12417f9076620e04870446ed01bc40dd80e8f072f8f835fd9d0a211c1e8ddf06ef0c5823b4c46ee4fb43ffc929e3f5e0cc528be0f328445930d04451fc289cf886ab29741eb6be4e461fc99583143e4e8249218d018fe8dba46dda36f90d28069506978351c0d500d8606cb81b941bac0d4f036501ba80d824a3c454b014e80a720ce6424d22ee86466045c04b72167108f208f60af1049242aa22a18150e3f2e424d2339908a205d204ab216a42c8c29bd940cd9b9be7527bd086c49f1020021a40944a840c07ab9253c93e83d6a17aeca1f45f583f3c929e49f41fb70bd7650ca17d00fc8494f24fa07ec84471264c94224a1465090fbaa4a781fa50b44de72162f282a0800840a24a78edf82002205c929e3c5a94068eda07dba11140c440f3a45c3b7c7a4a783b7c088a079e42cf127f0170cfc224c2c8daf434a036e8140cc9ae0c69266e0b80366e12350b461a6024de1f3c41eb0929ed93693d487ac24a783d6d168cfb0e0800c9e4420603d5c929e42b11eb5499124c99275d0f980fc603f303edd0d20062224ec22e1c140d129a84d03cea0d20494f03f603b7c1e2c0fdb07cf0281893460f7a64e3a14a87b7cc8df43cf230fe4bdc271c938849900f3d49b6461f898591b5e869406dd126ec0fd2859e64d705a21ea42e9691bbe045439a13f0864ca042a07eca864046dd236ed1b7c8694034a834bc1adc06e506bb01b04934a425c0fd33f1d242a87c5827c8f7f99330852a02cf018d06b6ca61646d7a1a501b7431fe92f41e7a1bbe0dde862105c27e113f777e11055e24a787dc82bf498da4ad325c8200b26282f6410050bd8c2b142b102b186504663e162f1cb617aec97a42fa02fa81ed607e403ff019880d20494f23c387ec859dc3138200325c90818098e07ab83dbc69ac494f1eb5495424b4a15780f583cde1a6b03ee91f6e8b3f69d1040142f632589132e494f07ada2d1886ad257492bc34d624a7bdfea4a7c295858b925647d3c8690870b040142f621588158c494f7c7305ec4300818081dec0fce853f057e92770daf436ca1a501a5c0dba06e706c91bfdc249908c89e1644adc8d28557040190d22447003ad28b99e384293d9bf42a68ba1c100117ae8fff033101a400c44424244c70263c099004c9026503b1c0eca077e077f81ea00f520f5703d883d990f680f6a07b703dbc17cc04c6248d81e61170e0a06028344a696f84471a488490f82941232479b41b610db2869506970375c1b9c122019cd05c178bf0edf03cf23f681e2e0f5b03ee01fb81f3e077007cf01314140c050604933237091ce8ab6080321d610eb2875a475ba37680ddc0ddf06f3037d80e0406f906ef01c24652a3ec545bd01798118e9dcc19e9022fd126c74620a5c48df247122de8088ad3527e10c4c050d03a088294814a091921f16167648ce45bd123540a5c325c5950be7888032fdb165421d6a124ca7034fc309c284a34271c0a5c04451f778401a41c4249919b6c8b145cd02e6c0f620fbf03fc01fe8916c0fd6431110bf00f4084c51e2fa111416f4286387f944ba46ef81d14168c04c60bd347bd0348121e8098c0bd7645022f9c0be80bea03c901fb18552062203d12e999088a0b7a65bb040045ebb2235131e04c80264813280efc0f6e05f303d690c444891429502e1dcf341e61088a32dd45bd348185ebb21f10c44488345f583218190e064403ca8b7bdea3d21e590fa0f3a42228c97116f5129a170ed33e1fb60fb790f343021dbf47c7078b12155086c22e6422281bb11bb68dde43cf237680ddc0ddf029501c941c6c0e0f071702e18080084924277109e413b411bb1e3303de92f34a61646d7a36d96f9c8694034c834fc0d30de2e0bd8c80b42d101fa509dc4279031a120dc1ef484de02a3120f51bbe0dde071381c8878dec38944e7a1864794ab82946ed02879172c383c1c5c0e37072705fd1b26510e83cf413e418fe8dba46dda36f90d28069506978349c1ab406b406cb836bc0dca0d4f06b301b280dd40d56130b0fd8c903c481f221a079e82954810820021249152c053a029c83399571c849a465701a1808b814e959eda216c2ce4882928c20a86067331f59893d1f541ef48cdb63eda30fc4c2c8daf436c21b650d280695069701ac81b740d6a06eb8373836348dda219781bb00e0c0731074781d6018fe87ea5f8ca319c0c680e264713a33990fd286ee06ef81a1474a23f6b439501cd01d7406fc067d2171008c885d5022a36d98e5391f61121d10ea0f3c852a6b3b05d27d1b05ec426f015184d4c853c0f0b2377c1c4e07221e37b0e25139e8619050f382983110f17d16f50c060e4a8e4e46ed0377c0dd80e8f0713c2fba25d2377c0df80e0f0727039fc1d0c074503ad041e0124c8cdb63c8a14f014f40946467d22efc168c42b144470231d1174046442f4a2e3c0b8a2fd5639ab1cbd164c0ddb4379237680ddc0de603890396c0e58074a1f0682c3913ac84e115f70926455db131d151c094645d702d18856285e942e2afd9a1c2c43ca37107f1a2640e0f8be20712847d0150022dc245a0b4294021ffe47671fbf0fff206681e850a0c476f1fc58b6d47cdc8e5b472fa37680de2070603823a608376237680e043f8b02482ff20248c1568156f1d9214ae050623b0ad3051bbe0e0f78cb34c146ef81bf08e6ac72f4379237681bcc0712072d81d280bd8be0d02c4a162113ac856c7c1d04904248a11d011cc3fc8137fbf9788dda17001a8e86940370833590cd48caf032ca3eda14287be87ff8326c0b7c06684537032d8489c0a1a446b8237c09221e860df80e0f0200a2499118eb5aa5f2f08c75ca6af97a39511b9d1f371ca60f531b9e8e1646e74493212880938079c4262819880d2045f0461f814b86b040491424821418080285ec6137115690b12858846ed02b5c08680712138fa275913ae8c3e79850926466da24388dce84a20533829a8093806762374a1a38156c055c055d034988be08c3f1ad3a377c0df829210463abe5d08a8456946ed0387c0e240e5b04eba162515ae056c22af84d882630141a2ac51b95156ed6668dc635486b15055c6b3305ec466da3ffc0c540c5a062d818b818bc0cf7033e03bbc1e4c0f6a03eb03f1c1ffc05f902fe033a819de07fc4503013188bfc0f46631f9195c8d5845ff2361a18a232041005124c86900295014188d4eba51082622f590bd48ddf02eb025dc1bbc0e56072d03978128cc6010383220bd1bb40df68061068e0557015701a4c052a0200ae944169c459505c30477889d01bf508dd913b58cdc8ddf06ef037a80e440e6f039e01d500b4a468e0417a2b6808a80b2e49e02f9782002213c10348837020d0245908f04684033081380523c16c80af40b76432b019a909c006e143712371910d68694034a834b8117606ce03728353c0d800f7f42d20f95c62d64fee124c86fc07078f37052422f974463a3dfd113c0456022a0251909600976083d317c911b6053905cf868cd12ac8a871a898d4f861f919010ab8261646d7a1b610db2b5a7434a01a541a5c0ddf0359035a81b9c06fc1e6e0be5d118e8f7f422b01150363ae45e0a0cd6a20a480559055b01558155e45ff230f230fc0802904c5d288377c17ac8dde03888389c1cac0e5a072f017588c02058942c4220bd80608b260435037dd0ddc071904f78296809b013a60802892648262e9441bbe0bd642f5237781cac0e5a072f017588c02082f6018237d91bb40706038d0e45c128c89ff05df03dfd1fd68b7e03480f83014b41f2a804c04545f2f0ba784cb052e22fc014186b6804905fe7849183762a1b0092084915fcca1571fe442f3d15742f3a8bc48a5f03b501e180f540f9a22682d479157435ce46ef837781cbc07497d2b45da43c501f38111c42955f2a22ae8331ad73a8b5e85240295014a08ba045cc62e88fbda17a4223c77d4223c3ce41005124c8415049fc2f4a2e4aee55098ad90e85e8840144932336d14ce05340535012780cf0079c47c32d608098a35844248a40f509000482023a0377c105e8e8603a28efa10ab805e10bd545a943bd03cb80f7007da226cc4d084932336d8a948a67029a029a814d60ed603c283c381eac0fae024e012780cec06780263028186cac05068b250b8608ef06fd626fcd6088ab08ab61a60a377c0df406fc074301d145f2e88c7422a115a51bb40dfb038901c781cb6457945d382b5c179e85865bfb1010045fd15cc0f3884914248223bd77d07662121c0b8608ef06fd489d011bb2276b15541f0cbbd98abf0401437603a3c8ab4882f5f0681cc108640de6038a89d686fd81c780ea00476032a0514837603a3da8b4295c672490dc69830400464d8237c19ac8916453701b8908520695040d235da137d150d0ec8078002630fc21170c36430f33040144932223889b48411049d013180a0c45390803453283ac21d691bb40ddf072d81d247c1b13ea8a3c8e8f43a421d251bb406ee06ef837d80e240e5b037c81cb021b2c4ce0463a1191117e8b26052b8b809a9c417b17c1a44fa472da1cb91cbc873046ed01bb81bbe0de6037c01d041c8e0734037e039380e8a10d9626701c54118e84645490817a90baa0594045fa2c985fb20a57170102aed13ae8c07426abc6c82f6216250b10856c0603a30f814ae09d64713a377c0df810d9459304648200212496fb0091a495a848c85eba351d0d4a8694069701b840db20cd643263e5982002c4c07c0c37d8226c081a8263358a826335ea9f31a12f812f611bb5bd58351d25ea069422f542bf455bb58d866da1d140eb43f6721b306910349354c86efc4ba866daa69225d42ad8200c875a46efc2b082e50f5ba25ea17280b8c1faa0f3c85c51e7f0b3b6b850dde1a853f1885a30d8580f30852a11eea40190eb0b29c06ed01e9540228df6021b07f85118e8d2e022d035ac4fbc100117ae8fff02bf111950cdc446844c70263c099004c9026503b1c0efc0f5703d883d991ed40be6059f017b1647c07a5623881e610a5423dd42a301560156c06920803311406cd8075843aca1d691d6c84de06ed01bb81bbe06f121c4a1c480e30074c071b0377878de8e2f19d081861fbd414b8fafc336d0dd88dde46ed0377c0e4a075a08031df19eaea2cf84ea511021ffe446047b503f1c78be1ff288ba8b3e221f444087ff9112019cc86e5434a036e87aba898e07ab81ec41eccc4500cb287ae82d10f13874ea1006222481e610a54d2360a5891be18ce053a020022f5d7aba898f026482cf8b38410014d9e2f5e0d8899010d8b088f02e5325c878b03b7c1f6e43d0427c8111464b88b7a02e4017180fd4c4281d0421b850d2806e506eb0c5ae196c336d0aa00a97054d814a00f8ac3e6459d90ff11bbe06fa037e01d6808c888c742cf0227808b407e95d808115008ac08bf5d1eae45d09600a8e047f02e7c0baa0dda067d21c083a088685048f2136411ae09fa5883835a90c7c8695063391e882f6237781c0e0e27039101d242fd4c3ee5f8ca120009c0061908aaa529448f417b11bbc0e2703a485fa97e328c07427010408320236e91b768694034a836381b2e06e5037510f6118ce3f8719cd083609a3042a13773f8706732d704192c058a15aca2edc08b82cde1ef4c3b002228c97116f405c6178e2d5e9152e0a9b02940fe1c8762064146dd236ed0d280695035801b940d3c06ac06b301ba809d80ce6427a2f3596f363471064b25f98633a066859d81114857c1dcc192e217200b8c07ea61d110e94600018fa0a5007c55e503eed84932317c0c6807e95e6e2377c1bbc3c6f507aa37d91bee8dda037701c180e620ebe039a02c5865fe8454022b02519747a854818ba1cee82f62389c78de904064cd0c3f031110ca90b9405c802e30d4c41e2c0edf07ed81fb01f3c07ea4503098591b5e86d8436ca36d90d280695069701a640d640dba0374835a80d980dd7035281ac41b1e0dce034c10cd91676063c02002249919b6844521a0a6c691bb4070603ac016780fd2858a1d2890cb019cc8cfb029d0325819f4868145cf817440bd2b12742ed02efc08b80b3a44a322bbc64b6e91e1ef484ec1e37a9a804d3c26ea46ef814d83c2ca7034fc3270a822290cbc1ef4bc6f46ef8f37064d61fa618fe8c670673232bc150f0a26088a4313459d90c910f9807d8861d432261588fdb820022f5d861c8abe055f815800ac20eda078783f180808080f07dbad498140d0bda7cf0bf0a06ef8389c0e92fc66856207ec0503098591b5e869406dd0c9ac0fd285a21d2d29c458524188a12fc18880b82fc2213ac89d74270bcc282e13c5f91733f198200a249908d204911df7350b5a828fbaa17883b181df70ac6098a088f0200a249985ae844c044d10b903b4c37680ddc071203a40f8344eb417b10a0c046146fb21bf11bb40ddf07478389c3ff2be0d026a89c6c4eb41005124cbd5f423482358103c09370783a124537d28702470321c111bb406ee037883a3c0dec0e3e072f8f834533e0589609217cf9fafbf088747a1d250e948dda06ef837981bec0e0f03791dad826308fbda6041c09851a1c12098cf6e21bbcfc621a4e8698434a01a640dc20db66269062284b1049244a381758093485e9447b39e4847b096e87ed216803f8d097484ae8b4607f322cec0fdc862202e0b46d864b02839f87c10050bd88562056301f800fca0fbb5f6107dc86ed01bc41d1e071484f90bb60d11092644bf813084a3429b80aa88a8702a003399489c0c67064b84d4850d417b15c0424c713af0d474352a1a501a5c0dba036c8985832042f5d0c0c06050a1d04717cb1040143982d5c91bcc0424038a89d782970141992e413b822cc17b119b68c5a031703f690b40dfde1ddc077a662305a284af05a27ed70a9a02a10d92c67342e1de6dc17b119b68642032303238191e0648033c83bd80f2c0f6f03ec83f380ffc05fa05fd019d019dc424103f7218880b82f576124cbfd703d23049582f44222472da39791bb40ddf037c01c180df80745211790331128c855c37fb04014493224d8844c84311d78211850ab804ae17ad18550230a11910a0822fe124cc1cd20f9a24d883fa05060200a24992098a70506ef837780e020e3f0417a1219114c046446fb237e91bb406f1039881d180bd48bd6604382dbc12bc0fe642c321678084c051607cba2818149ed6da0802881b0283041314e0a0ddf06ef039580e743fe280a5092660f5225bc097205ea43a321bc41bf40506118f04014493225190e0c8e0e4707a37680ddc0ddf06f5837d80e7c0e870380037780bd48bd660e8a206c086804311d782161908c28505824904014243220bd16deff6a124c868e055701560156c055c0295106991bb40df6039481ce01d0e08c742322ebc012de41b504a3238390ddc06f903908e0a445fc1005124c84ae04530115812ae0bcf4417aff881bb685720377016190e000b6f090d0401449321bb00e0c0720039890648128cc1940417a6154810e0fe645c3016787cda85021c1487c18200a219c290c249912de08c746fba1bf10ddc0ddf071f0389c120c04014417b05ed09080fee42e00e0a40a4287c144e7014086c800a271f2f4089080304014493230fc82aa8558055b0157082d8893604b790330118ec0932069b7a4a0b0a396d1cbc8dda06ef81bb00df00706037e076b4ebfcebc045fc1005812640d30417a1bb17f901be306ed0387c0e24071e207289d78200a2499827c8936209f816210868414846ed037d81d0e0bd64257414086ff86154090c8b6f02f521d190de20dfa028304649fcf8e5ea09e2141a06641005124c858942c4210d0825c8dda0743817a909720b6f04a3212192954383a08028926437601c181cae082f44a330098108e44920a0d048e164c116682348ddb46ef21bb81bbe0721082622ab8156c148a0802c084434702ab80ab00ab60295102d4819840e40417b024c81ea408a0200a2499118e84645c8ba22e810cc08bb06ed025190f828deb038f038390a04045943770a93c1cee0f9745bb0d9010b803fba0802c08a0463aa484722e88660219037680b0c8dfb070f81c480e3c0ad7023b0273d0a28136208028926440d9034c81a88ada022a0161908c88df646ed01c181cae0e7604a32acd457dd03387f341005187e058944238109937342818170ce75208028926472da1cb91cbc8dda03770377c0e0c0739073f01bf00e8a09464463a1191722e897604238115008440bcf42d805d98200a2499126c40a0472da39791bb40ddf037c01c181cec0741037e01d143b5a08c74232222fd10cc04ae05bb3fc98200b0230105ec09320450231d08c888bb022b01f051fcc859e0281359f8200a30fc0b10886604350231d2928275a114c04645fda8df682c4a10984ebc175815b40b16346b04004249224992098998606ef8389c1c7e0722072b039681cbc073a052b81a400a543fec05c3100fd126c094713828ff8880a484180453011911bf486f103a3017a917ac85da04af02aed0a280a7f07cbaf8241936081a466b21b856caa86940214810a01a8e06a808dda7298200a20bd809608c742322219808acada21bec8dfa46ed01bc40e82074602f522f590bac057202c3215e82f0c1005124cc00f2013820bd80608df646fd237680de2070603a3025190bd489770a4504014463a1191722e886606ed016191d0e35bb0ae540184493237d91bee8dfa46ed01bb80de20706073f01d18128c85ea45eb22ef9feec100508c884540211021180a2a0a061f36ad8d47cbc10056a400fe660020231d08c8c00742b73fe38200a20bd0864291a08028926463b837d91bee8dfa46ed01bb80de20706038d01d381cfc074604a3218e80bd48bd645df025d812ee0fee5fee8ff91bfd41005187e058942c42275913ae886a0213082f9ff0082f821105b082ea272682e037fa828101f05137c14020802881b057d85ea40b0c8ada0bb3052e1fd7a2ab80ab82a765fdf812457f901d9846fb21bf11bb40ddf03832acd82f08bcf849321bb11bbc8dda06ef837d81c1e08c75f790464849321c091c0e8dda06ef81bf0118e84645d78025bcc2ac37680e40148a0802858942c42211dacf4feb40a0c9cd67f323fa00248afe74092285060493276614e0a0dfa44a321bc4097290c21c0e8ddf0283104c8383237681bec05063b3106ec485635788200a24990dd8070662e10df6437e237681bbe06ec03830381c5292d7da1ffe052e0f43063a0a010a071ef70caf5b4f0c667e1d0490438a21bc43824249919b68fff05cd02e6c1fde8fd645a30bcf9a3db28c82f6231ddf6542cec7ee4855c080322cf9f7742cf80a0c059e03f4afdad789c75dc6734fc2d789c336d4c423a511be1a17a90baa65aa170e05c00fd511bb7d830ab6080326d31808c2d187eb8852e7abf09265fa9a377c1c1e074503ad040180bd4b52862450dde072f01d247c1a35bf624504925f608fd187e76854002aa213f10a72a9427e7c0ccf5f97015510a7409de1ee0215a8bf6c331c7e50135a0aa90bd75f932331c7e5026cd5046215516f3604f445ed01345150e04515f1b0492454b02a18150e049a5a538ce6867f014e55c741249199ebf20454b02a18150efa4617ae97bb1c1709f6831a029b828c21438499f327013af0e2703a487fe57c1ac9c20ab83eec200d06414832831990334c8a8673417408ac415707de8401a156cc98e1bbcb44d7d393e4d434702ad80ab81006434881a480eb0875a475ba37681bbe0de60381037780e123eea459dbef58447bb959f703ef39d3aa4259f6b3ef184aba70791730d4bc7aba3a7502cf07e99d3a816783f94fb950f700fcf1eae8f6e07edcfb851ed607e41eaebdfb85033ede8200afb682f6410050bd8bec81f6ba1588158c3d5d7c733ed45eae8d935aa648b987d9c890e1eae8fb15168cd7de7d963d5d1f64879e829535c2830c063a85a3352f83d503e687abaf7fe1eb62acd0f3d26237cf105a06ab10400424922f5d15340a9e1f5702069116e09fa44db810b817de859c44b301269094a045102c8a3058b71c100109248bd747ff811402dc684d0041f82fbd0b2284a504bf225980964059c461709fa99b9b25c831a09e7849321bb137e8951046ed012e57404a3fdf4941ea81f3cb5160fa10cb719cd049a4673217497ed4c300200411447d08255a08008401426c8138013f4882f445bb25b82492249c129c04a604a7811b074be13762dc7052a08ef091686ef83779f37c39380e8a10d942f52249919b6b4964881a3468f94cd429a60cf835adfc1a41ae1410051bbc0e27072f01d2465b4082f5f068dff42754124917ae891a42462236c08f2049a46a3a1a5029b211b817df099e0a1d0539044fb7d58633ab4f8200a17b10ac40ac602c307dc850387bc8dde84e89eae8f9111eb6b64d02830a4891bbe0e27052b9b629f1fa1e201e2c8b46052bbd5f8200a17b17aea3e3542b102b18650407dc428302238cc7c295df05c237d5cc431980a70ad76080285ec54912377c1bbc0e27072f01d247c1a058942c42f88d084c0c266a1904015f0a013a510d420be6ff6859e10d0036e94e4e8cd6434a3cc68e52a32d9891c1001106c6ea20bd8be0d02c4a162109d28ade061f0c0795c105ec828136409edf02819f03c1a59215aeada0cc4f7de1b5e86d9434a034b81a7e0d5e0352b7fc9edc0f9e87bd21fa50a08f37a7b701fb208008428042b059c9edc03e780fd806900dfa8271c0a0c3dc61edaaf7244c42104c46ef837781cf626951be42477808008401466da2d3873a807e95d288eb9474b4b7c542eb017a908a805d518ba220bd19f4911d442781a140bbc0536040d268cd0fd4841a04bd823d848b410d845ccbdc56f9105a273ab0dde46ef8d259220685493e6306e5187835f9854f81544152e0a9b1eda0f6dd168cf57e0a54050619bc079e866daf6581f3c07ec1c052f6510b4405061e6a019240fd2879e5bfda293c1b748dbb43e2a1a500d2a3d04032801b940dd422e61e292377c0eb40cfa4342893d067342d180a0cca7e1f3c07ec1c0522cec0b4405061e6a01fa50f3cb7fb4527836e90f8a86941e8201b9445cc3c5246ef81d687af80cd747572a19c8614336d0cac065e065d01fa919f4ada778c10bd746430321c0ce20fcf07eda2d187abe852402ac828187ac884361ac681fc90b3c06344d75069006672f3956caa0a5a1f2d0506044734c385eba3ffc0afc3cdb432103218190e0644033801de81dee0795079701ee00fb40fcf03fd03ff81ff484c602833d4782d135739e73a1490153e05511e8e210d87a623d3d02950f3e07a3cf4ec0a543d1e0b8c07f6466721b851b8e869406978349c1b4c06c679c7040142ac0401979ec85e603ac21d691d6e8dda06ef837980a54052806fb01c081bbc070907a3a3e5967a433d3105f3d06429503d1d0b8c0b9603fb233390a5006e146e3a3e59088a069406978349c0d8c3ce403f921688794007c0459f26f39e7b014a9e7d41bb11bbc86f246ed0377c1bcc075503ad01d2820daf1a21e8e844517e98f35188c440190eb0875a475ba37681bbe0de60295014a00e040dde038483d1d1f2c84456a2f0a060348122182970f47859fb347820022cf815ce058053e105b682d10d475ae3416892804f33d0ce40eee03c902819d33427996f3613460a0c090e05cb0111478f8cefa1ffe3c5f077581e400fa80a0603480f211121cf3120cb40658484509c71e5f3a498200a17b109aa04d46ac5040047ff82cf84ea43a09454b82a6c794c0fdf5bfda36e91b768694034a81ad01acc33a703df2d0040b0088561a37ace910c629cde162ef27a080284d40269020bd1176e09a4a0090c97923040045eba47151b748dbb434a01a541b1c0daf06b3016284f968574790305ec5280213781bbe09d644e7a37a80e9217ea4307012001176337a180f0fff03d0a14a9d04c215817deb3a4441b01064804c1005124cada319210b4d05fa6049044a3211f812de082f422a337c86ef837781c4e074978c50926453f297cc12bc16620cd8b12d19b517f4789f092644c3013004a3427596754275e19f6339a098c3c57459d816886622346d03c601f41998cf1307496382a03c601f41e26c37781c4e074964e505463627043674cf0a06740904014493217b1162e3aee429202a7c0aa20a97054d8d994783a8415020b0119408d2046a046b01e180f280f2f02830f0840a540528077da3c1d75d48702470321c111bb406ee037881c801d1e0e3e038a0f09037ce301e0bd884d50bec89d7821b011141df68b3e75e70926466daef1514be0a67029a029a80ed8078507ab01f381f5e0fb6024f0f0310a5404450f3904015dec014a80a52052803ce23e190a0c3be8059f09d4877e885c607d32ce986ce0858042b40ce91109e17ea4417a377c08a85f1e0802903d46ef81be80df820f50463a22fd08643af0029025f15ac2417b10dd88ddb4379237680ddc0de6038901c780e42074a1dec8301d09c233a813ad3a690bd904014693014186724872547272393d1bb40ddf037881bb00df00e8f0713837e841ea08c7445fa10c94ac4eed91e4c07d6020022f5d167c275208e2a36e90d280d8e06d7816287766275374cb3bac43cb01f65d0249f2d10ac05740aa4a2fbd083208364e673b7442ae01a440d243ba3476f01f800a540528761d040144932336d77260cfa43ad2377c1bbc3b98422602269c004ee51088a22e6429507999d36ba75820023ba81e3c07b207d3814a80a52052803d0211142fb085c607f3ad9c115ce0b3e08fd89d480b008acf02b40ad2c67488cce56d3810a40b500c9602db2339924c2369e124c8cdb5da822e6817360eea078f01ec81f4e07e0049f017a51d0e874543a3237681bbe06f1037601be01c0e0dfa1dae014a83d04ca540a0c08c7507a82cf8117e8f7b48448ebc04de6358442e30fe78200a249919b6baf644870ec5d0828044c044d0226c089c0761076b81038127605060222823191bec8df7437e237e91bb406ee06ef81bc40e34074103ac01ca80e680e0703a30ec8c6b0885ea4241017855fb20ee7459f01a30211209ff13798ecf866da17180b900ee75d07a175419f48a8f059f042244de61b131d9f05281d870111476228efe03d53a6698b9217180b90ec3648981f12088a0b3e02830bc7115ce3afa43e12ec043038982b0463a1168ca2410051036048002700e91c307288ba309327e553a90c8dd159e16020a540efa079bba6693a90e9610ad02c1e08028431223d36651d740eb990f0ceb9e0a5c0445123d0ed705033a0985033a888493217b119b688ae02322e9691bec8df7437e237e91bb406ee06ef81bc40e0c0e1a038b01c680e620e8f06f381bf81c2c0719072381cd01c4e0e4f058b0ea59755a05d502eb02e9c62e809db067d225190a943aae44d30455c673e89ee4603a2abc0b2445ae1a4e8698434a01a640dc20db6066b29840a1c4e45dd4c4249919b688ae1d4b217540bac0ba718ba033e9128c8549022f012f17530914844d302abc091c0a5a027c223b8e014e580386c173208028926466da16590bd28b2f431b033e9177e0946453d8257d084a0b5b748f3a8647d3ba099d04a297c0f0807aa07cd01f580fb23a7c5cfd8111479bce9e50ab83a75200d39fb079bae80c0a5cc5ca124c8758475ba5e8d1bb40de606fb01c25bdd41ed9aa6431dc0b2cb7c60b2b04d5100389d78222ba4c859f27e585eba42ac4fe4b32d0e779b24994aa94985eba18c813d4946103051668823225e91be1c100117ae8b3e13a90e09066603312160d0e8743a3237680de20dfa729f04416f153311459f8771859f09d4999d4115808c88df646fba37680ddc0731039501cd0162ce83608028926466dae885722e8dda06fb039180e4a0e870232217a512ec094647072383d0ddc0ddf03a1037780bc2afd90417a339c157684320218874112f9c1005124c88c75ce9037d91bee86fc46ed01bb81bbe06ec038301bf81c0e082f44a3223bc08fc247a0bd8b7f90b2d05ec42eb011586ff2668e0d20db6a19ac866a589a23259860c2cf9418c3cdd688885c6034a01a400fa48daf12333134834802f5d167c39eb10cfa1a501a4e0daf1cf682fbd665a94c303632e140a6ec15d03ba02c1a0874086f021c8463149c4349e0d20d2360a0c8f760bb42dae0cc4384e07db83c581f3e0fd607ed01fb81eb60f1703ee01a400a0c39d303f4a1679ae142d39cdfc2499118e8df646fd237680de20706070d01d040eb00e4f03a3017a57384094657ec97f08493225dc0972634671cc84361caa017310802892642f62336d729685e202ea81758731c881b022a05e8c08c88cfa46fb237dd0df8868506ed01bb81bbe1cde0383038680e620e8f039a0389c128c8b1602a50e6441ef4845e025e22db847e48639031f2301d18be0adf165d364003e2a2969bd141005124c8cdb5cb0237681bec07120463a1191164c396a04a32ded81c1c8e0f4384a20bd41ea06ee06ef8379808620432043303de91cee0e6f075b8169419f4b64002de21f15197c0a57080d89cf8200a22e808bc082f4bd183de962d636401c11229683e2c1005124c8cdb437601c181c3407581c8b820bd128c8cfa44839098873d239ed1bb40ddf037e0231d08c88454022b3917820021005124c8cdb42d90e4081ef49bf51b2001f1514b439150463a119108a804561c8ba37680e240729073383a1c0eb805e945df01778128c8e0e438421c250ddc06f106f301be41ccc0eb7045fa2c5819f4884f0219029e8103489cf4c1682378106e101b42b88309c0b2ab3ca465b04015377092686fb237dd0df88dfa46ed01bb81bbe06f1038301cc41d1e0758039501cd01d740e2703a302c586f44db6608028926466da9a803b98250042f4a377c177c05de06ef0395819f4a0f546fb237dd1bb406ee038301cc41c2c0734075d02519162c36d9422b0e310cd1c1005124c8cdb5be42e2ad714826a00ee6094011bbe0dde072b01d2441ea8df646fba37680ddc0706070d01cc41c2c0734075d02c58718436d942f4a1150177c05de02cb2251919f48425029f095f849322f5d0bd88cdb42f1017540bac0cfa44a3215240960045e025e211e0120e0b6e097a89ecd22f48639034a0301d1b5ee19a0fd49f8008dd8d7b1371c0d464de6b1349c370e25845cc86ec46ef237681bbe0729073383a1c0eb80e0f039901d69b6cc1005124c845402108108070e8388b02f4a2ef80bbc3889128d0e874a548744866dae1f51bb4073103ac02c5819f48596429f039ad12be86f11c2f0cdb43850399c6f5a895f4733214f80de20eb619f507064384237680de20e67073311348493217880baa05d61c32a1178128cb7b71c1f060417df0926466da8b991bb68dde43770377c1c360e0f03ad0251919f484b002a401a140978847818b584bd419cc92b122f50d2f06071bf79c22221bc087238471c1f810017050206a0800881718cab6da82002e101102e31956cdb383e459f34cf9bcc373282002124917ae8817023302338632a3194469fa351923880694034c836bc0dc8457a0c2c26ee154e11bb4dabb7fb859fb46d826f3827859f108982a30521838b01c69b2642cf84ea4de7a124c8cdb43762376d1bbc8dda03770377c1bec0725037c81191117e889e0258025d809741a3d4e6582aed173e0cfa429b06855422c141814bc328e4836a1d250e948ddf06f3041650de48b9a0ab8100659ce08c68435058888ddb49582cf064082cf30a582b8a307c597cdf6d2a04dfa50dd88dde4379237681bbe0de6072d8399c0e64074a0e0082c592a04100518ee082f507aa22ec1bec86fc46ed0377c0e34074e072f027fd37f418ea0e68909217ad050441eb08de0a6a0df39be9425590aa885d122710bd7466b21930298c2fbe1b5e86d9434a034b81a7e06a52989179a1ef50b3f691508ae18df351d11730249917ac94b74743a1d191bb406f10383037e8118e8464445d122686efb349849321bb11bbc8dda06ef8399c1c1e073204a321758162c668e08008492442d011e409ca849a4dac8d5e8417a41086fb417b108a804d4089f97ae859f02ba85834d4751734100109e8883a13cd0400424922a9c364886e546e721ba10d280d2e034c834fc0d2c06a624891242091906621b2e82d386efe8774078f01ec41f7e07f803fd0dddc3d04ddd90c540eef079303da81f8e0ffe07a3214a9b9a4da9c6ee4375a47b7366c82002124917ae8abe055f815801db40f0f079d216090d8886c6434a034bc1a8e0d970351046ec1234848c446d8126912ce096a167504005ba421de80f2a2e0147a3a1b850dc894d4434a01a6411bc08db06938351c1a8c10755b8e081a9b672dcf46e808eee03c901fc1167e326f6737366403c601dc5b9a4dcc045cc8dde46ef81d686e668ef603cb01ff8140cdcca200cdc4e0800b72a09250400424921d901dfc0f6b05030dc6c19ac86e14372253510d280699046f0236c1a4e0d4706a302069093491bb36a5040042492193024a693170a63246e024844bd617ae8cdb4376237796a3a8dda06ef81ca41cce0e7a074381d701c1e073203ad017316db28b9f02ea833e90d0a36f0462b03bb80f240b3e1937831ed1b7486de434a034b81a4e0d470350b3709b6d215480a9c36e0066b259bd0dc286e4463d01a500d32331106938351c1a8c260c66e10c96067321b950d2806c4059f332e88fdb6a884932336d0bd28bbe02ef02c58128c8cfa4cd1a14f822c415c60f48079903d108b996cc806ec46ef23cf91bb40ddf1ab9a399c1cf40e87070781cc80eb405cc4803028186d7036601e6d0a5a04932336d6cf28b9f02eb01754128c8cfa55b121a140a6c1a174372a1a500dc20b3e6b390926466da31dc0a480a9f029503ce80f48079903cc01e881e8e22e65b3201bb11bb68dde479f237680ddc0ddf1ab9a399c1cf40e87039083a781d7e0e0f039901d680b9890061b3ca17880bac05d504a3233e92e980484065f8291d1a3684de02708c768493217a5177c0b1604a322cf84ea419a342b20b07859f02b9d3d44cdbc24642cf9957426380f620f6a07b781e61691ab66145cd0b3e66230b17059f8cc45a36cd1346ef42cf861eccaf25846335a16f40b87137223d180f4807a003ccb28f84470f9f8370a1b91400c8694034c825ec1a4e0d464ac9088e1eb709da09fd0492464b814e018cc068142e92a0f83982379838ac10056bfa17b20b3c1dc6493c8c97029c033590dc286e246e321a500d2a0d2e06a3a4f1820022f5d1ffe0c9b066b21b891b8c8695069701b400dbc361542af02af80ac2076e03c481eb01f360fbf03f0a3f1c1f9c0fba42d621318167e0506046f83edd1e74888e6bf90fff02830d7e80f180f1a07af01dc81fbe8fbb07f301dc41fbc07d103f8813186c028436022283cf911be53526bfcb5fc059f07e9852ba5ff84cb97c6848701729ae3c18d031f41b942270b0a26ba6d35a1ffe35f05ae12bc4d0b7c0b460fe90fff1af68d5ec3fa4d7a1af2c1fa96bd21e7a6a3ad3022376c4fa6b84af134447b1229af10d7856af61e3a6af63b9e394e359d1ace2bc4d0b7c312243d803ef81fd60fe707f703e98098a05066b8f0ab60803261650920a6ff0eb10926466da383c0e8a107845cd02e6c5e7414b9abacd6e94abc20f55abca6f890d0359c864b014e9279c10050bd8858958b4058885930bd6907aa90bd4e0a44b20a8c72ee0d2021a06b3b0401449321c091c0e8dda06ef81c180df804644463a115808a8402e5144040146ef0389c1cbc09d642c42162510d4b07a394ed67610cc20be170c0cd6464b019315bdc249919b6b58d45cd02e6c6b20354845e7a2ad9aba42ae80ab43574179d358a42ad0d54483c417b16a9eb561455b01894189ec54e098a052e092107024382237680de206ec07478397da8b416f9852cc000320417585eb424990bd484b937e9352f654534c20e8b075a6aa5040142f62396d1cbe873046ed01bc41bcc06ec074781c100e2a082f42482219c5704275a64c420be6a4cb51d080321d610eb48dda06ef8396c0e92d44a0b0c8e5b472f237681bbe07580803350983832d4ac707cd475a9bc1a956a6442a219b68f5603d901ee55054249919b68b9a05cd81ec80ff20ff607ef217a10b400e8743a2a37681bbe06ec0747b533857d85869a978d42562a40ddf072f351688b7a616879d21889a4cc1570200c875843ad237681bbe0e5b695105de05df329282d00c5486a12b51d06ef83979a8942e9c15ae2d7a6a148dde4a882377c1c1e075a18ba10d9852db23c82f62d4285704d44a22621552080285ec42c4a16210ad80ada18b70c079a798fba9a4c0401870781d140eb4329621b334fa421b0d3ed23768d47434a01b10111c0fb742e1058182228f3a82830d3d123768d47434a036e9935cd3a079d4141869a40f3a42228d3a116f405ca02e303edd0fbc86224e29040144932d3581f6eb4d75948acca85b16324206ef81241092286fc073f81d14525e29465b59062269a90b461933b01d995132dd90320d979a6703edd0b84062261ed057e05a301a400a540b861a530d2fc0fbc85c511f78d30020b28ddf072f34a898a004019a5121b950dd08694034c834d81a7e06a906bf01b241b7406a61a58221dd188c65920924891a4246223d84894049a42530b1f864db26c996d1ff982e9068182e803258693697ef0b550ce6465782ed85bf285b446cd234b836a431980ba02c7a0b943ede10fe0444105f3268220731300272a13990800848c448d22168083c206a08008bd744c7a3dd820022f5d69068abe03e602c1d140c9d4a68ec87a868ef347d429501e6159227d5e3ebe23dd0f31040142f62cf5467c020be140c6d7a1ffe346d03c801f50140ccd220ba0064e0d030bd742ba274b84e38d10914be0ed703c201e180f540f9a07d381f580fb204c602830281868b806900ee83329821b019880d20345648c628190693c3cdd0a5c344c429401f09689e85c64d7b32dd481ea6d308034d1110d280d9706d78c3bd1a5e06c606df33eb8354835f922a410010924b402423281198119c08cf023401d841dfc078503c403c781e4c07960403010180928341744870c654098c0506050302f5d6330a752021b0a3dd17b4063102b3019051b7486de434a034b81b5e0dc6029509fcd4c20240866710efa4262814b817ae84451914217180d2033c0078da1594160e8580443b22bac1a6c8d37434a01a541b5e06d0678333fa673b040042b302b38371eb3a444db810a04fd4cedd154c1b24484481b950dcc8dce48c601a500d2a0d2e0362036e80d9806d9020022f5d4e980bef42ba0160118fc8ace02c60ce910850ca96137c08bb1930227590c30140209248c7b46dd21a501a8e06a84e5309a6045384f8826a10298200a249908c888c7445d010c4128c8957123d0bd746dd236ed0d2806950367036bc0da005a40bd78bef93a922a7d9a143498172c329156c58c9085b46338e668b05650503018d0211227520320a16011b748dbb434a01a541b5e0db74f050401593505ec830c8521827ca6e282e302b9c7d34100110ec9ba510350c7717e78c6e84d30229c27b428199b3c5d106fb41594160e86c4436321a501a5e0d2706a381a899b84249919b68a67029a0abb84932336d17340b9b077501ec80fc007f907fb017a11d0e874546ed0377c0dd822e65b1f048c59bb891a8230243a16c7c1868435c1379914c111592e41001092488da023712b49948ab68c6484cd1a66d8123208008492423e128b820021249123488db0db812b4820022f5d211233564d9221b951b9c8694069701b100db20b07458321598159c0bef4577081a820022f5d4ea40b07458321598159c081a457702fbd1b5e869406dd196486ef22e693a9332982b28b0796c58377c1cfe07456683332317af0401449327d0c66542fd302482a4bd8b842c190ae89fca666a0efa4295315d82228c8a10b8c33131e370a064fcb108908c6332d90900b07820022c1d4ec22c1a172cb4d208008bd74583a2c190acc0ace662906c44362a1b190d280d2e0697836bc0dca06de06e3819a9662a8cae13fa0c7b99138bef8575331282b2985a82ba10608200212491ffe04080204810280890049903b001d901dac0edb03ba03bad1dde0ef6050332f5843b891a82f62336d165e8b2e42ea8c5d018360cfa4603a1524890c1318656e06901974a2de850620edf42e5017140ec48ee6429530a5996da15f865c6852e03b122e1d95f4cb700ec4850603310ab54200c2fd362010b87506332d91dbf32cd0bd905ec596522ad80ab8100643ac21d691bb40ddf072d87fe529c831ba4627830982c4c141829c8292246ef8caec657c32a34ffcac6e9121c052a026ab2a482920901d5846a0526570852e05c3076285c332a3821b01a406558b2b145c3811143b1411140ec4852a18c88caad3fbc223876fc2f5d4ea40640458321b790c2a627e0ae82cda4bfe1da20ec4afd360190ddf06ef329598a106f3062b641320802875a4ee62377c0884087b294931740bd50401421e01100417cc9a04a3437783e86b63e47de8b9a372e22e6650709da3977049246d7a1b650d280d2e06bf01a94237656d25b204166168c1f7209248daf436c21b650d2806950697035f81b740d6a0352815512b1e31fe0a980d0e571d106d1389ac4804eb41548440c46ee11be286e11be16b20c6831fe137c09bf62391f3319b7270530b30c77071383a5cd37cba1080341bc930ac301e0bd88e2703a48931c4e7cbf4d92d4106040d41005124c8506188c240190eb0875a475ba37681bbe0de606fb037ec0e040dde03848124509208946591c0c8d812de08ef4211046083832383d1bb40ddf647710654a6ab22e991c0491838901d540e92b4ae5596249a5de0a3de124ca71a0473894685eba2ee856bc845c030a859c820022f5d099004c941630542146d05460a410a0664490bd7466b2303863dc2f5d0bd8b1ed077d2c65463dc8aae02ae0401951ee875843aca1d691d6c8bda0302014a84e80274946ed01bb81bbe06f10a61819b80e240e3603a4838bc180e89c702f62455513362409078321348623689da030c01894186c063204ff03c590c8294dd4a76a1e051b7493cd034a03568137690fe63c4c78e63ca868e080321d695d080ddf078daa309852cc7880d20050651ef060404e38c640639cb1da18e8aa0f50a54a1120aa21b2458b221b95121c0694069b01b1063a00b461e2d0acf043b0b0798d60c71d1bbe0690141eaa3080a543bea1c1e074503ad043650bd48b9f18ba01e310c62056a05ab2367d36a21b42080285ec46ef0389c1cbc07490603a6fe90c4a0588457b030f8105e842609d5043618d203c59111e0efa4348014a82986c57663309f4346ef254411bbe0e0f03ad0436562e80acf03c621a40a6fc3be96328b19242a8b16482452154048bc773c350c14a98b6c2cec62fc0efa58c522238167c3c5a167c0f164348014a80bd8b17546ef839780e920c074dfd215918aec2cf81e2c888f03480c5d51bbe0e5e14610c5618aec141949142499628e336e0a0c2fd361490946423f082f857b082f8a6189d5ca6ec19b818ce1cde0c7d057902bd0301d15bc20be154e1b244372a52813064100510fc0887105f064c18a20cd686ef81d240eacc4f60bd8856402b506fe80f188c0744932336d1d1e874946ed0377c1d0e0e0f03ad043650bd485d602ea843684a3444c0bd7c319c27a41005375e087b0221082f88c69b8282f62c4d452408cda42c42162518760611180f1b860bd90bd74335233590cb260760800886e021c081a82f62336d19760cba0603a327c67d412491f3c0f16076f849a8897a86f82df02e1879fc10050bd884e102700a670603c17b109a804d55fa9300c188022cec22068ddf06ef0381c092284905885024994dfa0abb4e08a24c8493212e06130251a09248dba46dda1a500d2a0d4706a7992c834802d39876c36e91b768694034a81b940dd40ce646332eea820022f5d157c0abf03e603f1961541a18673435580d82915208008bd758178c33d17d605f606430321c0c88077a07edab7bc199c86e143712371d0d28069506978349c0da006c6185201fc90aca05ac42c022c1d10ac041a1035040045ebac1b46184898f02640132409940ec703d401ed017cc2df03ebf0a06617d0caf29af04290215051c820022f5d6124309717898c29d157c0abf07e303edd0fbc85804e7d81b110d8c8641434a034bc0dca0dc7066b219a90cfc7d825e38b0a4613f28b7434305a20881a9cd530b2912c52b5283103f601fa539f62b930320a31995bdc9bfc3834c24d1bb407020241049098450926849323e795bdc30785843812410e048dda038303868608a251a08028926447f81204128c87064707a37681bbe070206ef01245105e88d7023a2b98979d0440d4e6a985946ef8235c1bbc0e0715cc27661280abf7e124c8a9f02940c17c60bc87c2481ea377c1c1e0e4e073f8440d128c8a8e60931ed05fb1040045ebac15d157c0abf07dba1704dfe4249960688ddf070781c381c9c0e7f0881a2519608a2f13141882a380f8a8abb453d0adfd0b44bf56080285ec447f82ef80920ab3e4381237681cae0e6e073b016940b728c3b181aa219857d42a3825e4381c0920b03042412f139418ab81820021249102c08170233011a00930079203ca82018080c0f1642e08c079153e0529142228608503283d849322d1852449859539aa377c1bbc0e070ecc29bf41bec9c11220905ec471381d243ff2ae02498f0b460881a377c1bbc0dfe0703839581cb40e5e0248a12415ffebfd20b7c73ee08028926447509c68105e8946421a01c190b0c8dda02d7253e8200a24995fd4afe50417a23bd08fc0946488ea1444ffccbf94080285ec4417a10d177dc1005103604250dfd0161909042bee569c249a2f6687c957788326c9c743198340ca4c066dc3b1c0f5006905e4b292419b72d95180f0926449b0251c0d20bf2e0bd8860c030809d78517a44e84932336d5e2e85360256014f00a7c095b0248a1c091c0e8dda06ef81d600df80745067d21a145ee48a0617daa2cec2324bea85f3e8fff03ea21f093e0a052803e928680193605be19ad0fff07fd23e5956d69f0502d001fd90fe486340294016f935d4be75168cadae1ffe0ff703e423ffc5f2c0fdf42d08464831a019051b748dbb434a01a540dca06ea15ae8ce682002124917ae909f0854012690c808a86022e036e91b7c8694069781ad01b2e06e50360827e919cc8554464b82598199e859c430b02d98085c15e21ffe2f654f8283fdc1ff40f6603ea01f840f908fd745030bd640b82bd5e1ffe2f5107fb83fe81ecc07d403f081fd10f908fd745030bd611676b07616f60bd7429409fcd17b426b54633ab7b95b5a2cec5e260a060200212495e882f3c4204010240932077a14188edf820022f5d157c07cc07e301f980fbca7061f6f2f3947cf2168935ec16885e5c2f3553598f5a979789f940fd807c550d0014a1610c1e49795c3f6d1f2c85284d8f040042492119808d00f064294283d820022f5d131e04c80264813280efc07b405f31da787af81fa90fa407f6078da83196d4abbb45ddeaf101788817043f542dfcdfb424995e0c895a0248a1c091c0e8dda06ef81d601c9cbbfe168c2b7205eb22aed1d0e8dda03ac2efe855dab898092284725df1058842c32306c2b94336d20a28a8f06ef833e91d0c0745534305be1fd505be1e370fff02df07f496da8ba100904bba6192e1a0619b684904381238191c0e870446ed01bb81bbe06f10737039d80e820e16039c83ae81c9c0745038a02aed14fe2eb455bd22cec5d8c2ecc067d2b8fd175cbaf619b68ce7068d0a55d0b7485d40b4b0cdb432b0345c19f48cfb05d7017a10bb42ebc42391b5697348b7b85bda2def02a30bad50a04ae160b823dea1ffe0ff707fd03bac0f2007d416deaba5c5d542dec5c7f0cdb42390ba9416ee8d1a0bc105ec466da15e4180eae9d468d016e9169c169619b68cfa42f0016e90b4a8baf5c0d0cdb47ff819581a2e0cfa467d8b9fd08e42e8704afa17601fbe859e15c7215180a041efa08028846051f09cf83ac2a4751bb40481038104908200a17b1090404904381238191bb406ee0376039b81cec0741039c820bd0af405e002dca169511ce0baf170301980603c2eb85c9a2e630248238194abeb9820802848102dc2da68200a17b10e048e0643822ade91bb406ee0378816800dd8072a072f820bd0af42df50603a15c80c322c3e0bd888e70248a38190e0886ee037881ce41d74071417030301d0c32061e13ad0401466da12080920870247032381d0e088dda03770377c0de206ec071d01d601c2c0710071f01ca80e720eba037e01c50105eae2519f50b4656f50fff17020b6f508028bae170d8257d11ce2dbc443304608200a24990bd88957022a8b8305b788af704350301d54028508432901a110c2028ba5c0c27224653016c50d088b270ae11162032885b182bd02d396de426fc82d42f5d190c0c87199f04924298014c80f848c9b1435040045eba2afc0ac0166a0bd891620587a30680c1894a20b823d6a0b823f6e0b823e7a0b821fb219b68d170200a336d5b9a049043812381d1bb40ddf0376039b81cec06fc072701cd80e8a082f455da34680b748b7742d2a21980af42dd142ea05e8863b81181118e8456168f0401449321204105e86ec46eda37680ddc0df6038101c940df20491455da255c0a92b6a20b823f5e080286ec0737039d8105e85a502408b768747a1d250e948dda06ef837980e040e0f037929498200a20bd521ab61a5b1ab48e117e1182176cad72105e85e8485606ec837621bc91bb40de6038901d556c0c12491a8e06e506eb0126919cc854102ee06888200a1bc00e28082f427109d686ef8389c0e92b59e5b000abb4392a39391bb40ddf0747ad68837621bc91bb40de6038901d29695c1005124cad3542390239812b408e704ab8b5c11d1e874a46ed037981bec070203792d6d96ac2b5991976b5ae105e912708c1106d0200ab5783364389c0eacb4ae0bd88c07464f8b57c21460684569b0ebb8200a1d551d5e8dda06f301bb00e0a413a5a72840142f62336d1a2e2d4242fc0ad9d1bbe06fc02302b514092084310417a1bb11bb4075003aaa6338382ab4951bcc3abe0802a87954a10a4ec1bbe04904417a1bf00862118219b68cfa43ad2377c828c12450e0487044382a37680de20de6074781c501d5e05ec48368a1ac0cd889d6430f0c07866da345d4a3c100108028bd742f62336d1ffe2c1a0248a1c091c0c8e074382237680ddc0ddf037881bb01d1e0758070b038f81d7406fc072701c501576ac85454f82a6c0a502cd707fb83fe81dd6079007b301f500fc207c84547833e959c41b7816722266c09aa04d40603a20bd184e04e1042782fbd13ac95494319018940c828fd746dda9dcd0d2a04194e6509cf451d8a2682f623ffc16762c1d02cf03f5d1fbeac6a04afa60b42f18918a56f48b3b05eba14a40a502cb204afa227859822cc546430321c199c8dc642d1034b80fe486de32c90bd756488b2e90be8b11e09248a6602d101f410c6806414b7084f4820022f5d59628abe055f8158058562c2f1f75180119b7040144afa22780b442c9b14188b28c105e8b4603f4a18d009c009cf44cd96e38200a17b110360846164e85eb03e2c613d1476273e080085ec44030101851ee860412312301d0c4a28441e2d040045eba263c099004c9026503b1c0efc07a803da02f983d3a769e08008bd747ff8b1d9131e04c80264813281d8e077e03d403d990f680f6e05f31f5f87ff8b1941fee0ffa03ea01f84140c2c6842cf03f7d58d4045612bf0cdb42ec181e866da2a3c587633ea56f48b3b05030100117aeac59455f02afc0ac007cc07e301f9961ccb1554d74863402d107f29624212490a600a661627816883e84868019ac8649064d81f09145c899b41192c4443c90a0c452441fb217ae8cdb561e22eb819f4868513f9a2f695cd4a55d19f6283b56f70cdb561583ee958628bae067d21a140c689ad612be889e031a019050b2094da1b7705a007dba9d482c042f5d1b5e06e506eb04b385f7c325c1934adee19ac866a464d2b4b856d082f87ff82cfc49fc3f7e09248bd747ff8235c11cc2bd907fb83fe81dd6079007b301f500fc207c842940326c19ac86e14371237190d28069506970351c1adc06bc06c70365c1b5e0d76036801b580d8006de024d2af9157cc0bef4503029b809248bd7450d2910c141e8541032d015510a3884b204b3030b8bd8c29b8133e143a1ffe2bdd4503019052986106703189b6485eba2fbd140c27c40c83040045ebaaeac575c852815db0af30574e8abe02b08326c19ac91300b590bd747ff832180c880645066f033590dc48dc6434a834b81aec06d0036b01b78143485ac45aba1538174c8b1a02c7064185eba315819360cd646e3234b80dbc2b8f18f70f9603e483e1d5d3c100117ae898f02651e8a95c789c15168c2b9e454f814a00f840f06141887c595cc0ae6d140ca0ee140c28f715a5a1a18249214c00a6407c2464da474941881fa90fd29cfb220d0b3b4e0b04924320236e90d280d470372837580934ab5f19cd064055ae054246dd4313cbc6414a0207a1f1619b6874503ad043682f449ca13fbc336d0e048e07483a237681bbe0d1a03ac1f328493239390e508ddf06f30381c1d1c9c4a124c84ac04af1be982b90586870381d480eac0491559a0cd7866da39380eb48b320a880bba0d110c9e49e70640434426c8c6dd4124918ce064146dd236ed0d28069506a381ba8093485d10d0306ec0383074504a3417b119b68fff032b014b840ca2af445ff0180019ee0eef03fe24225599c24990920870246ed01c181cdc0e7604a321694177c16ea11ce195655f02b29141883f694fee865907f5a12080920a8a31c0f04004200a124917ae8aae13fba18580cb20cae032023fad19cc8dba46dda12080d28069502482351c0d6806ac06b301ba80e048dda0376038e80e400a474291214210a12053a063389ad5152e066402948137809c00f7f4417a27e90830081a4268822d813d490c8093505ca02e303f6954f83fae54e88aae02ac0aa1c124c8cdb48448ab8d173605ce151709fdd0cb20fe742410124150da16ea080285ec47ff8ab61132e099a07b3a40190eb286ee0390852195508ab21200c875843ad23add1bb40ddf06f301c080e120491556484908e8a023984a34aa8849342f5d4e96840142f62336d1ffe0c27032c832b80fe88ce64241033ec092087024703237680ddc06ec071d01c801cdc0e76074781d601c7c05224523a301d19f485084344816e916ee85a544350329c11d66d525268414617aea7f7430a81964195c064053a9033991b748dbb434a01a541b1c0daf06db8aa310b9405c603f523b9818ce9e5a1ffe0eeb03fa22e38546a3f5e0bd88cdb47ff819201dec0ffb553d217280b8c07ee47f729e59195e4cb64fee865907f721208092097c50a450bd742f62336d1ffe2a4b4324019e81dec0ffb552689d2d0924892645eba18580c808dba434a0351c0d68065907f7212080920870246ed01c180e400522453f82a380a8c094643e0a251c13f4845c093504d2053b8a2782e50a0c43f74a8991ffe1089151983bac17ae8fff13fba18540cb2064053a901fd11b748dbb45c701a500d2a0fd746c7036bc1b6e0b0653e0278985eba17280b8c2831151487ea85eba3ffc1fde85c607f3a32bc0cb2294b19cd0926466da3ffc54288b9a05cd81ec81fde85e843a2a377c1c0e04904241040f41fce8f8f429428b78200a17b153fe899704cd2a0d824d2150481fca80509042a070f610cfa43ac237693004a2dd0a500f4f4db1240d90a786d2e092097c5148d05ec47ff8a6981dd6108914f6012410e04870446ed01bc40dd80e8f038a0a7b94fee8c2752e30fff14f40fd787ff812080fe886594fef04004200a24990920870247032381d1bb406ee06ef81bb00e0c0e3a039003a3c0eb00de707270a6fc128ca7f754a88a73d10348472397904004200a2f5d0bd88c27030a8a544180ea75202c0220690ac8084f0c2a820bd09ac213a17ae8cdb45470148915768508453d033e90d0a0ce64633819051b748dbb436f21a500d2a0d2e06c7036bc1b6e06c505f7a18544f122c1a17aea99d4e970ddf072701d68c0fc336d19ce6d6214ee04d2144d0c27533704d6105f283102f621964195c0ce6467d8a5ad52f4a99114bc04908200a249953100480047f020bd0848047208931ff9866da1bb11bbc8dda06ef81c941c1e075a067d2249911fc0a8f04a3212b055dc17b1092287024382237680de206ec074781c50180e840146278275d13ac84d620390401466da1fa9090404904381237680e400e57073b01d6019f485de054782ddd148e886a15f50ddf06ef1d98883689d6866da39380e8a075a055da43942f44100117ae861513a901601106e2c1a17de9f3a1b5f0491549984908836866c8218811f8128c895708c105ec438121c151bb40de6074783abd43b417b10dd886f246ed037980eaa074a50ed08fe521d0401449321205488434682f0c249919b684914248223a808e40946425c012e4157685e8468385d985778b6a85a3105982d09d3483ab0a1e5188e19b20802892643ac21d691d6e8dda06ef837980e040dde0384812450920882f447f811c84a3410050eaa8eae4757a37680de20de6037603a3c0e2807050417a9c4d0848124609248538081fa32780a300541050d211c024d4100109248fff02330233808d00efe078f01e411e4c0796040301018125c2860078b2a36c519c852413fba19010dbc8d2e06e3029581e0ca728464b8cd682e2817281e368efa429509fdd4e50a8b70e7d819a90c8286e24896a871945aa40190eb0875a46ed0377c0e0428be42482a3084feea8c043430528081e8f06832c8120878dc3be90a5421a0033529fdd195c287a0c8106590657a7f385eba19011b7486de434a034b81b2e0da606d7036bc0dca0dd606e302fbd511628a1077d214a833542d181bbe4132168c278443370a2601e36a728454b81a210bb45ef6080285b645b5a2b980bb405ea483a01d1509228ddf072f04145084a161a17ae8fff030a8a1f1168c0cae032c8339917760cfb02ce21168118e9859538290f4877d232b80a54737a0bd8874903ab0301d0cd88c1a19af0dda1d1f0ce6467f819f85abc28e9152e28de1cec8dda0e0505ec5389a41b40c24336a189c04d5037881c504ebc436c2f442a5c1534983250a6a7f7542e0a0dd394414a80a522752032021b791a5c069c02ba021d858342f5d0c828dba436f21a501a5c0daf034e02fbd5074852a0294821d80ae85eb60d0a339a159e06320320a53750dbc88764697069c941d09fdd434045764e50866e135aa19f819fe0cd6437121a540da02d5e0800849245eba9f950892044a044b0225c1ddc0402020281a4050148bda140c019051b7686de434a834b81acc0dc6140ca2a6c27a444d539449d5150262728433f0868066b42a6c0a5405290294021d91a6e8695035603599403c2f5d500828064e9704d109e52757056794dd93db019051b7486de434a034b81b2e069c06e309fd84fe6866a43430b3793a58bd78295014a443b4319867349d013a4c100117aea752084481901160e8b0646dd22ba80d28081a46d7815a45f7c2f5d4f908c56062b818b018fc869006dd236ed0dbc8694034a834b81a4e0d66036289f44160e8b0653cb8400820029f2d10ac081a420c820d84f3c10010b0088374e63069013cb29ea94f809eda0a500c674e510429041b881a8200215d04ea4064042c0236e9106e06941398a363884ac2f5d0c809bb11b75040151f92346d1bb40ebf46fb01bb808c88ddb2f37275713d389d48583410014f428aee13a90422436c62c1e08008bd745f7a36bd1b6c8694034c81b100d300b0742b41b1293bd019051b748dbb436f21a500d2a0d2e06c7036bc1b6e06c513b9a9e080b00856502b401629398c3399192c333a08008bd7457f021581034883613ba2193060bc349d0d2c86940697036e8377c19060ae82fbe08008bd74348019052f5a94dd46dd236ed0dbc8694034a834b81a4e0daf06b3037184ec00bef42b49b12820022f5d15dc0615040d219a91076083f054d89ea85eba303c4ea42c1e4ea40574160d06c44362a1a501a5c06e5036f107d83188c7e85f7a81906d7c2f5d19cc9f51434a036bc48440bef466b244d8833c2f5d0dca8dce434a034b81b7406e1036c848a0320c1064106c27aa20989122092106322dc70d6613d504004320236e90d280d2706cb8206908502cda12dc126a25601902149c19aa0bd88cdb43230323c5afc17b1180e84d822ab040146fd81c4820b823be09c2301e08028dde0703812410922847e20c9270b1f75106d13af105b0923092644ab812b809228bd6486d8e0782b2a706866da339c175c669212de251a15ce9c02124c895748e30cdb4ee60439d35349bbce5ec37681bec7662124c98594248212b03b308cdb46fd243d10de20d07225104004e5ea65110ad0418a36b616020dd8070620170c074271082f84f3213d11336089e04eba525023242e1c16fe3cfe0800863402b286c890c828dba46dda1b790d280695069701ac01acc069c036289aad0b008836042b0876855f02afc2c042f5d0c6816704320a1828227436ea4d8607f203f807378320415940c6826ba135aa190530ba3faa0fa487d04348186185eba3218190e0669434814bf834807378320c100117ae898f026481eb9167c06900311208c82002124913d489e6422484ec8fc302aed36dc8e4f445d81bc523943a1d2084957a0e84a69b43770ddb83a0a1d091bb406ee06fb03838ed6c4165330c262106ef837781c4e0e6f039d01d24124c8cdb53188994419f48549055da99d84cf6874443a321bb80de20e4706fd029f912b61192124c8bd642f522578177e98ca0802892642f62336d32fa053c04a3243d00e0c8e0e4cba811911bb406ee02d3037ac0e7c0e87071b02f590bd4868c132d8176541ea8997026609fe8200a17b1174e0459440f81088108e084602d82329cbd74100519b6a63f0db10957817ac8d071296a2eb81576870646ed037ac1bec08c74232227ec37c81166124c85d505eb23a1d0e8c8dda037881c181bf408c74232211789134195466bc98644a3498a936c4255e0fc522f591bec90614a5b0cdb467d2152415768a7b087a06d88fc54377c1c4e6d8a0eb08eb746ed037981bec0e8703849049847d051c8383229f91bb4391a4c1c2f5e0cb0047a0334224590a1428da17aea3e54310818805f7c90a477d412490aa8a6040673215080a880a0f45c70c970ebba19a10a30283e0e246d8a49ea24d54be30c67027a22799133c10c808a50400446f8143916b4883615ad08ae022b0a7e866da8ff44820254352ac0951d4bca059e059f033e94b4a86852a13049252a3a1678167c25a5434a0351c0dca247a467321b891b8c8dc7437221a541a5c0d2f034c81b400dac06c0036f034e81a8c063e462f896c04b6a8764076d812540ec487715220894010baa0ddf06ef083d51bec8df746ed01bb80e620734058b016550ac844ce4a4e91bb053701551193694c608008492423302338119e0806020303be94852891752c8a4248200212491a6c0d3f0359035f80dc20cd643352326814dc259012c221198119c0806020303be948288917426708778200212490892089603b203b6c1dbe877142792940113360ddf3ff3049245eba949d4ad40ce64373237391b9e86e8520301a541a5c0d2f034c81b300db206c8035302fbd0b1411bb030a81551400284b604b58b3a91f2a34380db28554469701a948ddc100129a8848c5003211b8d8c41bb875d43a1d0e8c8dda037881c181bf476b6124c875843ad23add1bb40ddf06f3037d81bbc07090463a119108bc0946422b095150b3c206410d0247a87af03eeced6c1e691d9c07814a7b0ad705d3859587438bd6864d833590dc28dc6434a034b81a8e06e50360046ec19cca3e0424922a580a84054449950926466da2eb81a0e1f86128d053e47970f3b03cc81e6949fa079e528f21a5048f4a4a14a3b06e1493b0bd742f62336d1b5e06e505f7a3399184e12b0095921a140c808c5f02cf03cf94a008ddf06ef01d2441ea8c0746fb237dd0ad80dda037701cc40eb0073427d506fc0f0b2115823242f5d49ec11c6434a036bc17de92b0238b0c9a244311de49e50c6602e8068184e3a4ee86b7035d80d80933e08008492526b21020089408960201010140ec4979a526e893850d2891f60d6806e5067322a1c27e4325c19ac8dc646e3a34b81a5e06de48ff24c6464b833591b8c8d2e036f0319c31f412492376055442a002a18141e049a446d0a1a84d38c0791fe89040492824a3124ea124917ae86e146e321a501a5c0d47035a036bc0dca0dd6036001b7817de8ce64320218f9150e0cae03442166417740a6e0a6b227e90934855444ef826d80948402219340cd646e3234b80dbc48ea49380c9b19ad06e146e321a501a5c0d47037281b002376907e0800849245eba233c100c0406077d25a5148528a9e1212291e10c14247d434a036bc48f48bef46e3a4ac01a5e11c5069d0877869b036e8238a21de1b5e06e547e90400424921198119e286a19ac9dc014350dfa118f095a0e998464820022f5d131e04c80264813281d8e077e05f31f3d86e3234b80d5406c048a9040144eba2759108c40720cdc102b4359235990d2806950371019a90cd086204845049247ff814c4092c092f04bf1bd08249214c8507c3ced088a6cf609248fff04a7812690a621bd04487897e8249212c495b43ffc16362e9a17aea43b434a036bcc0ec3ffc1a6c0d5e06cf81b541b7404e40320221dd15fe0b3f27f107460bd520f546fba44b10ddc05d6022b1f2482002124908cc08ce122d059e0f190a9e02440a1785eba36bc0dca8f9a19cc8a8747c1040045eba2fbd0db0869506ad813711376842a2d250400424921198119e285e0d748d76434a01a541b5e06e5037123f4864d1dc2852d0f06852d076885eba1b951b9c8694069701b840db20cd651ef866a86b721ae10d7286940697034bc0dc20dce036d08f94673419f831f4336d0eb00ebe3eef1bda45df151085eba1a950d4c8d2e034c81b640dd0117b17df0bd7466b219a919340cae17df0a6e0aa90c9a032d0bef820022f5d131c04c80264813281d8e077e07ab81ed0100e080e05ef82f9845ce8947052b88c3d1e542eb8342481790a780a060200a8e50472c07a551d683399449486e54374210d80d28069906bf01b840d4c066a48dd819580aa88a7f055da803109bc072542690135118bc124919b6868502a302aed0e4a872646ed01bb80dd8072003ac03ae819f48bae119921a501a8e11bb024d2151009bc201046851d5e08dd95ed854f02a584658868511b9a8dd50d280dba031f219010a8c0634059d81e952cce87ae421b0175819b6a37a1199033e90eb08dda06fb03a1d1bb43ae90ddc0df703a207f645eb4151841621e96092485ec466da2aed0e4a87264394237680ddc0de6037601c580e340720074781d601d740e8e067d22eb84664869406a381aa04162049a43d2a137846848dc6469701b7809dc09da027f227f908b4063e43202317c1676068442f4a19480bb40c0744b7230dc08f0291e08028cd64335219240cac0caf03422291d1ebe8c5f023c0121424f2882f421b01351006436e80dc20cd6432481a1118be18fa08028ce6512521b950dcc8436034a01a540dc20d6a0335213b80cac09f603d2a151809bc200c455da13500e4a8dda037601c580e3407200417a27683b6a291e0cdc0cfb0ee983d390a78053a0249217b119b68a06116521a501a8e0d7b08dd8126945d00554453f82a18157687a54392a13781bb40716038d03a3c0eb00cfa5175a134809aa09da0603a18e44ff48031086c21fd226b22ce1aff0a0645c910b50803072515770a5745c10a17446d049a852d0f4e8249289e00f4a979a421b082f84592a2d0454b029d80d000cfe09ca8335909349d740dc31135437121a541acc6efe19f4854a157706b2377f040142f627578416291bb034a034fc1afc0dba0370833590cd48649032b083c11676110346ef837781c4e072203a488a780aa8a0e00af6a29fc1e9c88db048b211e0148e84e00270820bd180e84d40ffc8275d1eb48c1b059f852f03d7414d8152c228f067321b991b9c86950697035a8205a845a0ff0a231d167e112c0f5d0926434284281195e0d6b431f23d7d1a5c0c5f113f82aed151c094649f081eb9167e7f86124c87254394237681bcc07060747175f8200a249909f221e4505f210d8440a224a5125a14d844ac066a432b032bc1ebe854602e2817101576872546ed01c180e400e570737039d8128c85a5024202ef8148e85bc42180271857d41249124c86e14a6a21a50129c0d4702a3012693c062aee22081c96447a884619cc86e5437321ba10d280695034c834fc0dc20d7a0353019a9237686e6445e8694069d81ac81afc06e1033523438111c055447ad212f8167e045209e5049246a3846ec444086e246e3253510d2a0d2e06b301b000aa88544024d21298279433590cd48d0e0657815511ebe86c04adc017141a5c0f5a435082469091885a924dd220608dd8867d0d2806e50673286880aa886c14697836f8320481906a3c19b843e421cb0fa8a1a501a8e11bb10f81bbf8249237190dc88d2e034c81b001a8c05544246212d0145e1516167c088e1eb504924359235990d28069506bd81a801afe06e2024621551439a19aa43928cfb10e78440d21e80ddf06ef0319c43ac859e03d722cf81eb4888e41eb21cb0320a1b791a5c0dc6066b219f8b3842cec4396848e0a3204b40a8b0680067f14c08249224994362853610da22cec433e869406a3815181576872546ed01c18128c84b028ab04924aa50123109349bc22a99210003d72167908b485c0434691bb46a3a1a501b74064042a302cec1576a1000cc321eb9111c7cee4248867a1a1c066a489b064086dd06408249284000f5ca17910c7a1a501a7e0d7e0370812310aa8866a425a014641a1c80060924892646a381b9419cc8546055da1c950e508dda06f301c181d1c094642f5212c0177c049a47afa236c195e14d40cd50436108f22cfc3fc29986069702aed0d800a7f0aa9092642f62336d18ee055510920440d1bbe0e3b0391084d823762146434a01b9419cc86850fc103d3914ee0a7a067d21d610eb28eb6475ba37680ddc06f106f303a1c1c6c0e9e071781c240bd489da04a3225d813fe84fe461d063a869f835f80dc2055443352195842748436109e01421078c29e821e883d20924954a0246212d024d424991a8e86a6434a01a640dc206e80335233990cac0caf07afa13780a428a4742842121032ea251a1676848a18ce59c2411805a20f5d0d3f0a5f091a8881a377c1bbc20fb108001eb94118853a0249224990c680a6e029c819051e9c8dba436f21a501a5c0d4703728371809348ce64335212c0195e054604a3265d47afc2499223a094642a404444e05414d840bc8a7a087a082300f5ca06d080306b202792227823241378290c1e953ea811bb106d214d8417420e007a7229e821e816704633882c50d280dba0832a01a8ee9882c52bda8694046d01ae850bc834d0b4407ae505782aed0c808a7f417104924493282dc0f5c911d04a3212c02222049a42f5214e41d1c967046f30319c0e5020b1455da1a5014fe0d7e0aa91ff81045a82980f4a85a2105b87ae890b09f69046218d00a74064146dd21a500d6806e53ab10492449321c951bb4070604a3212c009348539411905460200a24990b4407ae5047a37680e0c0946422f08234157687264727a1bb80de206f606fd0817908c0a00f10062211822cc1c9415768536031a16708200a249940c69e1646ef837781c4e207942a4025190e0c8dda06fb0231d08c888bb04fd86f90417c100540bca03d453d014d82ce08c67031a01eb940d48dda06fb0231d08c888bb2f370cdb43ac033e90d0a0ce64372a535432041e952f349f5408dd881743f043d3a124ca022101ea29fc408c84b004a321c191bb40df60463a119108b4089e027d21ad11ad48694034a81ac81b7406e6081590b18249212693fde85390b3821551277e0c670a848d7e8200a24990bd88abb4b2201c951c9c8e4f46ed0377c0de206ec038303a3c1c4e0dfa04a32231d08c888ba0417a21180844115504eba28b91834301e092485360b382319c2bda89270ff7a4efc90dc1191113c04f24359235990d2806950372836ecc7ec5e683d2c45382aa429dc09a40546055da39391bbe0e27026f09cf860d0a27824921b8529a88694046d1ba3867321b950dcc8694034a835f80d7c05450aa91fde0bd90926459d87f4c0f4a979a4fee0251909600b3e024923d690b8a0f5f4fc0012690a721a200ff0a34b81ace0dce0279212a4d0bc1a701abe04e410ef0e2703a497ac8383237681bec08c7423221168113c0b3e0fbb0f5a8200a24993c2c8ddf06ef01d243f261fc104a321c191bb40df60463a11911176082f42cf011503d741005124c85ec466da12c00a90045e0fc32231d1bec8df746fd237680ddc06f1070d01c580e34073103ac01cd01cfc074604ed013f913fe8c3a0603a7e50397498d1453d012e410ce0cfa42f4a20bd0d0a05d9456f8115039bc0b16031f2317c59742e3ceb8c24993f148df646ed01c18128c84b00fc3229dce5d41005118e9bea045d882f82a40117815769c06118f0c9b046f9dc286a3a1a990d280699037081ba019ac866a464b1f60868d8cfa82e283d7d3ed210a0027d22a5809e486b246b321a500d2a06e5037115d0835a235a90d280695035901b840dcc102b0335232bc67347d34088a1dfd050307d61167605063e7b05060ed3a788d3d7e7c021a8e9d5e434a036e80dc20641433f0cd68f9e21570200c875843ad237681bbe070206ef07d0108028886021f082f8f3ea1798140c1e863b4f05063e6f0b3f1eb506940633836e8320c7cc00f4a850202229da783ad0600086cc7cbc49341114f9441bb11bbc8dda06ef81c9421b2895e15771f214f91828183d7e7a1a1c2c257e16760a063d0d1f0b04932336d0a8c0abb4256025780a7c0a7b0248a1c091c0e8dda06ef81c580e34075803a28276819f485e843461cbb8392a39391bb40ddf03760381cf3ec249919b6895e029f065a82f4424993da01eef07a727bd40920870246ed01c18128c84b039750926447f025190e0c8dda03811dfe8200a24993dc48480047f025190e0c8e0f46ed0377c0e040dde081b849184932336d092087024703a37681bbe0706070d01d601c9c094642a402aed14f40cfa45df8117825e424990a500f4e426f0415d0a8c103606ef8383c1c5c0e37072702519157688fe08ada22f8be1c24990b8c05ca02f302f180bc80f5f4f5407aa50a500f4e426f015183d5a1d0446ed01c183a20251a124c8480047f04498bf5473ec32047a283d3a1e9e048f2381d1bbe0e4e0eed83d390a78775209007a6a0a500f4e429e1e2a8200a73ec0c829e4a07a7214f00a8c0abb4392a42410e4c86ee070b018d012be88af0f5d08d7047303d390a50770e3cca9e6c0eb907a043bfa79e2124c89360dd106160080284904248a120008e420be0802910346ef837781c0e04904248a1200105e847407a7214a0f00c2de83cd21dfd3bdf0926449b06e8830b07956124c8cdb4f11a24d83ca08b7a0dd1079550e048e0746ed0377c0eb00e4e086ca4018f264100509208491423907774417c77343c8a0f4e42941e4a84af02eb887ac326c19ac86e2434a835d8a85423980a781e2a02a302aed0e4a87264727237680ddc0ddf037601c580e340731070b01cd01c0e049142e303d7d39f60641462f818d00f5c85d63b7d0546055da39391bbe0e07081ea1728ed9477f43bde1e084f0b2377c1bbc0e070f0981005105e84740248a1728bf5424990df80e0f350b09264240022ec118e8df646ed01c181c34075804a321520c68c24991e9c85280eeda72e90e4a84b02209110346ef8381c3bb81246124c900643ac23add1bb40de6038101c24128c84b00e90a2de8e97c2aed14f433ea080285ec45bd0440d1bbe0dde0703839780e9204904248a7774105e842502e083d690b129bfa2f5504813a5b08d73b870c9b066b21b890d2a0d760286214d80a8c2aee192e1d774ee00cd68362a34b80dbc1902200c875843ad23add1bb40ddf06f3037d81bbc07093b5b0c9b066b2286d0dc486951aed04014eda0257d123c88af022c020bd13b40867021884fe84932255ce0f414a01e9c88e60bf52120048f41005124c88c74232222ec08bc61460f4a9d2c459d8764d200c875843ad237681bbe0df60381037783ae404904248a1005118e8464421881088417c24993ae684b00543075c83a628694035d075f4128c91034383238391bbe0dda03770381c1bec06f90248210052246231e30b288d7047303d390a500c9b14370528064b814e028641a50e98c75c10b940b3e1eb504924eab87578093489470881a377c1c0e0491446b8758819cc90a04eb086b48372a1a500d74103d3a6f06a4435321a540d320d6a037404280673419b83aa00f4e4ea922398c2cc440d1bbe40f609248528064b814e00a1886ba46bb21a500d2a0d47035e036fc0dc4049a466b2333d128e110346ef8381c092084780e9c2150028d416f832e43d390a500a6f142f08ae08c90dfa4bd28bd6835a01170816c124111fe05be1ebf064046dd236ed0d280695035a01b941acc09f6454b02a1cde0440190eb0875a46ed0377c0e040dde0e8c07450e5d417180b9405c802f31cc68200a12410922847e206f05ec466da73f909bc08fe0e82237680e400ea60523a1a28186e19860e040712039282479139e8511157704de39ef0c9b05370a1a836f273791a5c0caf313d1cd70bf52377c1c5c0e370727027f939b02aee215c2fbe080285ec46ef037a81c4e07490417a11f8117c1cd744df021ad13ac89cf430e01838603c36e90dbc8694069701b941b8c574214ee276a08fc09be045f012f10a008e1e4378871c8200a37781c4e082f427009d6866da39380e8a0abb468385e9834701a48155c0558055b015700d2205e505e39ca385739bfc8427882f826f09fe82002124917ae898f026501df80f500f4e42940326c19ac86e1437121a500d2a0d4706bb0126908e0286e0dc291661b8d0a4e065b066a8200a249919b69c4b0e40a106039280cfa43ac237681bec07020463a119112de6f960bd88cdb462d018b81dde0f2607b501f581f8e0ffe07f5a3f690c440a060e4205ff43f8c1150165e93c008c905ec4e39a2ffc0c00062a077783f1c1fd68fda4e1b2188808b4045e0c8a8f7f8200a24990bd88cdb467d259100eb0875a46ed0377c1bec0dfb03810396c0ea00dde0463a11681174096f022f0247911de9c560417a265813340bf7032a0a278200a17b10abc0562056303b6c0fc807bc43ee23ef935ac64560bd88cdb4300818080c840679077b01e581ede07d907e701ff80bf40fee43f721888385c1c36422d01178322a1f06080288c746fb237680dd80e1a0417a11f825e41060140c0c770e0e85ff41fcc84540232237d91bee8dda037701cc40e680e9a063782c58597c6fa9114e0df646fba37680ddc0e1a038b01c643808845e047f04bc84932440d1bbe0e070248212e4097005ea455da3a391bcc1ca21c9e86f11bf509db04d304f682c9084e82f62162537f4060c180f04b90bd5058048fd06c582f6216190c3416261b8e335a0b7c1faa262e4626124c86ec46ef237681bbe070207438383c09229b9917ad08a708c90491489110d98270860e84eb4108848f421184e7c24990dd88dde46ed0377c1bec0e0f0232211544a34249919b68dde4a882377c0bbc0e0f03ad043653000251a0924853003480554834c86e4872da39791cbe8dda06ef81bc41d1e075803a283ab8dc5c11e80a82146a19cc8c6713cd0dce364907124713a1c511bb40ddf037881d600e8a10d947571b9885eba18504dd41a500c6445260bd886f24dcba37980c4c0c4703a50c0782002206910ee8d27434a0d3686a3849a849321bb11bbc8dda06ef81c081c1e10d94248a25684a3464c42f541bb11bbc951046ed0377c0eaa075a0c9890d98dc2040086d7a6dfd0d28552a0bd885c905eb217a932628c4703130c07869385ee840d41231123488f6362b049246d7a1b650d280d2e069f81a94db3c36bd0db286940697036e81b9c1065099690b3846f015a0d8bc2aed0e4a8e4f46ed01bc430aa0dfa08c9049a48dd823d824642e985ad415a040d410050bd8899604cb89cf82b286c89160e9b24495886c4834a0d4785d71b558a6a8d478453095f82f085e88417a26bc517411e424641a500d2a06e506dd86c90320c377c3ad41e6511cc04914da0a424470342e580b921e7a1bfe0720024305208200a17b1132c099a144d040142f623ffc0abc0562056302b1c180c0edb03c403d5c1f3407ce03f121f900fca0fcf03f401040104c0bf605fd865a41e76866236230d1e211506941bad0b3f031a01594a6ec27591bb41c4a1bb46c6a15768546117f0df603891ab8823c881a8583a458048d411f011bc425e09bc13fa15d4206a124c869002950271c0a0c1ad3434902ab80ab006910803259100eb08759475b23add1bb406ee0378837981bec0dfb072d81d400df20e36039083a781d4e0e2f03848231d08c89ad60d6f0251908bc096f03de21408331807dc4cc7a1714171e0b0e43308195008ec0a4744e70a2e8493231dc126c045504ed022fd09bc063a13fd0c3f031102c383ee42f5d356407bc428106989187e06220310818800fb88bef4587236bd0db086d9472f21cc10d28069506970377c1bcc06b206b5037380df807150463a119113ac89d7422d02278c51c249919b68c7702a301378351c8936029e02aed0e4a8e4e4727a1ca1330c8dda06ef81bc41bcc0716038d01d041c4e0e9706fd03a3813ac89cf4232218a509a404ae02e2827680bd289fe434605e1849326a0c157687254727a37680de2070606fd0251908bc231e34f2845e0463a37d90df88dda06ef81c580e340e2722b70926463b8251934dc87064cbaa37680b8a0712074b018a44eb42499128c87064707237680ddc0712038001c84139e8486050f052083de266300fb8998f45bd02e3c0b8a197648ef03ef934a219d04383238391bb406ee06fb19b484932336d0960093605470680d0a6c0a77053d0688034661a3d437701bd80eb21a38067d21164177e17a708c9092646fb81d10118e89760bd30c77039a03a68c2bc11912780165a08008b9f0d05a685d162e06e54374268550d280699020c834d81a7606a6043ba114923760429046d89168543832bc0cd486e146e321a501a5c0d470360145986732319ccd9c12490dca86e8434a01a641a9c06a6024d246ec11b6255a0bb28e7e43a021bb80de20df706f7811642324249919b68c77055da59100e4a87264727a1ca11bb406ee0378837980e9c0758075f01bd80dfc0e7e03a8837e81d1c04760463a119112ec089e02f4a31d833c288ae0269017650d0428ba19b6845942ea833e90ca80685068da28b90cac099b033521b850dc48694034a81b941acc6282124c8cdb44a32251c0a7819b146ed037d80e4a0e8703a601d70118e8464455da116808ac04ae022a829fc151e0fbb42f4a176833640cfa43aca1bb80df2664e192c59be19f6668a19b686f803a081d60332c0abb4547833e9175c199346fd21bc40e8c05e10bd304560b2d0c77058b818d00c7012b203422479c29c2864908dd823d83324335a1c9e86f106fd022fc463c1b8512dc86940d51105942c32377c72f42e1c32ec8439043784631262e573a0e4a8e4f4394237680de20de60383037e81d1c4126124c8936022f0231d1bf490f4437898ca8bcd07bc866da1c190e128dda06f301c941d0e0eb7055da17a914f405de19f5050632c70491424822398bff42cfc0c681906124c8c770c3d86275113c192b4241023f81f7c8946438321c251bb40de606f5837d80e240725072d83a580eaa0eb70463a401808b406900ca0861650b940b960c9e07dc859f02b9c31cc190218ee091b02c301f713276062932051936055da5d31147e065019af0cdb453d0144819f48cba19af0cdb466d219b10d040d1619f509560935069004932645030b2891e45bd017280b8c07024703a1f711f7c8dda06ef818880e0c06fc04a32231d08bc045a03de21408c7dc31dc11ae18e246ed037ac1bec0702038903a58118e8490422d01728172c05c603ee218a41f7c862231dd0694069701b940dbc0ce646338641859f02b9c238a8dba436f21a501a5c0d8e06cb81b14166c858042b2858a84eba134808b28b3e057382818162e11c546dd21a501b1c0d97212909264383038680e40075804a32401809600a8e0c68a25d82f7885ca05cb01f71167c062231910cdb4463a12f11bf48bbf0378833e91c9e0a7a1577049244932116808bc097603de21408215011c5424d236e91b768694034a81ad00dca0d4f06b3062a51bbe0e4e03a282aed0bd28536050f82e7c12ac8520454d013644fd431dc1c4e0e9703148275d13ac899b026c840b02056339a1a5c0dc60cd50926466da31dc08c88df646fba1bf11bf48dda03770377c0de2070603ac01cd01cfc0e9a07038393c0e8c0946480302a3811fc0abb448f229dc14f408eb067d231bc177e0b2e02ec85e9866da23980a78185945bd017280b8c07dc47df21a400c4418640232237d91bee8dfa46ed01bb80de20758070b0393c200c600e08ac0fbb4503018d0167e05650320a1b791a5c06c5057385808248a448882cc31bc2cac37983a541005124c86ec0383020bd114c251a08028ddb071f020bd108c0422144d092642f6225190e0c8e0e46ed01bb80e040712039082479139e89d642880406d0c32291a0bd888c746fb21bf11bb40ddf037a0395c1c4e086b44eb218682be4194818d41a120802892646fb21bf11bb40ddf037601c181c0e082f445301088bffc2aed151e33ea0c982fbe08028926466da11911bec8df7437e237e91bb406ee06ef81bc40dd8070603ac038581c0e0e4f0417a401808e8091e447f025190a780abb44afa2a3c175c33ea123c88fe128d0634059f815940c829549436f215d81a5c06c50b010926422f01518128c853c157706d146970d96860ba36dd0d2a4e66080285ec463b837781c0e0e27071f83a5c105e84d4023a0275d22aa09cf448f218a50a3c0c1a0a2b0926466da2e68173607e007c7a2f3d0a5810db207b04014493211a408d4091f42830381d1bbe06fc08c9052e21ab070246ed07208200a40d8092089cf4381213508484120820e812422f68100208008bd7435a036bc17de862c0a4684fc85eba315831f42ce90b3c162a0c9816b222aa301e2212190613ae915506278c0785c7815b82c3437e90bd286f10e8d05d62259040143ac21d691bb40ddf06fb0377808c88454105f0400424925cf112f40a9a0ba185e2d0814044a044b03bb829ac8694037094d883128c0788dda351d0d4886a5435321a500d2a0d2e034c81b101b7406e1036601b640dd0066a466b248dc08008bd747ff818f918ac067e067321a14195c10654343032bc17de8b3b03ef22af8157e056007cd83efc0fc28fc707e7016081f6e85c52ebb05ea45df0946866da18d01f748b3a422d01418111c08c746fb237e91bb406f103ac01d18200c0cfa42ea8bd684932336d151c0a8f04a3233e90e128de61d6f0dda0eb1040045eba132009920ec708dda42c03524100117ae973544038203817be0be62ccf0bd74b8705c642e461708431602f6c0be0063e4b53236e90dbc8694069701a840918891a423616a482002124908940896077701008080a15470b33a44dc9a1c100109248bd7462b05c21089408960201010142a8e13442ccf040045eba1010101e0bde02f915e082002124923bc048c448d25ba908d808da0253025382a8e16a6498b8206910b4085b0a5da32b82de4954a434a01b94996c18f91b7686de434a834b80d581152026896e38b5c25b302dc015e70a3083399192c5a7e13d4863e48318d6682002124917ae8a96029d04e542564127b024d2544c12ce047a047b0206913bc083e0a8402fbd0c7c94d51b5f063202780124917ae95e70b5ba1a501a8e06b406d78375809348bef45430259c12d40c6704fd233990c2c1a222d645a961afc06e102aa23359150e46b608008bd74b5221a500dc20cd64607023782d4c931709a1a215c40d45a48ae7449e809248d47035a01269150c4a4619ac86e14371237190d28069506970351c0dd406c009a9055482002205ca674100117ae880e040785a0518ac0cdf031f236e90dbc86940697036fc0d420dc602462528c3354100117ae8bef48ef036bd0db0848c434a01a5410b4047c047b8215c0dc20d6a0370040b0a5145914320c33590dc286e2434a01a540dca06ea03408ce682002124917ae8fff0af02263c099004c9076381d941dfe07a903d883d990f680f6a07b7858dd2c7815ea4543859310d280d3f035902469094c401e0dca0ce64b238335911b653520cfc063e49b68dbb838f238f91bb406ee038301d600e4c107826df0492454b02538123496191a7f04924b14833590dc286e4434a01a641a8e06b406a30126909188a8604b384fa8249219242c3e091a469fa1a501a8e06b4024d22a184fb4235c192c15ed429b02a582c2e8694035a09f68249234fc1b74048c4b04833990dcc86e8434a81a641ad406a6027d2259c24d41249124c8cdb4342818f913ec8c5f031a035a90f5c869509f081a9020f0049a4258025190bac045604afa1c290e188dda06f301d600ebc100603420cfa8af383399150e055444fb248546bf412490dca86e8434a01a641afc06a62b690400424922f5d2b9e840a0225022581ddc0bef491d836bd0db28694069701b841b9c135919ad15c7020022f5d10348d2748c4a1a5018ac49d208008bd7455f815801f8c15634adaa32582a948694037283399150e15b8029c85548360234b80d424636192c56ca09348a860aa904924ad3033990dca86e8434a01a641a7e06e10353012312a9c19aa150e04924ac221a501a7e0d5e06bf036e80dc2048c42aa218f90cd48686032c032bc09e204f00273056391a5c06a506b58559424d412491a7c06ae047da26ec12ce09f6435b21a641b362cea09248d4706ad01ad0093495730a30a18f924f286de44b3811e81a5c102c427e226ed1abe552e0924956502aa21b011a5c06a106af837180918866a44b3848e509f889df09cd04f0022e04fc8249233590dc28dc64372253510d280d2e034c8351c0d6806c0036f03518091888db024d22a1812ce055448ef863e824d211e811ec53ea13bc139a1a7e4636080090ab10350bd745ed02f6c0bdc0bde05ef85338235811890246224692a46840042492101408f808f70a89a25382a520cd64370a1b891b8c8694034a834b80dca06ea036011a385eba1928181c14f00a30853e8335410010924881a4225022582476064c066b21b851b8c8694069701b940dbc0ce64318063e82002101408f253860dd88dde46ed0377c1d0e075a20dd0a6e0a1912b119cd14f64325053c00cd494fa431f236e90dbc86940697035680d680d5f027312398673219710dcc86950dc10400466b253b50dc8841e034c94db86e3234b80dbc48de19ac8c17437121a546dbc1249125e0a86022e048e467343ffc1dbe8b461dd7049248f3849a859f818c4160e91080c830d46123506950d9506e122bb1343246310ae19cd06b409f906941b7506e1437221a500d320d4706a314c4820021249102c04660467012600f24079525f911b808e2046ec48d42f5d0c120c0f066b244d8320c1b840b52335a293e52160cd48c2f4370a1a5036e4100521b28ddf06ef020bd08a8046446fb237e91bb406f103ac01d1886bc1bb8380437680ddc0731039a113482880a4686ef082f847b94a1832e066a823e065c834a0d3f8249214c00a620a6603d401f301f5607d803dd2523c2926523a21921bf223f60bd7466b218289b7418c8240e5232085827da17ae86b406d782fbd13ec861608fd866a820022f5d1ffe136b42af02af8157e056105f703b680edc0f0f03c483e6c1f7e07e147e303f1c0fcc0fce02020203c17bc05f207bba1318285e94540a2c0513d18ce120706a381b94237613bf19cd0a87031f236e91b7c869406978351c0d8211bb0aa90492427804e540a72126a0960097b05430512909e0063e436f234b80d8a0b3e0b01055446bf21b010d8286940697034bc1ab406b4037281b141b8c0dbe02c1219a9087405060a1b863e864b8ce684932317c18ce13d746732115824729408128d049249df2317c279484b00493825ec150c141602aa235f90d8086940697035680d6806e503628371818ce058243352339908740658218b0926429b01a0028080ce6437321a541ad413b0446b84f9c09f889464283011680e0c88c746ed0df6834284fdd11ae13ff434a93fb824921a801ad41291122d0fff036801b58174c2d5a124c8cdb49f3825190e0c87084384a37680de20de60733839981d6e0cfa42ea82c582cac11580bac095f42cc2385d0de239ae19b687064384a37681bcc075c075b8401819f485d50d0909264232237d91bee8dda037701c180e68094642eb0598832c019a9225e43120924936c434a81a900dcc11bb024d2319c19cc8539277f10e61bef0a87271913b5454f012f823768d47434a034ec0d64045209e9049249c6a4e5427308927275306a0037001b88122c866a423d023d832e4124927328695034f01ab01acc06e60229014e813ce8a6e0673213452432843a04b3927986dd863e824924e51129c126a24f4351e26e00492435201b40093484aa16ad113619ad138802aa21b051a5e0dbe238b0a8605438150026dc937109bb84db10d2a06ac06b7835d80dcc04d1450783399192e286a1bbe377a26e00492435201ab0093488da09a3043a24fb069526d910061577136c434a935386dd91c5820022f5d269a84c8026481e950f680f6e08fd8335924341358031f236e90d2806b404fb22a1c192c339a0cfc0ce64543827d9240e1ad21acc279a09248a86054b01269129e1a0608008492495404cb108940896076721de8247c933705eba19a919ac86160657027dd0d688d6a434a01a5424e886e6235b06e146e321a501a5c06b4037281b7809f8863e45438319c6734124926129310094824c5c2318892e08fd82f5d1ffe066a432c832b80c2a11c6434a036381b2e0dae02c502eec8e3c349d0d2c8694069701b8424e88dce23610bd7464301e5419ac918c4370a1a50693c2f5d25e413020948232180f2a12fb19ad0400424922f5d0be212f542330477848bc1b850dc88694034c8351c1a8c4bce237011c408dd848c82002124917ae88ce096604a41259492df434a034fc0d8806e10335233590c2a11b802c1246ec0b52246a1a8e06e506eb046ec2388091a48d8212491b8c8d2e03600236c093484b404b5015510d000ce64657068885eba3218910c1249252092b2493a21a501a8e11bb031f247100dbc8dbe448d234b81a5e0dc603608236c19ac849a467f012d02aa4236c10348479093512b00c7d06940dcb0dba436f21a501a5c06e506e303399195c19aa09248bd7462b018b01ddc079207bf218f91b7486de434a034b81a4e0d47035a01a84231811bb02462246911b6049a425a0259c27e448f81d9c07810929a4a20910c206911ec046c0935040045eba30380c12060a093d8463024f29273040d2216c0b04917d0d8b0d27434a1274893a21a501a8e11bb08bf048c86dd063e89320499c24dc86940362119282492351c2376049a425a0155123ae1b02097c046c08bf091a854f04980167c19060d2a1b9a08008dba46dda1b790d280695069701ac01acc06a10276024690838279e0800849245eba2fbd1b5e86d946db21a501a5c0699069f81a940d3011bb08c601231123488db024d211e411bc206a23ce11de08c49236854392318319063e84fd219604ddc45fc5ebc100109249213422502258912c2f5d09f886b446b521a500d2a0dba037081b608c0c3359181c2fbe08ac251a17ae921405f7a487c23f6335a195e1a2217ae8c0e03250486419cc92070dcb0a87031f213f11b7486940d6912071b5f04004249247e108cc08ce040301250122c8a9e08fd83359240c8694238d0bd746d782fbd181c060a031f236ed0d2a069e06b3011484f5437191a5c06de238b0400424922f5d2376118c02462246923d4869406d781b9417de91d508ee0bd7820021b108eec1b9867342f5d1a8e86a5434a034b81b7406e1036c9181827804fc88e211ac88e5119c866b230380c12063e436f234b80d8a464a0dc48dc646e3a1a541a5c0d2f037501b000d8c11a3024d211e41034883e23250b3e0b350dba059f0640869fa1a851a8c8694069701a640dca06de037211b18249212f812f6126a1a8e86a6434a01a641b7406e10374018f90cd48cd64657019f867342f5d1a7e913a45eba351922fc8699060701b9066b41249129c094f02aa22a1c19cc864a21ed0bd7469f81b100dc20cd648c8a34b80db20bef430482cf8583c12490d4a049a425f0236c48d4100110de043910350bd74693a1a610d28069906dd01b841b6c0cd645f7a303831f41a851a5c06de0c7d064a19cd049245eba34fc0dc2048c466b212f80c98049a45f7a1a951a5c1b660aa886a1469706c0855da4555229804d404d30a7e834a034b80dca06de213305ec460f915c8351234bc36342fbd0c98335a0c221a12139e84fe44f589da864b06818635826b84f7417b113ae8c36139f0400434b0357c2126206a0d808d2e1b8d0cdb42ea834182cc436bc5f7c17b1227e0c0744df8273d13ac89a6030c027684ff417b115be04d60597218304ebc2fbd0d2836be150e339a0c7c91051b8d0c9619ad0b160b2d0c9b046f8b5a834a8d7f889686e28370a1a5035e41a54368437e921e886f102ea81d185eb410c42484377c1c1e251a12de1186086222fe1bbe381e0bd88619030c0d1b842f88c7866da1c190e128dda06f301c941d0e0eb7055da2f590bd485d521cb092644bb84391157685d5039422f591bcc3a3a160c86de469706c583188641869706de8830894684932336d1c1e0e4e03a281d6821b2894642f5225dc177e0abb46838cfa8318068188738abb84932336d1bec8dfa46ed01bc40e0c075803a30251919f48bbf0bd50ddf0df9054919f506ee0e690d1a19f50926466da2efc12ee0cfa455da1d611bb41c961bbe393a1bbe1d16177e33ea0e8a075a08030bd684bb09468200a17b1132c076603c003d580f64079942830111420b289cf46ef8e278249212a009521a06137627da0a800526146d040142f621d551d5c8dda037881bb01d1e07140603a41b409c209d6443d01104417c41942114190620ca339a0d2a0d6a13ed06d946970dce86ed0e8785eba349d214a422617ae8d474841a1a5018ac41060bd8860c060f0cda854389f686c32361d0d28069506dd01b9820ca423a0a9412f2080090050925058c0b15058a166d04da09cb06ee0e8906ee1c7d0dda0376082f85eba31f90c808c56068f8ce68693a1a590d280d2e06dd0373883ec351d0d4c8694034c836e80dd0106506732347c320412490fac126a124c84c104c389468835049283812381d1bb40ddf03ac01d14200c17aa0bd88c4e03120c078338849a8249212606734347c0c6019061a3c190211d420be0d2a36ee116e206a1bb41c1a17de881a46db21a6434c410904ebc25685eb418944eb41d68200c413208028e0707138414509228424139f040146ef0381c105e8480092106fc070781d1408c888c74493217a917ac89760257094686ed06ec86dd0c7e830709cf829c014942aa410051bbc0e0702482124509000474105f0926438921c511bb406f1038301c10128c88fe0921050209f50a8713f50c67029d09ea8200a17b11bbc0e27071f81d24139e89d7461b0301d18340a2e423a01380417c1005124c85ec426a01354180e8e8f43a4a1d291bb40ddf06f3037d81c1e06f20463a2519117420be0c6427aa141e285e140c13ca2002336e1034849a434b234b8352c1a440d2433ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18795 22890 == pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18795 22890 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 85, 90, 110, 113, 121, 123, 145, 169, 183, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b60 b61 b72 b84 b91 b96 b103
