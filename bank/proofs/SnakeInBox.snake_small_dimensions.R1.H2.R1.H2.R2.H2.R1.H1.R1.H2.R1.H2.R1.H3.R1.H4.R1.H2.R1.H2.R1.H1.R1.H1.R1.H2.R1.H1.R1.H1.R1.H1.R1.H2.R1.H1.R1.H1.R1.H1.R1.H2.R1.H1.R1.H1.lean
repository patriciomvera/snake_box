import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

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
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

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

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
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
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 4496580611))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 13087334531) (leaf 9866141827))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 78624276406403)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 9346855575561)) (.fork (leaf 82209907429036952849072140) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 48929945346057) (leaf 31337759285257)))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 84628054252200188107210772) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (leaf 12550660251))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (leaf 1318945))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 55528088969221))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 125906229436549))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (leaf 88858040197222780681601030))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833158153) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318121824421) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 1400875) (leaf 90068884532266470469812234)))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 1417261)) (.fork (leaf 33538124898317) (leaf 59926403964941))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (leaf 1433647)))) (.fork (.fork (.fork (leaf 34637770743823) (leaf 61026049810447)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 65424767508503)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730988573316399126)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 192)) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 55530505183301) (leaf 55530505150469)))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 1646665) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 48933166948361)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 128107132035271))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107132035269) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (leaf 59929625468941))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 114912724033677)) (.fork (leaf 130306960662733) (leaf 121510062301325))))) (.fork (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177109791426989342916)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (.fork (leaf 1695823) (leaf 61029271330887)) (.fork (leaf 52232104501263) (leaf 61029271330831)))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 131406606508239)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (leaf 1744981))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 134704470319301)) (.fork (leaf 117112149942421) (leaf 134705007206597)))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)) (.fork (leaf 135804116164807) (leaf 135804116066455))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (.fork (leaf 67626206978075) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))) (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (leaf 16309346531))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705544192197)) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 112434676557187077582389332)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 2023543)) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 140204310323383))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (leaf 250))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727731888189) (leaf 153543024963568506460930236))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 140204578889967) (leaf 140204578693311)) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4309257) (leaf 4227341))) (.fork (.fork (leaf 4243725) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4309265)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4210967))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4210975))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4210987)) (.fork (leaf 4243755) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4358443)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4227385)) (.fork (leaf 4276537) (leaf 4227389))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4211023))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4227413) (leaf 4227417)))) (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4325721) (leaf 4227421))) (.fork (.fork (leaf 4243805) (leaf 4325725)) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (leaf 4227437))) (.fork (.fork (leaf 4243821) (leaf 4309357)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (leaf 4243829))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4211071))) (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (leaf 4407695))) (.fork (.fork (leaf 4407703) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4538777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4538779))) (.fork (.fork (leaf 4440477) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4555181))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (leaf 4407731))) (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (leaf 4555191))) (.fork (.fork (leaf 4424129) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4538829) (leaf 4424145)) (.fork (leaf 4489681) (leaf 4424149)))) (.fork (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4538839))) (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (leaf 4407783))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 1204235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 286731))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (leaf 1532043))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13691347020) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (leaf 1597459))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13690830867) (leaf 1794067)) (.fork (leaf 1204315) (leaf 1925139))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 745507) (leaf 1794083))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (leaf 1990819))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (.fork (leaf 11677884462) (leaf 12080078900)) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 14698315828) (leaf 15772057652))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (leaf 1925179))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 745539))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (.fork (leaf 13691150412) (leaf 1925211)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20711f448b4a613e60cf306f982f6c117623909894cdd4414620d0b1714c33cc6c5308f31f58498a610920ad305c582cec4453315105644f0a61b4230f106c88b0c450513829842c839e250533bf106c783da45f913fc9878a83c7a5f930c0106248325417da2f490bf782d441ea23ac90474830a4100e0a0705dd829ec1b8e0c7b1964839024d930cf3070d4eb264e9222c91964c3dd46e9122c98600831241c820dbb063d82eec14f60dfb05038f98417112f49865c8a5226e930ab5060649d2618020c4906e383f1c17760e7b06dd8201c2ff6364107204a52618920c9519248ca24115208e90468830a462820cfa9924c25045892344919044b1264212344986c188e2416de20711824c23cc13e61ff30679837cc10160bdb045d82d6c47212389840082f645a223e8906798302c1a160be107e0828c27d130801047982cec1302239107e0889c265130ab5040e8a22410f60bfb05e38ac241819288994f88312261130f1f044282dba7e130bd1078f8221416de3f7110384ac2618020c4905c483e2415420ca90720823441b760bbb067d48426180209b50560824341f120fc7073d85fea64130c49064a822a411d20c29040382eec19f60dc71f28823427fe30f6d1b784bfc61af608269bf8cd14413e527f19a388277277e30ae105b782ad4158631d105e3821ec1c4e25509cf8c3db44d6129f1857d8389c11a20aa906264bbc61eea0e409b78c212415a6099d04ee83a7416ba0d5d1678c2b2418660a4b040582aea51e3346104004c3c6586220b09078c2f4414613f71864a8377415a608f304f987fcc19e60df3040582f6c11760b5b118888e441ec60b630bf783c141e3e267184d182e8c54e308bd0411830ca44e30a31061d8202c11153471842482b4c17160b3b14a882b2240e3080107d083584130137b185138389c124e0bbb043d835ec1b76080705fd83e1c55a2235094d8c389c10f60bc690d8c99041c813eb1840082584174209809358c212415a608f304f9833cc1be60b9b0425822ec133a09dd1ca882b2241630ab505268289c1c4e0bbb043d836ec100e0bfb05e38a4c41b1e0ae11ce882dba52630c49064a82074181a3a311b18c23a419d20c289d18c300417120f8905508d58278630c73062a4b0c6192a383107528363a70630c95057082a9416dd20318439830ca7fa31ff107ba831b26fa30b87043d82a1a77a30b6707a94af4617360c5b067985fcc1cb60b3b041d88e4273a30ac318e84a746133a0ac898e8c2ad43fda090c9f68c30041a72093904cc833641c812ad1860083124192a0c85054c832941af22c11072083354185209f1040e82e226ea30ad1040282f441e3d2b51856482e44130123519728832527aa30c01050887f841c812551864e8313272a30e9d14a8c3d741865315187ce830ca42a30a2905644f946136a090c9728c2de411aa09789328c2a641a713a5184798a94610c209809928c368c18652251845e830cc1ab6345186f9822ea48a3084904b4835a41591305185c58212c14960cf306f98202c17b60d5b055d88e461bba0ad307b182d8c1446092314c8c22f415460c3290c8c33cc11e60e6104c04da4610920a2b063582ee418aa08b90ff2820ac159217f306254e24619e60c6a9448c32741c9930918bf283e8c17a20c550635833cc1bd60e1b068682b3246230ddd07c18f5825a230801072d82d6c19e6080b068587fcc14620ed104c04d846192a0d39071c822141bb1321187798286a44230b9b11508316a58230c9506f2835e248230c5b04ee4e046121a0bbb06e34c04611e61ff306798202c17b60b5b1d204ef86171209a106fd82eec1ef53de187698d08419a608d3050983e4c1a6531e186fd87fec17760d7b077382b9c72413ae185ad8202c3fe532e1853d8379c68413ce185ee825ec51c20d7b043383ef251c30ed306dd831ec66420bbb053d83e4c16ce0de706998284c19a53d618621822f25ac30f891ab0c39c41c812561862482e241f120df107d8830a27cc30bf106144b98619e60bda9b30c2aac1d560cf3077982f6c12b63a409e30c202417da0b889a30c31841ec209809c30cee843fb20acb04e5833cc1be60e5b0fed8e902774308011ad08e90416b6080b0ff98c6826b43080105ed833cc11e631a187a08260243430c0105cc836641c820c9f066c82f1418bd32a1867982e6a45430cf30bf98396c10763a409250c2fc4171138a186cc8266461430fbd1050c3b641c813f2184b583d8c2fe6083a9390c2ee419320aee9590c390466430dbb063d82eec14f60b6706f38e486684208d29490c8d04171131219a108334a42430ddd04958396c117a0dfd1d10c7ff41df12a2185308238413012221841d831542fe6096a9a10c32541da60f7305b9834ca60430bdb07b14808613320d991ee04bf06140e0fbd13e0c29ec1f4d3bc1860082f7415320e991ee0c39045b830fbd04bd835ec10cd39c184f88268253830bbb06d34c7061e2a0c2890e0c33cc1cb53ec18643824e25d830bbb06434db0618020da7043382eec1af60dfb04bd83e2413820e409260c3bcc2fb538c1862483254100e0847061483c5417f137418ff882e224e830f6305b18ad0614463c8099a0c369c46830bbb06fd4f506117a09a305b183be417b60cf304954c5061776080690a0c29641eb22a41040f4d9061712264184f8830a27483384106ee4a9061c0a0fa3077c489061db20fbc9e20c2f7419860b4307de4910617b60b629c20c2d8c1ec60ea30611822f27f030f59049c4be061092091d056949e0618920bdd04d2821dc139e0edf061f82cfc1a8608c307de8369c1f4e0bbb053d837ec140e3a8185c483e2417e222818638830a279030ea3045e4b20610920ad30fe9820cc1591288187528325261030bdd07a18250c1f792f018be68348c1ec5270184618350c1f792b0185ee836ec12f60bbb06bd8321c10ce0d39046183ef262030e410614831ec14f60a069b00c200410920e3f07df837fc700122018400821241f5e0c6f04b78e00613020ac904f9837cc1095) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5b078f85fbc1de60df30491831441d720d2b0425822ec18660ac9070a837e241eb0deb070d8396c1a1a3fa493bac2f6c19e60e5b06d08ad5246eb0c9507d183c7c110a0da11ada4e5d610020b9b062d833cc2fe608f306f58386c1cb6083b06868fe941a820da304c0828846a8a0ccc943ac20041bba0b830421822f41cb60b5b06798202c1a161ff305188350454a135b5857a82bb469aa0eff145a828c41a16088b06798202c1c360e5b059d830ec796b24b506b1822347f4924b585698e2d61b462c34945ac2b4c10a20a511aea8d0d41b4633351d9ac33cc566b0b3b161a4ccd610020ad3060582f841442363506ce8323418660ccd079d83bcc12353635842482b4c16ba0ac905258202c15762c3586ce830ca686b084905698f7541aba0b5d056482e2c14960cf3040582f6c157633d586b18388c18653dd58746832344da935d5856988b5465aa0b5d06ce83a34191a0c3306d189b561ac60ecd156ac9b2417b532d585d08d80245ab08bb1e6ac37cc13e63eb09a6ac32541e1a3c29187c8ad5416b62f050405832943fe63eb106c74ad561002084906ee82b4c76ca36e506798302c1c160a2b05ed835045c2a0fa307518368c12c608bd073e8de5412360ef305e583cec11720c33059482acc17720d509bcac20041092231505f08288410422295066682ca41a1a0d511a4a82fac10360ef304058252c18560c69045c82a5417712295842482d7416523495842482b4c15920d5106258292c2fe6080b041582aec11720c33198ac33941771231584248fac4174209f306f985fac1a1a30e505ae82ca46c012e1586ee8358c18fa08bd0bfe82ff4442b084905698b79412360d1b077985fcc1f160f3b04dd88f9419660b2906198af96159233e5870a839ca47cb084905ae8bb925bcb08490566827341a1a0b5d0ff585fcc18962ee5859482b226dcb080106ee823ac1bd60e1b06868e394159a34e58bfe8288414e938e586d18d51461cb0ccd064e821d4156a0e4d14d88283276cb0ddd05188342c1616088b067983bcc101608f306e5837ac1c360e2b061d834347f4a0fa307518258c117208bd073e83ee42fde3eb106c78dec4193a39249fd2cba641bb92fa58bfe822f26f4b08011ab48ea94178225a50518835041302263917a24969615a20bd11b9c83c7c1eb21ff9042382eec144e3f049d52c3774784a0a31076882f441ba20f1f1492833cc17b60b631d5483d8c1d4608bb045e837cc14460c9d04f985fbc7d620d8f1bd88e496156a0e4c9492c20041802084906248325411e60b8b04c082b2412820a29157c4f096578a0dd1101282f6c19e608f305c588012404b08491d5482aec10160b29052582b22578b08010600837741a82254507208bd1419e60bdb05b18eaa41ec60ea3045d822f41be60a2304f985fbc7d620a9906c7825e46f620b87043d82a1c7e0a0d3897a2c200411e60deb070d826041a1a0a210666835746a8b0b5d131449516100208490624832541b760c7b05dd829ec1bf60c8705138281c7e0a0d39049c828646b0a0cf3047982e2c1bd60e1b1f58826041a1a0d8f05108333416ba0ac905148a2a26b0b084906ee8382c11560bdb05b183d8c1f460ea3078f822f416b20a2304be83d7c2fde0d51064c838a41a520f9f05e2831127e0b080d14484bc161002084905698396c12b60d5b05ad833cc1de60df304058342c17b6091b042585fac11761ff3068689fe4400a0d4104c082884159a0ccd06d182d744451280587ce82b22600b0c99069c480161002084907688374456a127f986008212418920c951688828c412820d6105e88374416de0f1f0564828a451f20b6306c18dce455f30e4107dd831ec10f60a7b06238281c63823750947ccdee415a530f9860082124192a0ad306c8836341f1a2e59154c82f041b0227b9072d8356c16b60cf306f98202c1a160bdb0425822ec3fe60a3110388fac417a20dd105b78363c1e3e0ac9065288ae41b060b631bdcc368c62a127b9864a837745a720d83118882dbc154a373905188342c19e608eb06f58386c1a1a22b9078f83e8c159a17fd053a48ae618020f59049c8321c130e0bbb06bd8211c104e1ff90450828326e730ad105e883c7c1eb21ff9049c8f4e65d820846969ccd5a414620ad105e8837441e3e3c3906c78fac411e6263984f9833cc1be60bdb045d8eaa278730c9516ec839541eaa0ca507928dd4416de084706b082eec6c020cfb06838361c1452382904684b76610920c491d6c82f6c19e608f305c5881c415920b6f051489d6275b30c4906ee82d8c75520f630751822ec117a0df30511827cc2fde207107a882dbc4eb30f591c6087fe417760c4705238321c10f60a7b049c8301c11f61ff51ce0830a25cb30c95192c8fe646ad23f0905184c966192a0e5b05ad833cc10160d0b0ff9828c440e20bd118444fe66192a0ddd118882dbc110a0f1f05e883e8c14620d0b0445833cc10160deb070d830ec1a1a2e9985668358c2ffa0c7d045e4aa6618022c311af48250415820b5107608b4442fde261906c7894641b06231105b7834e4190e0e8705dd839ec100e17fb1a5449466100227291ab4828c47d120fc106798302c17c12619990c8fa245a523eb0990cc32541b06231105b7834e4190e0a8707438261c1776087b073d835ec108e08a706738209c155a226905aa8c4a26bd30c010624839041b760fbb063d82eec10f60a7b067d837ec1a0e0c8706e383c9c188e0a071a548363c48d217ef0468828a4195209ad1a348f9a41b06231105b7834e41e260c589ab4c342c11160cf304058c5a616760c3b1d544f9a612c23e8905d08d80419e60dd11934c342c1461226986c182834175a08d29a34c25845a2124698624832541ea20c2904d489ea417a23fc91ba849ea614620d0b0445833cc10160deb070d8396c16760c3b06868eaa41b060a0d043a833341aba26289d54c377415a60b6307b183a8c1b462a709a54c3124192a20a91454c30a411d224a09054c3124192a0ce9065483e224e53094105a88b4442fde) (ReplayFast.packedGroup 6 0xc0905c9825b261c70ddd04ca8914417160f8b19b18312a76c70bd910b18ff0a66c70cf3077985fcc17b60d2b04158dd741e723a2098b1cbbc41419216384008300410920c4907688374417a20ded1951833cc11e60b8b04c082b2412820a2906148d68c7a460e99075a834e4560209870720835ec1eea23229ad1c3004192a08531b218cc841baa0e411f5883b6411ea090f04f88ef8265470c01066d83b6c17b6362306b183a8c1c86087d1e918214c6c8633211a1083b9c17760c871e2148c8e104e0a0c9e91c300417ba0fbd12ae8369c17760c8706e3824e41d423e429b11c377417ba0ed3063e8390c164609fd05998cf0a68470cf31211c3b6c17b60d63063e8ba0a40470d5d17214ff0e48862ec305ed833cc171624511ede4cf0e7d860fbd074c834e4190e0e8705dd839ec1dce0ce713414fb0e4e860ed29761c377415a60f69123e833cc167620f506d183a8c186608bd0599821f417ba0ed306f68b50c1f7a274386d383e9c17760a7b05b38379c4d052d4385ba8214c6c863421077382eec1b8e3e43855a828325c87354504ee4d90e180208d319908339c1cf60e871e21c34e412720a9910504910e10020849072d8356c19e60df307058342c109624511f5e4ae0e1bba084305c1822f41ab60b5b06f98202c10961ff312288fa0e72da28749741c32cc1645368399418247a4d0734211d41c34cc172608d29941c9c0c12b60d5b0779837cc1a560ceb048d83f2c2fd63f03879c8343417a22d3c9381c2f446ff93b0385ee8201c140e2ddd05dd829ec190e0fa7069c824e41d3222409081c33cc7c0708f310384b80e1c260d329b01c2eec1eb23ec09d01c334c54070d1307de4c80e10a608d29101c3e8c16c60bdb06798372c125608eb06f58386c1e720d0d169e4dff6192a0d831188839bc154a0f691ede8c7f419e6247c92fece8f41f7939fd84008faf4109131fd86ee82b4c167620f5065183e8c1b460ea3048f830cc117a2cfd8599821f461fa0f59046c8957261fb0c950769824e4190e0bbb042383b9c180a0895069948df61bba0ad306b18f47418fa088d045e8fe9417fa091b068d83bcc2fe60f3b04dd8cf941865227d85698367418660da31986491f61002084907058342c7d79207d853a833327f7b365d04188321c17760efa9ddec2eec1cf60ee706738e4827b7b0801042485f6c18760ef304058242c11163ebd851883504617936bd9ab48200410920f690518835045e7a20bd1d5482cec19e60e0b185ec2ca41aa120bd85ed833cc5e892f3d85698e90414a20bdb1a1a833cc1b462b349e9ec31741d652d3d84008c4f41bb9253d84ee8357416ba2fdc989ec3e8c13f20acd068182c8414e9263d9bee837ea747b0e99069c4a8f615a60deb070d82cec1a1a0c3306d183b32707b0e9b042e4a0f62fb60ef304cd821727fbb0d2106344bf76431a0bda9beec2eec118d27dd86b883aa277bb0d5d06194af76159233dd85ae8277247bb0ba3050a837e25bbb0c0104038281c17760a7b0643831ec6b393edd85698ecd417b536dd86118eb724dbb3a9d04034eb7610860f62956ec37741aba0e7307018273259bb085512288a37416c538dd850483b1251bb2e6105c54c376654209dc906ecb2747ebb09dd05ae8ec726ebb0ddd042a891441ac60b630425831f41be60d5b045e4957617ba3bc107de834e45d820da69f2ec22ac18892e5d85d1830ca6cbb0d39049c8236477812a5d87dd821b410f60aa69e2ec36ec18f6097b05dd829ec1af60b6706f38219c17ba0ed319908d08410a60b9306698f6761f7a2d9d8509834ca6b3b265107204967617760a7b0643831ec1f4e0d39174ec390417320fbc934ec369c1f793a9d85dd82d9a553b087b07b34ca76192a08850642833ba593b0ad305cd8316c19e617f3059d820ec67a93f1d97f6837447a3a0d5d1d8ec212415a60d9d05ce8b3c27a3b084906ee82e7415920b8b07c5833cc1de60cdb05ed8246c1ac60c7d04468390c2ffa08cc9e0ec37741c360e5b17d282332703b084905ce8223415920fa904664bfb610920ad306d183674173a0c33055d8202c1496338c9af6c377417060843045e8396c12b60d5b067983bcc1be60b9b05ed8246c117634ed06d18fa3269db0ad306b18388c18660d5d04468d5b27edb0ddd077f8e73442da0b830421822f416b6080b0ff98e5b26adb09dd077a8233272db0801076882d841301216d8400832541efe3c29057683b4417a20dd1078f822146f5a0b5b040587fcc13020da104b08bc14194a0d8e9bd6c200418020849064a83774154a30cd1492833cc18160a2b063582f6c549a0d63063e822f42ffa3d2d045d832ec15760df30bf98202c13e6082b05258260411720ac91002825041c820f4113e685fbc11ca0db89e96c212415a637cd061983574193a222d056483e2c18960ef30bf98246c3fd60d0d0466488b610920f2906d082ad4691a324d07af82504102a0be10412831526f9b0cb3056949f36192a0dbb07dd82eec10f60d870623835e414aa08049ce6c32541bba0fa3075183d341e3e0885106682e6c19e60e5b045e8210c154a0f7f076883744524a30cd84088dce2419b0801064a82774193a0d6d142683dfc78520ed106e88a934429a08bb06f9827cc6c9a098090a6c325451f236011b26c2504156a0aa519264a9361b4230f89926c30041c9a0a2705dd836ec1c82081112d24a13610920ddd0421822f41ab60df30425822ec571b28f919c6c37441591238d8659830ca7b1b0ddd06f58386c1cb60d0d045e85ff41599218d8679898a27d1b0ddd05698210c117a0d5b06f9822ec5869228d8678833b2791b2b3505694b23617fa0e729a46c325416b20915049c8f4e42ff1208d856982e2c1c9608eb070d82cec586a330d8400821241bba0d5d04ee827341dea0b9d0bfe82b241c2a0c690690829d24c1b287507bf8bfd414620d0b0445833cc10160e1b072d82cec18763cb511ba883d25feb0849064a82b4c1b2228b5077f82bb446ea277506b1836846b6a2b5504428321412b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac90ff18385418aa0e731903823b413260bb105a283e141b520ae51eea8348c1f71320784c988a3416893c078569830cc16760cf306858322c11560fab063582f6c14762f0107b182a74173a3b1d074687f8c63f60ae507c282224176131fb84248315417520a30977dc21241bba366118088deec74820bdb0fed833cc1be60b8b07258386c1d7609cb064d8c5ec117a0ea319bd82e741591337b86ee82d741b3a399b070a88e6c1ce609031c304c5ee1002084905ce82b2416ba0d9d054e8e66c1b460e1511cd8a3c413020e19164d833b250f70d5d13dd4c1ee1cb62e9b1fddc33cc1c4630209bddceeec4f770d9d1ccd4eeee1002084906ee82b4c13a60da306ae8ba6c16c60bdb0bed87f6c10760a9d05ce833cc1de60df30bf982e2c1c9608cb06e582cac11d60e1b049d83aec1c560cab043583d6c1c760bab064d825ac15920e15073988e6c1302363b061182234117a0e0304664d8ee1bba39db04768a0ec2fba0a93156e87f8c150a1fd1045c8d96a50770ddd045e8264c14ea0f350412833c4139a0c550fe88ee6c12b20d1905a28261411f939db840083d0410020ddd1bad8315451b617dd05498ab743fc60a850fe8822e468360b411c6dc3e1415c928db86ee822f41e6a0ced162d8264a6eb70ddd06ca8d56c117a0f35047e8304c178a09929aadc20041bba17dd054987f8c150a092505a0821126cb7080107a08d06c19120c550572836c41f092c5b84248315477360d19047e826144f361fd106d4825641689279b84fa8273277370c1305728246411f9239b840085f447fba09cc9acdc27741aba3f5c9ccdc2b4c5d360c331d208b98416752e9b85698396c1ab60cf306f982f6c11763c9b992882d8a593708010fec8308471370ce104c04a26e15a635ed1d8d88c441ab60df3045d8a2aa76373eab17b54ac6e18020c490458832c41b120e369a8dc2f741bf617fb05dd839ec1b4e0e8707de823641271261b85ac824e274370bdd06438feac17760853134e4b06e15060fbc9a0dc25441f71241b85ee8201c140e0e0705dd829ec1af60b6707d382f9c61552beb86ee822f41c860e5b06798336a6bd70a0d064a833741a260cd307a983dcc175a0e5d1375c344c19593aeb87098abae16ce0cd29975c34e46fa20a789e75c384c19a52ceb85dd82e64190e0d389c75c369c7d860bbb07b982d9c11a52f6b86ee82b4c1b3a3f2b19358837418660add059d83cec157637ab067983bcc10160bdb048d8292c1ac60c7d17d28e07264d70d5d1f8e8deaa78d70ed304038381c17760d7b05b382f9c5c0609529fd5c321c777a0e869bd5c8df417b60cf310464aeae1bba0b9b062d8b27419e617f306ae820ec1ac60c7d04468f0727d570da305698f23419e60d0b06ce82e74763a0c3306e8828c445aa0851199a4a2ae716a3f2a9855c3ef44157342119014fcae1cb6095b06ad833cc1de60df305ed8252c19d6091b0425822ec1ac6080106ee82b4c1c460c3319868e0742ffa21129515c3c3454262b8307b48d0aa58570b5d14024d0ae18920ed318658e52c1a3a0b1d078e8227416fe33e306b7837b467970c0111658b44c1e460eb5074c834e456020a8704c3821ec1af60e27041383934141a0b51177848b2e11b2085305ba824e410da0c871465c2eec194d30cb862483b4c18ca0a6504b28cf8c10de3d4b1689823644c253d4b879183a641a7237d1073c4e52e7e66314a94a5c214c1f79314b93458cf8c1cde301306e883b441002084906248db8c19e608f305c5837ac1c360b3b04c082b241a1a09410514830a412c20a0f050e8325415a608e913a48862c1aba3e8b0599830ca43173cf304664fa2e12ba0bf114908eb8a4d170ca306d183a8c67c60801042483124192a0ddd05ee82b4c1cde32b3045e821f447e60c33059d822ec15760cf306f98202c1736247d04f98292c1ba20f4d076882b2413ba09810514835b412823eb106148283c1e2a0ab5047489d24141a307307de8369c6f660bbb05f283dcc138e0bd491f9c2ccc76e60cf317798316c2fe60f0b1f79837444c513ef39cba828c25de70bdd1721835b459e63ec307de82dd47c853cf3843a8f90a59e70bdd07698371c1f8e0bbb073d8369c1dce0ce7123983ef24ee72b8d04244edce17ba0ed305cd891f41ba20f4d0768827741f3a0d6d110082504156a37b307de8c1cc141a0dc707e382eec1cf60ee70673891ce1a66342106c98234a60e70c0105ee823d419062b209bd9c3004192a0ed306d382e9c1f4e086705dd821ec14f60d7b06e38311c1bce097b0506834cc1c82089507508301265670849072d8356c19e60df307058342c109608bb15c68e7f27e670bd91d994bcce16a20dc1045683932766708490624832541bba0bdd05698de4c40a636e30679823cc17160deb070d82cec1a1a26d3061983574783a0ecd043e831f41ba22d1306b182b2411b2083b0514824e42fe60c29064383a1c18b60f1505dd839ec4a7a084707738339c1ada0c051a1083c0c11a526d386ee82f7415a60ed304e982ccc6ea617dd043e8864c5a2608830631824e45c260d329ba9c200418020ddd07698398c117a3d8d04fe83b445a260981074c825041a722b0107208321c1d0e0f5905dd839ec61fa0d6707738339c14c609731a108344c1aa5205386ee82b4c68460e5a9bc9c2b4c19460da307518864c1cb60d5b0679837cc19b608bb07218b3f418652193842483124192a0ddd0569822f410fa2d13046c824e461fa0c87059982eec18660847059d82aec180a0cf3040583c5448fa0a4b06148374442a12d1385ee83ef44aba360306d34a44e1d9a08cd1089c388414e93e13856e8f0725c270c8705dd83b9a4c2709391e9c82fe25427341317f18904c183d3c13842182e0c11793413858f8904e1f4630e31409c2f446027247d06798f6f441e92fe395c18da0c76c635e304d78cf8e462223e385ad8202c3fe620709af1c3e8c6dc60cf306e5824ac11d60deb070d8fc0a6dc70ddd121182b4a75c70c010769836ec194e0ee70720834cc1eea) (ReplayFast.packedGroup 6 0xc9506ee82f746a3e22e71e2f8360c10860b83045e8396c12b60cf30779831ac17b60d2b12078358c1f46081f04428dc7c593e0939069c8850411b221a11b6083ef278bf0f6305ed85f6c10760cf3077985fcc1cb60f5b04b58903c192a0bdd1b678dc7c593e24cf068983c4c1c26362f064f8fb0c17260b7305e283ef411a60c5f05b38202415b20b1514474b27e18920c95076a823a419d20939069c830a44342241a9b8fc321c1d0e3a1b05dd839ec1a260ee706738c4826a3f0bdd06dd831ec12f60bbb053d835ec16ce0de704338d084429e08d31c5b8334c1b262a029a0fcfa3c17b617db041d833cc1de617f304658372c15560e1b072d8236c12760b3b075d83d2c1c560cab07ad838ec18b60da11b774bbbe708e09889b77c200410920ad31e47830cc6bda0e310498834c416620817073b83804160209b306d183574183a09dd04f0822dc6c5e2c4f1a5783124192a0df504fa8273418620bd1045c83adc475e3baf07398324c15260db704048245416b20d8905c48271418e208e90663830a410f60c069dd7c2b4c1f660815134748ebe1bba08bd04ac8fabc435e0a9505c283df41b0921af9e6b839ca7d5f0c1304db823f412e20b1906c4821e410120a9505a2836da695f0c95074a836541ce60c9304fa8273418620bd1045c83adc10f20885055b8a33c1ee60b5305b38339c17760e7b06d383a1c429e388e9b17c32541bba0bdd076985f8c1a260e13069983b9c1bce0bbb053d8321c16ce0fa710a783ef413fa0853045e8234c166a08fd04ea828641a7125cf85c78203c146e0c17068783a3c1e1e3c8e9b67c3124192a214f13c083e9c11d20ce9053d8281c185124cf93878dd04551d28cf85ee83b4c7c9e214f16a782eec1dce3421069982e4c7f56364312fe4b53e17ba0c8705b3834e41ea60e9914a54853e4e020bdc9f27c3b4c1b4e0fa705dd829ec16ce0de71a108ea3c1a652c4f85ee837ec4e1e0bbb04618350c4d39204f869b8273c125e3c8e9bc7c38fc167e0faf12078d084184a0fc5064f8317c1e260a5305a94a63e1ec63e8f052183eba7d1f0f6317c08d7b26d1f0f4d051849a3e1cb20b029d47c2e4c16a52a8f86008f1744e1e2d609e47cd23c5c1e2bf69a47c210c491f221115fb4e23e7f02365c9447cdf741389308f864a83a94171d3f0f8ff2831525e1f0cd31b87c9b741851270f86fd87fec17760d7b077382b9c62412d0f86e382d9c17ce0a0d1a1083eb411a5210f878d8803a7c1f32110bed4b83e1bba0b9b062d833cc2fe60e5b041d8b03a781f325106b14b03e117a0ea306b14903e10920ad306d282e9418a9200f8716833b27fef0ced0fed837cc193527f787b28361277ef0e0904b64afde10020ddd1acd835b471ce0d83144d82ba41dd209e906f482fa41a2e0b37076782f3c1c5e0b2f0657824041e020c3d049e8c6dc7fe208ed14bb82b4c1d2a0e2504128390c19b60cf3049d82cec1d76099306ce82b74528d2977842483674173a0add1edb8368c436e0ac9070a8c1dc19e60e4b0555823ac1c36093b075d8ab5a60ef08ab07d5831ac17b60a3b062a8358c3fc60d2304448e36a7b6f0ad3061982cec19e60cdb05708390a636f2cb70407486de17160f8b067983bcc17b60ceb048d8358c14ea088d04664b2de192a0ea5159b492de553a08a69c5bc3b4c1b760c7b05dd829ec16ce0de706998d08479d52b3785698f174486e0a430716833b41e360c9b0679837cc17160e4b04758386c16761fdb053a836741866227d06d18e0741ac52437842788b9c153a0ad3174b8ee5c4eae09d306d183574173a2dd7040a828545dcd2dd784248315459ae0cf305c58392c155608eb070d824ec1d760ac9156bccc341ce60da91e6bc2d1413252cd78645822ac1f560bdb051d82ec41ac61fe307c28348c15c927579fcb82a54192a0ad306ce82e7418660b3b079d833cc1de60c8b0455828ec1a560eab069d82ec43fc62a41074983e14129e0f4505a782214119e3ed105298feaa7f2f0c551d8e87f94182a2ee69dcbc2b4c18d60e6b04b5833cc1be617f3070d82cec1936083b06768e2d469d92e97874a836541b3a0b9d056e8885c1b46389705a782f14724e21469c4bc325412e20f131e8b8348c149e0c850772832641a720945127382a1a7a2f0d6305ed85f6c19e60ef3049583aec1c562a41073982ee419260a4f194e8feac60092217864a82b4c18660b3b079d833cc1de62147069583aac1a760bc5152083a4c169e094f0662825c4110a08f106c485fec6a360e7b06cc83a1c1a712ee784678253c14a63fab1573c3254110a261a9173c3004182217e107204d39e1ece24e7843d83d1a71cf080106ee8c1ec4f0e2d67177d83ba413d20de905f482404187a093d15c34b59e15a60dc5074a83654674e366118088deec74820e2505ed87f6c19e60df307258386c16760c9b161a8200410920da306ae82a74173a0ac911cd8260419c20cec99d3c20041bba0ee904f482fa41a2e0b370767838bc165e0caf0480830f4127a3fc7047683894104a0a250fe78213c119e0b4f078982b0c14a60f5305b383d9c1776087b040383d1c7c4e0da306ae82d8c17b639278679824ec1d76099307394f89e18920c95056983674763a0c3304d482cec18520cf304f282dc417b60945178083264149d3fc7840782e7410920ac905ae83674153a084905698dd1c598e0c33059d83cec19e60ef3068582f6c1d560d3b07b183a4c1d1a0cc506d4828c2598f0da305b182f6c19e60e4b075d839cc1a8a2f4786e8831a26e8f0ad304678202414a6324710a3833cc12760b3b075d8264c528f0c3318a3c368c1ce521478645822ac1b560a3b05d8824943fc608449923c30941b420b4f04b883c4c1b12384786fd87fec17760d7b077382b9c68420b5293c3c2e2c7f76338695c3c3674530d3387856982e2c14960cf3040582f6c15763c9a94c3c2124780e0da306ae82d8c17b617db0fed820ec153a0b9d067983bcc1be617f305c582aac12760ebb0545838ac1956086b071d8326c12d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1306d383ef4429e4d80bc28c281c14f60c7b07d388b9c429e3b02b028c20041e821fd8bfc8c25c41e26080905298bbbaef23097107898d47c589e22e707c456e4618aa3891047952e461de617f304ed820ec16460f62bec8c2bac151a17f4b6c8c33cc17b60b6307d18dc7ca6425721044f566467c9e3080b4c8c3e2417120a7128c8c7fc41c816191869d83a4a83233c1306ee5fa46173a5a90af48c201c48360bbb06da8371c1e4e09a705b38d7aab523080106ee82b4cdac24091041a830d412ae0adf075f9aa846b360d9d056e953041b463b1d061983cec1de6091b3048c37441999409197c09dc441c2e0acf2d5053c46104a7c60bb88c212415a658e104d283694174a0fa504328215c14ae087704e783b7c187e0e3f059f85f4cd2220faf071292a84438252a0b488c2f64a4220825062a94a8412d60cf30bf98232c1556093b041d8358c1f460ea30749823141e8a0af104ac54846192a0c5f240894f841cb60cf305ed8358c19460fa307768207c78ba08852e50520461b06214f07b18369c1f4e083b05dd829ec2fe60b6706f3825ac1dda0a531a108903c16a60a25212054f86ebc2081f07d18358c17b60cf3049591d02ebc30c95044282d64a9c20bdf047696b841ac617db041d83bcc2fe60e2b04b58903c144a0c9f07768dc7c14720a19139056b861bba0ea3045e8210c6dba0b35110887f6c13ba0df306a6827ac2fe954e187768dc7c78ba4121157356386b542080104248377416220f11064882804153a0d9d39b0833cc16d60c1b05ed826341ec63e8f053e822d2e6c30ad3070d82cec18660da306ae83b32dac308010424832541b8a6e61064082a041e220c9104648332482c20aa5078b505861b3a7f4111889b602dcc30c95343098984a5420cf3072d8be04b5420acf062f92a841a4a0faeb130c3254164a0e5ebe30c200410920ddd04f482fa4159e0a2f056487f9419e20b44b430c200410920c95055282294c7420e810567828bc169e52a115fb833cc14b6428105c58202c1eca0ac906b58fc3ac7434ea104008377415a60835061a82b7c1d7e6aa11acd8367415ba54c106d18ec7418661fe5067883cec1de6094b17a353a86a5420cf304798a3c412de0faf2d50cafdcd5430d9d214052a86481e23111f9054a8618d60b9b12078be0457ed5ca1864a8245416b20c011b8f8294c55ce0a390660839041c120f2104e283014158e0a7b052357c86192a0a53068a828241389572186008325417ba0885069c824e411b20f59174e54c86192a0da71f6182eec1ee63aeab690c2ed41c814d2186248325416aa0b15068a8f1ac1851592187b882512d24308070614524861096712186f9827cc51e1612186788231282430c010708820441c816e21842482b4c123a0d9d054e82e7490426221047182e3c611e7c813fe058886192a4421261083a94f90272c0a610c28dc182e0d0f078796a0288431fd705fb82cfc14fe5a80a410c375c1dee0e3f07df87ffcb5017fc1b96085f5c106e0df70bfb82abc1e7e0e7f0bff823fc103a614134e05cf0618020dfb0bfd8d46c17760e7b06da836ec1d0e0fc70506834e41eea0b9907205a70618924a0106c18c2041ec60da707d382f6c17760a7b0679837ec140e0b8b30608b2041f1209a911405cb06ca827b413e608207417bd7cc1a1408207411ae0cbf05bb8afdaa9830d63156a8233289830dbb063d82eec14f60dfb05038f184c1830c491b1883252fe830ad3072d8356c19e60df305ed822ec781d474185e8837e2f683534104d283b7c187e694105ef54d06cd024d413e2083b5c19ee09bf2d405350618ae0fb704ef96a02ca830917069b8273c2f9e5a80b4a0df10414ae08772f20985067aa2097b294099602bc834a0106c18c20415860f6306d383e9c10760bbb053d85fcc16ce0de704b58de3a84830f13064f5f1061b427b81342099104102e0b572d405910685024a010718825dc57ed684186c183d8c17b61fdb041d833cc1be617f3059d8326c18b647810676827728f033bdd05695ee0610020849064082a041a220f11064887f9c94020d8336c0c8cfc1ec54d81876982b9c17ce2472b2c0c3254e3020bdcbcc0c342c19e60e5b11888d5a2e3030dbb04bd8e2dc66420bbb06bd82dcc1b260b6704338e80acd0317d506ab839dcb503428115fb5aa067aa2097b1e2e94a061af60867184050a06597e0ad2be40c20041bba25cf368085f54106a0c3504ab82d5c14ee09770be782b7c13be09bf07df831fc14fe09ed23808360c14865a01063751c0610920ad307b189e1c17b60ac9067982d741c360b3b192882332da030ddd056989afc167a08e3057183b8c106617d7041b837dc2fee0aaf079f839fc2ffe1fff051e8307443fe0d83052183dbcb403351f117392806192a0bdd3800823a417e224cf05c48344c1c260dfb0ffd8fb0c17760d7b07de83b9c15ce20aab800c3124192a0bdd1aff8344c1c26241b1f61830a41f7a0ce906388214c63c20f889affc3124192a24cf06ea833a45e1d21ff842483d8c17b6083b067985fcc11e60e8b05c58392c11960dcb049582aac1c36096b056482d741b42277e9bbfcd47c45cd277f840088dfc1ede337f87308e26a46ff0bd9153f83e8c182a1fd111cd8fefc18d20df9042f83bc41e72267f85e28359418a92a7f84008227c677e08df0ff28fefc10be0bc507a282314124209589fdfc25c41e262c4f06c4823c472da0c6899dfc325410120a53048a82d64138a08c7066382eec10f60c8705d38853c55cd26bf8569882fc1c2e093705678afdc597f0b9b062d833cc2fe60b3b041d8f03a417f080104248a4fc1e220c9104648fa3c6bda233f85ed8e66c19e60da306ae8386c1d99293f90278f0fc647e263f04d2830fc687d263f9e4783edc19ee343e991fc2fdc167e3c8e9e1fc3bdc1c7e3c8e9a1fc212418920c9505698d07c174a0865052b821dc1dbe0c1d1a6f83ebc531e083b0bf9825ac481e0c2507e28327c18be0f1304b88294c1012384704c48375411d20ce91b8782d4a69bf) (ReplayFast.packedGroup 6 0xd7b0ff8825ec1c817da9b0608906c100e0b1305dd8abaaab53612905ee596a617760ee71a105e6a64c1a0ad11fb65a6a617ba0ed3359492ca41b3e0a9f3f54d8f4478ba62a906fd87fec4e1e0bbb06bd83b9c15ce3421046982e4c10a63d9cb154d5344180142a987738379c17ce0bbb053d835ec1bf60c7b07039c2a2f1530bbb04038369ca05270a986008312417120f890538821c443616f2985ee836ec12f60bbb06bd82d9c10ce5b29bce48334ad6530b9f2594c325417ba5e2904ea914a494520dbb04bd82eec1af60b670433984a28a530bdd06fd87fec17760d7b06d382b9cc25308d306698214cd1a15e29860082f74e4524a2906fd85fec8c530bbb073d8369cd4530e872414528a6d3220c00b914c2f741b76097b05dd835ec1bf60c8705b38219c1f120d3906cc829141f7a085307a9520a61a7238a1049c540a63ff60d7b32e4500a61bba0dfd164657f261bba0c7d073e82ee2ef9308e50628836e2cf930bbb073d836ec1d0e3ed0b5e4c248c66294bc9850e8305ae7930a1d051b54f2615a609d307118fb741ec55dc9860e87fb4191d4dc98bf6837b4191d55c993e08379acb930bdd13879e72612260b1335285a72616767eb0a4e4c3c9c114e0bbb043d83b9c1ece5ec99a109bb2611a60cd3068999d22ad930b9b062d833cc2fe60e5b059d820ec755172c9842482b4c16520e8d3da45f32612263ec2ae64c3d3413b96cc9857e8b06a999308f304f987fcc19e60df3040582f6cf7e168c985ed820ec19e617f3074e82674fe930c5b13f857d26156a6130b7a4c200417b60cf305b08e942ce930bdd29908a52af6930cb3042e56d2616c22a50b5a4c377415a60f6305b18db741c46554905518300c18667c313ec8555261bba0ad3045e968c41cb60873186e52526139e17cf0617824bcac92231106ad837cc9092084b1228559261bba0ad312478914459ba0b8b04258292c19e60df3040582f6c1ab60abb07b19d12618460e2314c85912617b60cf30479921c2b0930f631f078263290932311072d833ccc0930b9b15fb501261bba0f0d04f69ac241b060a43062183e0cf3124b890be788f8c11794b89a9c4825dc67c55389a1c498304b311438984038281c1c0e0bbb053d835ec16ce0fa705f39bc22f3130fbf19f156626e3127688b4c4c396c93130cf306855c62618020c49064a8310411620cb10752979441311768987b49aa24b6120c9507529aa0494016a8984248377415a609cf0be7824bc117a0e5b06ad833cc1be60c6b078d83a6c1736084b045d833b413ba5709042e9022615920ab3043483152de130c9505ee83a94a2a157099b7199c261f3a7008a384c32541d4a61d0ad84c32fc67c56b0984008377497e22f813c049d024106a0c35041e9f82419e60e1b27049142616ba6090bc84c2f7461020a0d06698234c1a260c8307de5042618e22640bf04c2b4c1db60bdb2258538261c360add13148368c119946098569830cc16460b3b067983b6ae413245105c58212c14960cf306f98202c17b668f0ba04cf80c19e60bdb27f8510263fb63aa8bc04c2b7c1ed2240f1081831aae0130ad306198212415a60c73062a83ca470794ff19038827cc3fe60df304059efc611760b5b1d545afc61d460b62a5f8c212415a6091d353897bc412ee17cf07df832fcb3e20c94aaf8c3e6c97220c5aa2f8c2b4c13a666f0acf8c3a94c2824a0138f8cc204a3e30fa731e8829ec140e60c0af78c2b4ce1e209d305e9933c4cde308490569832cc15660f63041d8bf742fe6096b062d9bf4418a95cf1872d82cec75514cf184b4891445fba084b0525837cc101668f186ad82aec755170f1a73897dc41ad22451389882e2abee30ad32eb8833cc17360bdb04ee82d8c10e60c33045d837cc1ab60f4d1b5e58dc6135a0da705dd83c9abae30849056982cec18667eb104ee83e6c18b60a5b077985fcc1016099b041d835ac10ba0b6307948f0c29ce30849056983694174a0d4907b4976c418a96a7185699aac4f1626bb106b4962c417a67071042e5b1c619e60aeb076d82f6c1ec60b630591835f4d0e30d4d0bfa521c666fe0800b838c37741d36099b06cd833cc1de617f3047983b2c2fb60ddb164d83d8c16fa0b22b5d8c212415a609dd3ad88352417a6240f2ed8c217414d60ef304cd5d6c610920ad33d58833cc16767eb104e9832cc1566262907b1821a444417eb1842482b4c186634710439829cc1e52222105b15eac61bba633105695aac610020ddd056987f54106a083d0bfa83bac13d60ef306f98276c3fb644b1974183d8af1630ce12c98562c61bba2451166e82e2c10960cf306f982b2c16d60aeb05ed827cc1ab62c9b07b182df4117a0a03060198144196a17f4b198c2b2c1db60bdb07b182d8c19660b23043982df4186637f1164d564c61002219105cd524c642060b9ab898c217419e60e9ab098c30b412194131860098504c3a2308106d38219c17760d7b06fd825ec5ac15a3186ee8894415a54a31878883244e6c1523185c4895842fe20e40be18c33cc16755c31864a837541aaa60c104038301c140e0bbb043d829ec16ce0cc706a38294c1d8a0b53078983a12dfa3086904ee53f46192a09152fa855f463fca08c4b3e8c300418920f8905c4839c418e20bf10ff88c402c7a30c0106248369c1f4e086705dd829ec1af60dfb0503825ec1f120b8905f887fc4a3a358d106145874618020c4905ee99604bca20f8905c4839c418e20e4104f893542b5a30bdd06fd87fec17760d7b06d383b9c15ce342104698f78418a60fbcaa68c3e2417121ff12468963461f620e40b468c2c4c1f7948d186008312417e21ff106149ad441c815f5184048294cff220b8906fd82eec1c8e08c7074283b12d6a3080707038906c17760d7b07da8b43afaa30eb104b882e1410bd4d5186148201c140e0e0705dd829ec1af60b6707d382f9ca2a3342106698344c1c266a50af28c2f741bf61ffb138782eec1af60d1307098369cd4a34d8107de5294617ba0c7107c4837ec3ff62c4f05dd835ec1a26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccb06959dba455ce09dd07b183564190a089f07d482be43fde0eb905185b11615860ded27745d116192a6c850552926141ada08ed047f82b0c6e3e53211a8f90484ae42089f1f5882e84161208f30579827cc19e60ef306f98342c18d60ccb069583aac10960fcb164095f44182a09d106ac8315414620af9055c83ce2930b08491f588258411e609f30679837cc1c160d0b063582e6c17b6084b04ee83d8c59020fa90434828c418aa09b9074683542b90b2a2104005b21610920a493a42c28a483f154858561832dac90b0ac3044b51216192a0aa50427562161d320a9918505221678ba53213df48300418925f49050697a441b6a0bb5061499d241c8208dd060498fa41c2655f8b982d74141da5530585ee83b4c13c60de307a9574161b8e0fc705dd839ec1dce0ce71a108234c19a60b931701524161e260e44b882c24e415b20cd9174e5041671d60c94bf02c3894144a0daeb702c2d9ccf920ce6bb02c344c1b6a0eacb302c325417ba0a532690970141ea608d30689827541f7a0ad9049c5701618020c49064a82f7416ce0f6705dd821ec100e0e47046383d1c18520a092f9083b1419b20ad90742839041f7a0f13217483dc41f3208d504a252fe618020bdd049a834d410fe095f0529821b4194e75e90553557e617ba0d1333a483ef416ea4d810506835ec1a5a0ea70436507e6a1b20dc5074a836541c4a082505129e6e41dc25d79367c98be4158608ef0437973e2c5f317df067f83bb4e9f15cf985769d3e2d9f30b7f0561835bae9f30c9537bc820bc157e0f7f06af8367c1cde0a5310a78369c1e260bbb21bc8f93adef30c95056182dbc14de0c4f06d782ebc61020a5306d3964e417760f1321bcc3dcc16ce0b52aebcc300418920ed33f3c8319414ca0e65072b831dc1b9e0ddf0bef821bc153e6739052f5f9e618920c9505ee83b4ca8f209e306f182f8c14660c370ffb833fc19be0ded07a982d9c177608070463830a41a2a38dcaa3cc3224bf71647986008325417ba17e90ff483064189e0f4f066783c4c14a672b8afdcc20041bba0da126dc827a41bd20e2f0597830f4127a084f046787f3c1bda0a531fd58ab9cf732094ea6dcdd8e4fb3175b985ee826f41b7a0bd73c9c5e6e618020c9505ee90ae42fd21fe9060c8373c1a5e0f2f07578313c1e9e0ccf078983bb414a60ee1041782b0ce5736d393e5c82354147142b98770912e2f9730c87074382eec1cf60ee706738d0841aa544b98600831241da675390632829941cca0e57063b8377c2fbe086f054f8297c1586673986f68294c1e260f53369c82d9c13320bbb06dd8231c1c820cd905625b4e61c8a34e707a95d4e61bba5639051e824f4bc71793984fb983a2b2730b6f06b7829bc1b5e0f132cc8584e61bba0d6306fe83d8abc730ad307ce938e645aa0c32bb1ccb8a417355639860083124192a0bdd31ec8238c106e17f7073f85ffc3ffe08ff07b78217c11be0ded05618294c78ba3fab20908fb4413aa08d5393482d9c1ece0bbb043d8201c118e0da707a3830a4be420cd9056c820e41c820fbd058996482c7b355d92aac8377419122fdd32ac91fa416c555d9a2ec83e74b46145d98400832541bba0ee904f4837a41a2e0b3705e7838bc165e0caf04278233c169e1fcf332c837b415860a531e2e8feac82423ed1157383214129e0a4f0628836e414560e2b067983bcc12560b3b07cd950641df150d98400837749d320ae90774827a41bd20d17059b83b3c179e0e2f0597822bc195e0c3d049e82b84109e4459332c8bf74e2b265592aacc8634173565598424827741652262906798342c6d1d715984248358c16520f2907ce82e744c5246090679828ac1b716659864a835b411da1fcf055282b0ca642371f1a8f90484ae42094f07d19ce6419e6092b05e8827e288b30c950569826cc13a6639906b6823b43f9e0aa505618e2dca642371f209095c84129e0a153dccc2e8c1df2092b06799ce6619b60bdb28cc58e66e3325d993eccc357413b95d9987cd8316c14b60ef30bf98202c1c5609db041d835acef926198b8ccc3ca410915199872182d8ac3330ad3062a831cc1ac60b9d059153a66fe325f1906ee8238c106e17f7055783cfc1cfe17ff0fff87f74147a0ae13a4c5726652260800b64cc314411ca0878ba4cc3dbc192a0ee1047f8390c15860aa50ff69960482423eb136c8823cafe332e29066d57c661bba3eb105708258411e609f305f987fcc73e20cf306f985fcc10160d0b05a5828ac11560c6b05ed828ec1f9608bb079582d6c7552741906b1831f482320b9d390c5046615a609b105b2831548c320f33049183c64188946198569830cc3fc60815054282e12e43308991b718314411ca77c905188315411f208b8ba0cc2e74ce1154198569827741f3a2030bc0cc2fbcb03333cb058f5a0661a16088b06798202c1cb63168a00cc3ca478622628aff4c31f43fc56fe9845b93fa678ba4120bbf4cf17482423d51050751fa618fa0d62bdf4c371c1f8e0bbb073d83b9c19ce5ec8b1f4c3d4c12da7de9946582d9abbd30cb31a385b7a6190e65a906695d7a61776087b05b38279c724179e9864a82a946a3d69e9a0c882d6c10161ff31f41587a6c18270a8a0f4c30b41cea0e0caf74c325486d20bdca774da9a4824176e986008325417ba42e939348d0841ee60ee71f6182eec190e4828a174c300417ba0b6723148339a99d30c0106248325415220e91044b8365c192e0c85064c83b9465d560e987b4989a281d30c9505ee837541daa60c104038281c17760a7b064382d9c1f4e0d39049c8234cd9920cd2a1b4da5a41baa60c104038281c1c0e0bbb053d835ec16ce0fa72d945a5a68552342137949e2a417ba0dfb05b39c2a419a60a07070382c4c12260a7b06bd83e9cd4a16a69863d8cb84de51726986699f324ab51626985ee83b4c1d8609c306e182f0c12660abd3cd482dba88d30c0105ee914a4fb52086f27d482eec1b760da72ad48339c1cf66a28a7d4c3004190e0b67069c8334cab52099905228219c1b12) (ReplayFast.packedGroup 6 0x1fdd051e9ea946c520cf3066d92f52a0eb65353dda8ca7413de77b5211a9c6d415a577b58569832cc1ec647b5971482f6af76b43b518288fac4846a08f30491833cc604143b584008377415a61fd5051a83404107a0e3d050f954d415ea6eb53b5a9c6d617160a4b06798202c17b60abb3a9a5bad612464ea507b15dad6a66a09dd339a82894104a0e9f072f9d2d419e634710776828a4f3d253211b8f9b114cc0974b584248342c16960a2b058d83a6c17b60a3b39cc822645e0208133b9a82ca4ef920cf905185dcd610ba0f09049659cd6109275d506798342c17b66635209a83d8aa66b0ad305cd8316c19e617f3059d820ecea6b73d50619554d61dc20cbeb29ac3774a46a083d071e83b849c6a085b06f982b6c1c85413584dc82394146209d10564538d613ba0e4321ea8336acc6b08490685831ac18aa0869056482ca441e15235b6a2930d4846b0ad33b1c82774c86a4e38a61add8e410922c2b04ee590d68faa0848a21ad064475c25c84ac1ac212415a63eb10479827cc19e60df3063582e6c109608bb04ee9ef54186647d587ae90752f7ab0849056983e7481114bd587708390ae7ab0e0505d182d8ac7ab090535e450f5619e62022beeac20041bba1fd5041a85fd2ebab45f134e455756da720f5305b382eec1b7608c706d397314158951d5a56a90482c3ab0a5d075950756e90a0ac8bf6ac30041c1a090d07ba9b482edab0db5185055b561a460d62b36ac281c76060a7b07d38f102d5ab51f110a752b563fda6580b96ac24e4b98a0d38b16ad03a4938942d585dd8369c429d5cd5860091304c1aa3c60ba6ac35041aa154d58400821241bba0a81058883c44117a698905185435612460d62b06ac20242ff60e7b0743824e41a720cd9056c909541c8147558ff9921c2f6ab6bf1045e56d5617ba671533ca82f7c3f9a5855052c8336415b20b59040f83814b4aa7a55068782da4852a0c87074382eec1cf60da7067383ef410fa7e150679831ac481e0a25322a8327af4ab60c1292a5695618020bdd0773896741bcd52559a1083074a8a94255860082f74173209c107de8cd041d1154559e709d852c8ab342105898294c1aa55855849c8321c1d0e0bbb073d836ec2ff6779507708343c183a4f44bbcad83041dc20d0eb3cad5c541a1e0b6905e690a54190e0e8705dd839ec1dce0ce71a1087fb47bc20cd31fd58384ca2c94595860082f7414b20cd9056c82d641c820fbd040f821f417320fb53f0a833cc18d60bdb120782894193e0b13077e83f0c1ec6613915f550a561a722ae7049c958541432081f052c8336415b20c9f07028ef04144a240f0577831ac14d60cf307799f8541c560a2305dc55c56c1827d14b38ac300417ba0807050382eec14f60c87063d83e9ce20a0d38be8ac2f749c2a0dbb063d825ec17760a7b06bd8321c16ce0de70433824e415b20fbd050e8f782fc2b0ddd072d884847a814e15850e9d856b5a24f44ab0ac2f741a7209391f688366415b22dc0a50ac2094178a0d0f064f82444143a5ee8ae0ac32541bba088506428207c15de09a30511822f2b02b57a520908fb44dc0a0c871fd582eec1f260c533eb298e929fcb0c9504048294c14da0ca7055383a9c1776087b06bd837ec1f76094707638f5441d0a45a506aa82e22abcb09c50704839028bcb0a5322d28231c198e0bbb043d82d9c174e308104695fb9610f60fbaaf72d16944c7a3c60a772c37744ce20ad2ab72ca0f4707a2e9b3e188eaa2b5cb0da305b15ab96192a0ea535405cb96e60a0a0ca972c2f74c7a230811e2e98aa41bf617fb0ffd89c3c17760e7b06bd83b9c1f8e0ae71a108283411a60cfd14a55fd961802310106245bd96553a0e26a7b2c2ed41ae20a0d04d682ab41c260dad2afc5ad9619e60df3072d82cec8811636587169012492917d6585ee83b4c1b4e0ee707de8224c1a656565878d8326c19e60df3072d82cec3fb62390a8b2c2f741da60da7077383ef41ca60d32a732c3b4c68423d3d06995999616a60f531a109572461016a6586ee82c8c117a21c1076d589961092401905695f196b34a0ad305658272c19e60df3042d87f6c13ba5de907b15a196af4a3d512f748c2041b4e0fa705dd829ec1bf60a07306093d12af4b097b29409a9a28f4b0c0105ee836d4176a0fbd0720833d477ed63a586d383b9c61023120aed2c2fecdb4b087b045353696192a0dd5306089b7416a545a58529820241d8959a585658272c19e60df3059d8216c3fb67ea5aa0c82d8abd4b08092e189fe429d4b083b0bf98316c4a7966a58679821cc48817aa586ee82b4c1a7a0b3d04718338c15c60ee30fe9820cc106e0df70bfb82abc1e7e0e7f0bff87ffc3fba0a3d06e99af14804a0da13d92835b415c20b8f18479c7c413c208fea392d042482617b25b01296894ef8a0c1d249882774193a20710424823cc13e661c50679837cc11560b6b057582f6c10960b63056483ca412520b9d3ea882e1413fe50c5042f83c4c998a3081055a98dc2b44b084906ca85f6440e208f304f9833cc1be60a2b076d82f6c10960fcb05b183d8c15920b2905ce82c8c1b720fa3045c58096926233dca012c2b84171e0da1060e95f148e1177c5857082e3aaf8b4389306059f1619a608d305c98b67448356bc5864a83dbcae8a0b8f065291714fb8b22e704bd835ec10ce214f0bf68f172cb8b63d110a751716898a79c5aa629d312b38b0dfb14e09bb12938b63d11e2e9bb14c55161c58424827cc1be6084b14e85bb1617ba0dfb0bfd87fec4e1e0bbb073d835ec1dce0e8705738d0841a72093936648234ab98b0c011c5082f72998b6871047f5d3162fda4708aa62c5fb481d164c587d482772898b214f07d3829ec140e60c10bf698f42a18b08010460832d2818b0c2905c483e2413e23560a7a2d48c418017745ada482002ae8b744506e283a54104a0a25046f8217c19120da126a282124e90a5d4585649b51679aa084aa6a2c2124192a0a5307708fac4174208ff047982bcc15860ded067983bccd4d23fab068582e6c17b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17db041d833cc1de617f305c582cec1d76099b062d830cc9d3a5e9d30ce8277410ba094934e45867610020849251889142bd3b08490724821729d3b669d04ca905b4628d669da0b6827728d3b0b63304e83da4d6926c9d072d8356c19e60df30635822ece0116c9d9d549327610920b3b055d833cc10160e9b05cd8292c10ba0e492a6694632c13b0801042482b4c1e220c9104a48368c18660b3b079d833cc1de60e9b048d98c74f3da5a30b18ecdb7410b9431d86d98200cb4615d1d86ee822f4196a0c030bfa5547615a609dd045982ecc1865591d84008212412620d310544828dac23b0c9d06565047610020f4106a0836e2dc3b0c0105ee85f541c6a0935069a82ef41aae0e7705e7821fc12fe0b053a0e5087617760e7b040385fec983b60c130b65d076192a0ea50bf69efb41cd260c10403820b417760dc73ff69bfb2803b0ac305065ffb61b060a0d29f65bfb6afda0abf3bf6d3324ee8957ed850682b0c9992516cbdf6c2f34c7da0d8307b49cb94a7db69e9055f58fb6ac9272093a7693324d3da1fdb2752837cc1936774506765e7b61d460c7505665a7b61ec60b6331668368c1f460e1f27e88257c10920ddd0569832741966498d3736830ccadca0eb104b882df412fa0b3b07948267c19e60bc51f2e5d3b6ad920e9d056999db418660b3b055d833cc10160e0b068582f6c1496084904ce82b24c59a0dd1218659db6b6da0cf305ed96b92b6db084906ee82e2c11d60deb070d8396c16760ebb06869a5b41aba0da32e4c82334133a0e0315f25a5b616da440d346488e42a2db20710537585b675020c48a0b6c357473357e6d87119b882bcdb68192d365b9b616466a6523048276c154640cca336c3d8cb82a0b62ad36c200410920b110788828c2a4db0849056982194b6aa0faeae36c300440420bdca636c3074bd49746d8fe693b32a8db0c0105ee829042fd20819060c834dc139e17cf049782abc1d5e0c952bd6833541daa7dacabd6d2eb41b8a0e2507e28303c835a0ccea5d6c20b4b09a0c0f10388c124c6c97dad841696134181e20713060823cc6092080706798393c17760bdb06c383d8c1f860e78a0d6c3254105a0da104f0881c4105e08f304f987fcc19e60df3040582f6c11760b5b05b183d8c9dca5ee5048a8353a995b0a2504128367c1abe0f131f689b814dbd168ada5968334a915b0c9505ee8275415aa40ad84698334c10a62a02b796c294c15894f2db3a4836d44dd60bad397251cb615c20c6ebd96c2d7419995b2d864282214a0e94b2d870993fd2e65b0bdd07699c034a5ca0dfb0ffd89c3c16ea0bbb06bd83ef41dce0ae705098ea0ad25b5cd53aa699f441eea0b7506fd85fece7820bbb073d83c1c1d0e0dd9049c518b6f85a0dd530608201c1c0e0bbb06bd82d9c17ce474cbe16c2f74fd520ed2b616c325414860c6f055297f32c85b682d077694c8478ba544cb416c3bb46e3d482d86b6823b41e1e7fcd3cf488b9aff9b0c1d3be657f361b4279c5077083c3aef9b40e9238455f3618020bdd3762988341f120b8904038301c48361ff105dd821ec197a0e4106438221cab9b09c11b08597361aba0da3040a899fc18d60cf30475837ac1c360ebb0686900a4b9316ecdb438827729d9b4cc924385db3618020da7043382eec1af60dfb04bd83e2417120e7128c858b361ec60a2307b182d8c12460da30751968c2a99b68cd0424593361092305132b2833b4d19b5f4d15ee5233618020dbb06538ff441c8140cd926082d8afe9b248f041f57d361bba4ea507ce83d8c16c62e9b15a051d36cf8a0ed2bda6c30041bf617fb05dd839ec1b760fc718b150d361bba0ad3045e968c4cd4a0e5abaa6d3934c18263d133e8837ec17f617fb05dd821ec1cf60dbb058383a1c1f8e544d292653936100e0a071d8182eec14f60d0706438371c18f60fa72926c34e412720a0d2e62836d4176a0c58a626c369c130e544d860082f7412725885069c5613699923eb0b426c382c1a16430cb826c23cc13e60cf306f9831ac1096600cb7c6c23cc13e61ff30679837cc10160bdb045d82d6c971b0f63288682d8aa71b6485066b58e3617b60ad307b182d8c1966758ca6c6de144b319758da30482b4c13a608732af882772b31b17ed31065a636143a6864a4c6c3e24bb4a0aaca8c6c38b48319618d86598ba6a831b08492546829241652708d051893a9416c60da31314833cc17365cc8a546c212415a67ef504e9832cc1ec617db041d830ec5fba0ef30bf98202c12160c5b0445993148619708d868583c2c11160cf30bf98202c16760c5b061d9fa92ae1b0c0105ee836ec1b4e0e67072083ef4788208f5076c8260a861b750d04005f43617b6083b067985fccfe91750dba6a828c2aa1b0ddd058d83b6c17b60f630591825f41afa092ca886c3774e8920ad2a086c37ec85aa59c4af06d40341ec56e0d85e88880a9c1b0ddd056982e6c18b60cf30bf98396c1676083b07b19d12416c5620db2e29671417120f8906008312417e21ff11e2e94742881b0ddd04ee83a74133a6c711a385c03678ba62a8a806d3b9416c5600d842482b243fca0c5507b28e0f29feb0d1316795dfd617360f9b067983bcc1b960e2b045c98f5297eb0c0106e383f1c17760e7b06dd85fec17120f8906508d582abeb0fa306b182f6c19e60deb070d898a41a1a0b5d0fe883b3283eb359b3f7ad5bd410ba09dd04cd83bcc1f3556f5b8988d1c2cdeb0b25055282ebaf5eb0ad304e98374ce5e94af584cc95792e5eb0ddd207a820f41c7a0a1f04f78248ce1ea0cf3072582c24f1e944f585ae831a2f1eb0add131482744182a0c68b87ac336c17b60e4307b1503d610926c8536a282b2413526b75060a82b4c15667b759f5883224b7216b75848f82c7c95aa730529909272482420c010624832741b3a0d1f055a9cb94f2120f7505b38390417764f653490585d618920ed33a3a834741e3a09bf0bff960d4144a0b9f263a9ded4886a0b7f06ce82bfc1e260ab50ff68334c496e0caca63adb5148469747586ee941d41a7a) (ReplayFast.packedGroup 6 0x4ea306b69dfa4c8c654633a3182a3c1c1e6423055a9a58ebcc60a0ca4b1c321c1d0e0bbb073d8369c19ce7908af31c30041eea0b751de0895741a720f23064382a1c1776087b06dd8309c16f60e27053383904161a2f33077e5d18ec746692caa31db8346539646384008212460a262cd05ed85f6c18760cf307798202c1b960e5b07158222ce7460f9107a0828c417a20dd1045c9df24159173a39f4488014417963a386008325417ba0ed530608201c180e0a07338a939341776087b053d8321c110e0c7b07d395c8412720ea10741837629d4776fd28c65da8e1b8e082705dd835ec1b760da704c395c8295475623048894a8e143a40a2b151c377417b6383d04918da44c2720e7d15f55528e15a60bd124519788c13a609232afa5228e18a20f9d051892624547940a3864a92c8cda460c9534969d534c18208e9067483dd4100e2ceb3fb252c8eba460bdd34969d534c1820b7517e05748e192a6d23876a82754c7a2732caa91c2124149208e50628831e414560e2b067983bcc14d617db31328358abc47283d26e15b88e1bd60d0d1e0e5d88e1c2a4028ab11c38b4f4456623ad96832528c4776391ff85e88ea3aa0aed23e182f6c3fb6083b0679837cc2fe608f3064d8316c4a7a3eb106765908e1b8e082705dd835ec1b764c4ca411c200410920d6307d189dcc1172411d364c82f8415920a213d9659f0efb865234a3e1c3254898609d5044283214d3866c8530ba9ebd49b857dc3842497514182a7b74a6e1c2124707a740306798368c1716338d107a5a70e1bba0a8f048782ad49586401d043a83e8c17a20d63107a831f419e62beb068582ff4442a0a30a561c3f1c1cf60ce7345658b0e10920b9b062d833cc2fe60b8b078582b241ba23ef2a261d2b54818578c386e383f1c17760e7b07738339c684268aca061c300417ba682d299099d0c12720bb53b6a59d0e18020bdd341694c841a720939397282dd41d422e9ca1a1c2e2c10960a4b0679837cc10160bdb06ad82aec97197943842482b4c134a0da505d28219414ae0bb705678273c15be0e3f069f82cfc179a50832e218360c15860bdf3901835b411da0d0f1bbf8db3ab887604305ef9610c1ada08ed1e2e8343c45ce7fccac21dc80c83220b5b040587fccee896043864a82bd4dd060ed504ea82554110a0c85040f82bbc1ed26083062a9285418be0c0106f68f17414a65ad120908feac11a64105380682d9c1ece0d0f05dd821ec144a08c705338327c8b2a4af5071c5ba0e1bda3c5d2090949b418be4a15316a8343c16d20c550635829ac19e60ef307159a0b4a642642d069c824e4ae420aef050c82964103e0bb905119f852a1070aa5064a5820e18d60a6b04b5833cc1de617f3072d838ac1076466d2fe488482b6070f6904ee94c0c1d3a5d02a981cd7b4a9aa6d0307ce9740e1aba5a30b681c2b4c10ba0b3306598358c16ba0849064a82b241f460e31040b834dc1f6e0e77067b83bdc17ee08b7075b82a941dda3ec334168f1741b425720b901c2124c9fa0dc505ca83e54f00608c90664979b2e8070ad3042e830ccf8620e9abc01d27f41c620817069b83edc1cee0cf7077b82fdc9ffa0ee1051b53ff6f7fa0fc50612836dc98da09b6bdfec22dc1b4273fcb5fed383450f609dcb9fedff34183a214f1a8f8369c1f4e0bbb053d837ec140e60c13bc893d14136e0bc506db527f6e5fa0ddd3ba2823cc3fe60cf3040582f6c16b67b54bb7ecc14457a254ccb37ec300417ba0e3505de835dc1dbe7edcb97edbd241bba0f6305b1835f4ee8a08f3067982bac17366eccb27ec212415a6091d04248377415a6727d04d283694174a0857052b82edc10ee09cf076f830fc1c7e0b3f26be824141ed20c550635825ac19e617f3072d820ec4e814d7d864a82bbc160a567d068783a942fda5e7d07d79a9f482fa64491d20505f63fbe0e2d2024579f6192a0c853c289830498f9567d85b48315418d60cf3047997212d4fb0b5b040591d52e4fb0b053a3e549f6190e0e8705dd839ec100e17fb30b6531f66efe4d8cba3ec200410920c9506ee82b4ce3ba0c93245e8220416220f110448832443fce0917062b83b5c1bae1fd704a49aaf4dd7a7b3d05b182f6c10760cf30bf9824ac1cb60b3b062d822f418660bb311ee82a4c13ba0a9705cb836841cd20b6905928305c2fda4fd0b75ec377415a609d3382e82d8c100608bd3a5e8256ad57b0ddd0bee962f4b0ba0ad32a5e82d8c1b660c33079d9d2f61de66190aa5ec5f6c1de6099b28ee82172b17b0c23059a96122917b08010424920f41c620931059883cc4102e0fb7067b83bdc17ee0f69359e5ecf61bba431d05695acf61bba0ad3309e83d8c16c66b4906d98200c8a7a08230491822f44382638ca29ec2b4c18665a31059d8288c19e6550d264e584f6192a0ad305ed85f6c3fb6083b067983bcc1be617f3059d832ac1b160c5b2a8e9647413ba0ea505d9830ccb6ba0b85060e826dc12e20f131c23936941b420f88a41ed4f749fba0bdb041d833cc2fe645f134e4890429fbb0ddd07b182d8cd692080328c68af441446092321a682772a7bb0ddd0569825a448a22cdd04258292c1b66080306f98202c5fba0d5b055d8a9c41ec571dd871696b72a3bb0bdb067983a74e6c17edd860082f74126a0d3507ab82efc10fe097f3a0e8223ab5bb0801042496e741666585d0718824c416620b49040b834dc1f6e0e77067b83bdc17ee0e01342e965741ec617db0fed820ec1de60df30bf9832ac1b160c5b2dae9ad741ed209dcadaec2acc15a56b5d864a82b4c11660edd05c296474136e0ea5060e83c4c1b425ee91f278853c13c208b6acaec208c1c460ddd056983da4c4ba09dd065983d8c17b617db067983bcc1bd60e1b072d83dac1a1a08bd065a9e174f3d9625d85cd83e6c18b60cf3077985fcc1cb60f6b041d9747416c5785d85a685fd2b0bb0f6937ce5a17615d66b6504f55c1761bba0bdb06798386c1cb679ed045e5be768be20ad3065983d8c1876080b0445969b2b73b0849056991a7417b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdd073183374172a608b05079f814104a584d2bd282ebc1b060a532082927241e2678c333329fb54ff160b6707b382eec10f60ca707338299cfa960a2d073a9cb941b6a0bb523d283ef41c820dcd04ec8260afa970c0105ee82ad4141a0f7505ba839041f7a0f71288582e341359494b86ee82b4c1a0a538b069e820cc2fae0df706e982f34ac970ded3a25827fc1ed27aa506c1838b4ab1678c3055a82e3c141a087536429c4c4c6e5744b8731833741e1a4b8b3d528360cd09778c3256a94c84fdaa49c93c199fe2e1a4e0b2705dd829ec1dce08e71a1098e94f21208d3079693cb297170b69304582e3aa7170bcd3c4583da4ed164b0b2cc5837b4c116658aaac5d7a2c1891658b8570828da8b170b9b388593832b317080128c582a04e31779812d365462ea5160ded062493a2cbd177f0b21458c2029d170ae107875da2e1c4a0fc506129542ca6165d0b29458343cc5160c9ea945ccf8ce811628b850e9bc2a85170da707d382eec14f60dfb0503983041f12472505c45e22e15c2508b04075a22ef8ca1fd8a445de42c481d708b99f196132a1170a1d3045dc7c48c5a0c94bf85d0e24c18261d0b785d7ba4af4a308106d383e9c17760a7b06fd8281cc3d14b0b842b82edcf011530ba5e48305c172e686504cb5742e146e09b706db9cf24d0c9550b878783a7cd31a0e5ebc85dc4841cd5590b8486838341d6a7652b885c87044621510b858983e641df9410b864a82f64154a0ac326f996fcc192a6bf3076a8275411aa088506f692b54f1864bf3055a8c744141a0c0105ee94c8416ea0f753c8483ef41c820b6707b38344c17320bbb043d838e41e0e09070533837641dfa6605042682e344fb95bf386f697e4ad7e70ded226152fce1da60c8707438feaccd260bbb073d8364cc1254df3862483b4c1c3a0d1d058e83c74113a0ed7067b838bc187e09bf0bff827241bda767304c782da4179a094d22b99abccb5e70b053e395abce192a0aff3ab99b214c5863ff1055a93acca9e60b1f04429a3caa9e70fa32c79894f415ba54a2ac79d43549b8568f387bc9da8c141a087531b9833cc14560bdb26e18248c19ca0d63309c8328c57d65fc9059c8d23416be0825315158dce10920b8b06f58386c15920d0d22845d5ce140a0e0504829e0628ae7584d050283814120a0b1f05f78e23c150e087b045388b2c5a260db513755d9ce1a120f690582838b4105a52b33c5983dd416ea0875073a971ccf8e742931d8d571ce10920c9506ee82bfc156a66332c9993acc1baa0ed524b1834e414325c6d05cf93f941aca0b5f32e682f14af67309126d9833cc11560f1b051d833b4bb667ef504949548cbfd20c44aed9c248c1f3a3690a6d9c2b4c1b960b3b045c830ccd79277f507158b90c1de6089b0676586ce1bba17dd06fe984e45cc26e22a759c3004192a0bef064299b54c8462a2b0506822847f7a74b2a959d5b24491e64cd057f82fbcdc1a54632c0c5d2ce163e0fa31409592ce57ee429312475e2cea1660bbb246682ed4cc660a0ca859c325417ba0dfb06438371c141a0db505da9cccc1f7a75333e29824e412e20ed507c45ccce18020ba70433821ec1af60aa704bd9464418d97533860082f741db20a83152e83902b2670bdd3b66926341f7a0e7124669ed3417763c61064383c9cd4a60afd0656598ce1b8e0bc705dd821ec919a08a7073882ab2a4670801042482a24168209b104c082b241f8244f4aa19c2e2c15564f10a219d10d4e405783384a6828b2b0670e6d06bd83a9a90676e1d04475c0ce1dbe7942a819c2774173a66e2a019c36841ed2082d35a982ddc99a60d833fe68323cd90a0c95056983bb4d05a53211e2e95c84123e22d539698275411aa0c85331199f0cf5ea48ad06f78359480a60c3305b383d9c1b3e09b305dd821ec1e260ee70bf396b4c8f6a0d62ad69c3f0c1a464e6506bf5cb4ec85a72d52656837bc1b3e583506b29f70a99a7584d38698323aa9a760c120748281c4f82214eac69d8f44429e3c5d2be65c34e18020c492ee48d47cff9a214f06d383e9c17760a7b06fd8281cc1824a5120625ad4e9aa6755306b69f54c146e6ad531715f54ed3d277ecaea9dab54ff996d53b7c69dd129aa708ed3aa9dc80c1b060b830421906441cb60d5b0679837cc1d360b9b05ed8212cb6055e53857a82f34f0a54e53aae683902eca70bdd04ba835d41f7a62531c088369ad4a70c011b0883904fdca0886b129c3004c8a60bdcbe29c32541a0e0c87049c838e4190a0c58b229c26d41d6a3dc0bc29c2b0c1ed242e307869f24c1ada4fe92fc95014e15a622d5172e57e4e95aa78c3064a82f741da60e63066e9030ca64248ad3f6a8275411aa0c8505b383d9c11ce0bbb043d829ec1dce09670bf382c9c145a0e752442900741b6a0bb533a483ef41146570d0431834cc1c2661d4b349c2f74190e0e8705dd839ec1b4e0ce707de8344cc74942939f558aeaaf9276bfd270994c4cfcda0ad31acd82e6c18b60cf30bf982cec10760c332ee49bc4ac1270ee70673834cc1c2663a4b789ddc4c12227fccbb89c3254efd23c5d206182214190a090f070782e8cada95313854e9744c173a0d9d20fa5744e17360cf305c58396c16760ebb04248377415a66e130619990d4d90a0ac93b11822f418fa4280b709c388cfd214e1384008212412620d31070092d8cadc60ded3c6192b5487c609dd064e8257481860c950731833741daa08d5064292724a6427ed52796922b416ce0f67047382eec10f60a7b065382bec120e0b270516839d4910a72e5043693d94165a0cd1075450f8e192a0ddd07cd8216c1de60df307a5838ac1b160a8906ca82094144a0db704db96054190a0ab706918394418f20e7d044c55b8ea5460a36b371c212415927d0d1a3883ea41ec60cf307468c9a2c5c77fcd051b50b8ee6c608f725b187fb418020bdd055a9e30c95aa0a0d341692724a6420f7505ba99d0cae4248ad072083ef416ce0b99064e82eec1c724f650783998141bb14b6386f69bfa2e6c74aa32c26825349992) (ReplayFast.packedGroup 6 0x7ffbb7fd830fca5156ffba94582f7c481e0dc5281559fee81f60ee12cfd5efee18020bdd071a824d41a6a0e7706bb83b7c177e0e7f36dd5b7ee109259fb071883d2419ee0df72ddd828dab3f70c49064a9dd1411e609f30ff9833cc1be6080b05ed822ec16b66cfb05e4821dc2fee0cb720c89c80c154a5e0d11c8835b4653a5cfba0868ac6ad9f758fb20c8993ec187e3aa8b27dde3ec1f5e3aa8bc7dde50cfaa558fb8bff9ea941ede0b8f18478360cff9940fbabbd96dec2fee0e7f047f9c5ac1edd577b8718839dc16ee716b045b56dee18020bdd36bd838d4126a0d3506bb83b7c177e6dbab6bdc300418920c953e3d822c419620ab105e483ddc196e548505528325417ba1fed299092724ec0a0fbd33a4929ec16ea0f7307369f7a4dd914a7b85ee83ef4ce920b752c1993602f8f76c7b061f9eeead8f70c95223d82a9482160b7f2edd511ee192a0d6f0737940ac1b8a08a53add83a941b5e0a0f23119b2147d6208f3067998124e09947bb8657936eaf777703307d756eee192a08b70652976eae777633b3adc54eee153e69a906ea83b5488d15dbbaf29900cadb770b81245d536ee187a626abaddd9bd4192955bbbcdd82f341ed25eeabcddc32541ada5ebb0787823b4197e0aa51a8f90484e2d55ebb864a83294cd760cbf04889c5aacd77482d10a79f714b57754d331e85aaee1efe403307375caee18020bdd0bea838d4126a0d3507ab839dc1aee0ddf05df821fc12fe0b8107b4922eeafb60d6d2945829bcae760d093ea99dcec157d4f3bb4f49b54aee770911241955cee192a088f2c26910d41eda0d83364282a948676633ba1498afda86770ad32f118274c1666703b0bf183c4c133e0a2507b29e8ec17760f27231d82b741bba0ad3064e832cc155a61b307588afac1cfa0c44a31dcb8a411557a3b862482b4c1da609fb07238231c194e0ee70742834cc1726086d0736829a41ae609093796832cc16b255f5070f5c0eec0760bbb201d580ee1e4e611ca01dc3b9c68420cd307b3821ec114e611cabedd176ce7b6088f29459d54ce2b60911055f5cf6eb09a44332c1a9d8e41b060abf06e28209413ba1fed04ae92fe28bb7495b05ec9d54c157e0ac3337e960d4144a1fed04cf83274141a0f1305e39b694195966db85ee83b4c13c60de336f55ab6e18020c49042082a4413220fc905eb830dc19ae538d27ad961348c46583536429d8e4144a08250ff692fcc99d20f97157383a5cdb3654f2a7adc285c143a659b2d7982b5c17ba0ab524e494c84e5ca0b75275283ef410fa0d1315f5984e41f860c9d279683934deca6664acadc3254190a3a3ca4add4a2ce2b77553044b823bc14de0b6f065b835bcd9d54e5b862483b4c10520c650532839941cae0c7706ef824fc117e5c5b2945821baf8b7458b15fb5716e192a0bd905529d54c2fbe0ac32dcd904841222081106dd82c3c1776583505a382894104a1fed054f8297c1e2649052e368314caba95b9ba6cd837b4b06a0a25041282a7c14be0f13052995752db370d9d263a5366e161e0a1d34cd9966e9d46459ba9e49383486865032b4cdc38b4e335499b86169642ae3375af30424832541bba083f055a9346c1432489b06ea83b5488d245e5054f8297c178a749b20f482834bcc60875077783594cb9a57b2ba4dc2f741b8e0fc705dd839ec1b4e0ce720565226eed9a671b200e83f1c104e4bf5073d835ec19ce09872456824e2ce370c0105ee83dd416ea0fbd05cc8344c1c827b4d06dd82e2417760fad1de85346e17ba4a1b3b669186c141a4ea505ba83ef410fa0d1315f5984e41f860efd06338299c1776087b06dd82fec7461461b841392fd41af60987071c5286e192a0dd5076a834e4130e2ff124b15706e18020c9505ee85fa43fd20b17079b8373c1a5e0f2f075783684c7d60bd93aa9820bcb7d60c0f065282b0c143a0e390643908741d0d5beb864a96134b06a0d83055290faac7d7528b062750fae144a08250ff6991e2dbd70c95075283684a51608ef3aa9833fc143a0ac307a99369415ce0d7b0ffd99f42fdd70a43390157baeded652eb063783414e5d60cbf387593a2c192a0ea5050e9aa02e5d7636b056954baeb9d6720305219f3ae160a7552ae75c2c14d9d70c9506d09c3ac1cde708b064783a94e8120d8326e49fc2ae1d70c95281583714114a0ea505929bcaaded70bd9058283254154a4b6b05619c5ac82420ded1e2e52dae15a64033065f98dae92d67dd50575827ac19e60df3059d8216c3fb609dd07b182d8c10e6238ca4b5c360cd859716b857a9042aa2d7080106ee83a0415d20ee904f482fa41a2e0937059b83b3c179e0e2f0597832bc187a0b053135da6ac1ada4bab042783684192a47ab040783db411da0e250fe7940ac114a0b25364282d3c119e54330679822ac1476088907c289fdc3fc547ab864a83a9413c2538b0fe752eae192a0bd936d582a94c55608ed2ea98203adb5779ab0407823b4890a1fcf1a8f90482f3570c9506529f712d35742ab042783684192a0aa5315583b84101e46ab076a85fb4c7a2214f3fe651aae2fda54d32cc685fb4c7a258d310a799c52c557410b0fe750aae17b20d0505e682b84101e70ab06e283f14184a08cf05a79a63413c21fceb855da22c51020a430fe782874d5ca502ab795dccac1d1e0a0f18478343c146e0f0f060b8341496570bcd29455ccae10920ad33e9582474aa557d2b842b82edc15be0faf06829222aaa57084906ee82b4cd8560d3d057183b8c2fae0df707b78237c10be0d0505e69b21492420ac9067887f94c2420aab0755826ac19e60ef306f98262c15e60d4b29195b0ae1002782b054083c5c1a0a0bcd38c55e0ae160a082d2396960d4cb1608b6a815cbe0492960c6f042783c5c116e0faf07b7837b4f7960b693b655ef2e179a5acb058282f7415a64ecb07869db2cb09a0d832c1a83db4d90a53213c6182ad4141a087505ba98dcc1f7a0cf3043e82f6c57d64dc30659984e29d9756cb3b65d822c141d56cbac268360c1cc60cdd342556b2e1802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c5aa29bd04dc134a0c5707db83b3c13be0a3f079f9c22a826f7637049782abc160a0f692f8b5d8de18020c49276b83e0410820d1107e48205c1a2e0a5705ab8275c106e0c37058283da4105a0da1341b8335ca98e2881376b5a0de15ea7fc7050b832541d4a0a1d29458225cd5b6648533eb992cc15ad67d7878682f74bb0e0e2d055a9e30c97e653210676900741e360c9b043a82dd419e60df307de82e2c1b960deb070d82cecc6e61fdb2cad83434b9e26e27064b5bb5ea82e4a16a76bd2b5c1aae0bcf076f836fc1cfe0b0504169caea95af0ddd05699761cf1ae0d3d059e8238c3fa617d7058283da4105a0da13f035e35e9cae0b0505e683da4f12e6b57040083774bb0e0e810774827a417d20e17049b82cdc159e0a2f20a35ad5e1b425d5704ab829dc15be0ebf361383c3abaaf61573aab8be04d2ad7557aec387f5c182e08d738b582b841e2d6957b8ab82cfca7cd7157a44b82fdc952d6157871887f9c10ee0af73613838da9caf5a570ff382cdc12ee0af70ffb90a5ab4af0c9505ee83b4c1d4a759704f18378c14661fd705fb832bc167e0a7f05ff83af4160a0f69041699b6c1b420d6d26d292cac180208ef250b82b0ca60a0b67067382b9c17760e7b06bd836ec100e0f07074387fec17124f4507c487fc49ca5759785829665c145e0f69041692f9ab32f729738cb8be04fd2d7197ae4b827841b427a17065f5fa5e105a0849254b823241ed20da13d0b9505c11ae0f17324b9d54a952f0f69344b5ca5e1c3a0ed704df90a5e160a0f692c4b5725ebb0e0957053b82b7c1d7e4496b24bc35b4c7cd4497aadd831baf12f1fcd3a635625e105a689786d094f9a912f5d8704169caecd84e0da107c79881abe2f0c0105ee82ba42fd21fe9048b82c5c1a6e0f3704e785f3c1a5e7d1706278cf8ca8d97d1785ec9185ca1060c9504169706c1b420d6d308b83b54e22e742706075c45e1586527d071c5845e18720c87074382eec1cf608070bfd9b09c983a0c0ea30bd705c105d7a17aec382bd4e2d6502aa50bd805cd82e5c17066b833fc16fe6abaae0bc7f34faa56c178bef93f9c3f9a6a86aa0bc3414f02e09e1046b5e05effce081707db82fdc16ee1fcd29f35805e157e1fcd395d5ff9edfce0bcd36135bf9eafce4fe78bef87f34aecd57e7841696f9c19ae0cff29f356f9ed68e0bf53a3652f9e1c2e0acf28b554f9ebb0e7e06b1f3c3124bb0e0bd928f3838c41b921fe7059b821dc12ee0af704169b09cbece0a053f035479ecdce09a5062b83edc1d9e09df051f82f34d84e5766b373d761ce2d654e710a7820b45f025d8705829211ca58e70e72ec383b5c11ae5abb3a635539ebb0e0b0504168be04908e52c728739c39e9d8e7e06a873d761c1dae08d73f859d31abecf0c492ec382f24b9f60cb6abb3c3124192a0ed304148319414ca0965072b831dc1bbe08bf076482c3c1d4a72c706b69019c1b060b0524b382b0cefda17dea4b3c21bc13c20c952ec385f7c6102207106d382e9c11e609f30ff98c1241776087b0679837cc10160eef06c38311c1a160bdb045d82d6c1ec60b632f0683f0c19460c1f0782835e4100a0d910568828c280cf57a7078682c149e767c5b2d799fd32af4f083f2dd385f7c160a7d52add3c2bd4b84e086f048882c149cb64f273c5396a9cb14e0d650716833b41e36089b064d82a6cbc460cf30779837cc2fe6092305c58372c1bd60e1b059d838ac3fb60a0b06869208ab54f0801064a83774bb0e0eef06429908cf0a2499b151582b44d09a0cf304758d394c6e578a787169229ab14f0c952ec394eea914f0ab504a695b24c99a5d8707779518cc8466962a793c843c19e60b8b06e5824ac11d60deb070d82cec1a1a7d2704ce8ffdcb9e17d27871683004192a5d87055a82534dc4e0eef079c83214c846785105068a8ac11420ad11fde8b4f4183d6e2786ee8239419da089b064d82a6c1de60df30bf9838ac3fb60a0b24118a3e418fa3e12ae13c3414a5156c27868482b84e84f5d8737e39009c2faa0b5704bb85f3c13be09bf053f92b1c18dd402785829ff1e8c466c8533e35bf1ee98e08ed20638277ce58d67c7842482c14b09a3eb105d0823cc15e609f3067983bcc1be60d0b074d82e6c17b6094b06758246c109617eb045d82b2416ba0dd10518889f4e5920d0d309c881f29d8f5d870bea82d5c12ee17cf04ef826fc14fe4ac7bcdd98b1ae58f0b05272d54b1e1c2e516ab163d761c16ae0a7704bb826fc14fe5eeaba63c2bd4a98f2f813f239bd1c818e4a470507831bc109e08b7078b910ca818f0ae904e785f3cf9d56f4786829ad1c15d20917069b8273c2f9e708b06075ad1ebb0e6d470bea82d5c12ee0adf04df829fce5d56d47840083774bb0e7eeb0774827a417d20e17068b824dc166e0acf05e79051e1c5e47babf23c23b4182e0a37040783c3c1a1e0c0f25238283c1a0a0a433a365291e17b248473e23823b4142e7786be23c3774bb0e7f870bea83cf412ae0b57053b825dc137e0a7f2add5211e10ae0877076f830fc160a7942bfc3c20049f0e0c813e7553e1ea2d67ceabbc3c3254bb0e08ed060b83e3c111e080f07878343c1c6e098f055282c1480655d8785ee83b4c137a0dbd07618270c1b860bc30719824cc1bae0bd7077b827dc165e0e3f07df837fc3ffe0abd05e682c141ed24a87057a9041ad50f0de126a952a1e1efe7c872c268360c67c673babe43c32541b1e0ea5050e83684a5160b6f05619ceec99927087071693c1ae10f0e5b06ad833cc1be60bdb045d9c41c1ec54f07a983833cc16765b0722cd8ffdc97195b07877f9918c78525463248354c1e1e360bdb05b183d8ce20e08bb06f98356ca20e0eff07d19918c7852329d2483cc3e46f497107b0838eaa2a20f0ced22cd5841ec31a0ad2a083df54c1efd7e07bdfd9881c1c620cf72303903ec1dc26dfaa303c325417b20ae104f0828dc16ee0ea528155881ecff60bd905708278440e208f30679831acb00e08770bfb94a2ab00f0ad33ffd820cc2ffe0dd3047f8c23cac95) (ReplayFast.packedGroup 2 0x582972dc192a4137395b82a9410dd72b7864a904dc1d4a0b0f05e6914dab96f413707b4820b41b425f370437914dc826e09a5062b83edc1d9e0dcf04ef828fc1e7e5766af9bc31241da65d87209b820a4134a0c6505328399418ae0e5707db831dc1d9e0dcf04ef8377c147e0f3f045f98f9c1ada)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b4 : f 4 = true) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h65, h79, h86, h93, h97, h106, h113, h120, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124
