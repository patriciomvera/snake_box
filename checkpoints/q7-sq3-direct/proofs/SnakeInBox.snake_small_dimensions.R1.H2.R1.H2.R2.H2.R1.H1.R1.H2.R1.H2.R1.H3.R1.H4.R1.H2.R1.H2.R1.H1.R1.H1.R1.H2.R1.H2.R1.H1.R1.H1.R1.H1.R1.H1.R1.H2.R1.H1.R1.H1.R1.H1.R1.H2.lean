import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 113810124955783) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 1253401)))) (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 21442960056323)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 33538661720085) (leaf 64325524299813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65424767508503)) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 97926681079912863791333380) (leaf 125907840311429))) (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (leaf 137221566956385805480247430)) (.fork (leaf 40136939708425) (.fork (leaf 57730333745223) (leaf 57730333745221)))))) (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301325)) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61029271330887) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858316945)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327672045637)))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 136903762043033) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 139103053652125) (leaf 143871470702081848601379020))))) (.fork (.fork (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915945) (leaf 136904835899561))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856913457) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511223) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528305946681)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905641238745)) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889919) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4227389)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4325727)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424145) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4424169) (leaf 4456937))) (.fork (.fork (leaf 4506089) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (.fork (leaf 13825064979) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 942139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x28a4b3588a2928a8f03ae81df00f2a07d603ee81f849b22d149454781d740f2a0f2e07d701f740fc24d909a175145479f81e94a16939e20802d12d42080104808900751075381d780ec2076a076f142d0a264843003b222d9c9a16320904478756a8971342c151c4e259c5b0b670ec94e8302f523339a1ea85f102f9031dc0c78063e0337033780eda0789078b01ff896a0046e2882a26380ad413764350a1a8d0d100d17068b14431086051000efc23f9916ce0b8e63bf0a8e07f322d9c171c4d2018fe933d43d9543fc0ff2d07903fb22d98f7dc7c70efc416c85b5e8fe6431001ec90a8c0a372690077e0099d2ef6124e50de423b01d400ee4077d03c003c381e2e50b42874a2d9c3c15342c151c50e203c13438d09e93692a1921dd20860088f03c12c9203ba4333d0cb00a8e2864219c40edc078a03d201f800fd807fd285a011b8a19885b205b301fe9a0f23fba9a164e2d685c8fe7a8284a2f823701338a1668b9703b481e181e7c07dc07e7942d0a16ed0bb45b387f1a68581fc59c4a8430649107f145b39342e716c2b5a73753480a13c505145b3942a90a2c0ad627373413c7afd34809d9c50a3285201ea81ebf28f69a413cc29a400ebf077f01f501f9d34420bd484f4028c141e1131e04c802b3015a00ad427312847a2f981d7e07d407e74eb08200217a9a0f650844268013440ea4077003ca027bd491a4dda9c3a507c42d902d9816ce0faf07ef33c7c7efd40e2678c1e789b401fc20b4d413aa0de876803cf03f380fe0cf5245b381590159d1b7e9ee4506367e713874a0744e255387336800f02505642d9140647efc10019e2e4fcd07d781f8c0f024e255387341590b640b6607efb3f947ef53480986cba0642e301868b76535bc3d6c171a6cec223e5dec16609fee853802b501590159c503f43b401e781f9c07fc03f822d9c4fb60b8e918b503743ae01e500fa80fbf026713dbd9b403ebe080085ea66901409d0aec0aee05f303afc1dfc0fd703f601018081207e345b382e3a628c1001a046840a03b6cfdea81093dca80d417a9199ccd20063b818f418fc04ce9fd70658280b9294e755413d00a740a772712a13384e1c8703438201c68a00c4e2245b381f451f2c8fe72690139fdfeec17184e1c87014381a1c080e080742074781c6862bc4da0269001f451f2cce7f7fb94f41032c017a9199ccd20026702a389fca8c77031e831f80eda3d2f47f3218680c4007b24efc2c838200224f99fb8840a040b0255812ae076366d04ecca7a9024f99ee684f427b913f3d1dee07d40251825381f5ea73105b3b1d8a7e5a1f8d16ce0b8e9aa54d202712a11140884270e4380a1c0d0e0a8e0e438101c100e0c0e0f070b0387c1c5e0e36039181d081d1e073a038a81c840e9a073805cb0c57824ee4da003c093e149f480ad742ac93e949efa89671d023a1082ae07c08667b34809f164f7d425e0c21925f84f90532d28034263a8bae05b78339d17accd201fee8c61180d88c0e74154d2007cb22a7c1ede8a366425093f44b38154812cc8f6f446bce808361a1b150d100d17068781b880d5c13279d0f093e425629cc40d4286a343440345c0d580d1603724e87a7b8b2eda6cfd3dbc172d3d86127c8cce6690015200a92054a054b03bdc0fa807e002518253819ac41680f554f5942180223c4c468f57077383d9816cf34569eaacd9d43c501fb2716c1eb51eae0ee79c4d093e4667217300b9a078503cf03f380ffa07f045b382f3d4eb623da247f23d7d0b8c088f9b3b4d2004c70263c099004c902b3015a09e5e879e07e701ff00ffa0a8e03f822d9c99880f5f4447ccf5849f233399e3e854a054b01d701dee079403ea03efc0fc00cd62690119341f5ecda00f550b96278a819609e344ecc9de90400678b21028102d38764e633b220bd48cce42f8817c818ee063c063f01db40f1210824350a1a8d0d100d17035601ae41b2c0d16054703f9916ce4efd539882e3a0b3d34800f649df8051b8ca3c6dbc1df9024f29a94fa0c1001127c85ea67722134009a20770025622a380d428688069301ab00d644ea9539889efa685a2d9c127c878103f182a380958ceaa4350a1a890d46a731034401a281a2e06ac0359037780d2a06b5068b01b9274d41e314e6b33d60800840a040b1294c3b1c10019d8688172685a2d9c3c0c24f90bd484ac4350a1a890d46868803450345c1a4c06ac0359037780d2a06b5068b01b909d5e8be62686cd0ba75102a389d524d0b45b383f9e64ad34800f48260d03c629cd40f1c8a3772f1040042f533a7509a004d113df4d0b45b382a389d0e4e8c18fc843251c2c870c438101c181c4e071113358b1481f2ccb650fa305ea451b03dbd0f80cb7f96810430027ca13e99cf81f020faa07e803f6c0d0851b23ad85df0235c124cbcda080085ea42750275a593426781d4c0754077301e580f3007a02646213d094a61e6a0a2c0a2e0517814600a320565056781e400802ce56420a011d80ea0077203be81e001e2e077443c122d9c9914854504478171a6b3c24f9199ccd202720a1528152c075c03af03bdc0f2807d403ea81f700fc004a304a7033580f5487b442a30cdaa0b4538fd976d35669c788ebf2686cd5d83ac81d609a660a8e07c703dfc1ddc4e3103d6a2d9c9ac735c69b3087c042e302d9e6b8d03409b224e2603b203f9c0fe20658992b0b679ae504f4028c02e5a70f535480ec8076303c0cc8ea70e336803b1d03409c32cda00f03092726c89384d0fe28b6703103ba48237137499c188b671904b35490b20f4f69a40076407f3813389c080fdf42d9138024c4d34800b4c4df85fdda18684da80f96453b82a7c135e4b8d0fc607d1a69003f79940e4de0430d04c9d4da806e2437221b951f2c8688068b81a3014ee0a9f04d792e340d7206c3035181be40d70051d972b4d201fe9a15b40f80bff0259181f459baa8a9f1ec212df056bd34801f2cc0148043046e26d001d901fce0f6f451b013389b800fdf42d90dbd5264e86e2434401b789b821dd71fbd05989b5f4d201fdca4c9d0dc48688036f136d49a400fde45b301749b18c16609b4007f126d7a3dbd146d05929b520f6f47efa16c8099c34f96d8d0b671904b35490b203ba547d7077203c001dd10f048b679989075203ca4bec849fa13d09b3084b1051bcd67a6c7a2a3c0eba077c03ca81f580fba4d6145b387d8832c011b89ade8b6726c3a1e781f9c275b92e3093e4667334809af4854802a481528152c075c077b81e500fa807dc963d4d5926bba3afe6ad535d50a2d28f69ae0876903c302e38991528be9a412efa9a4007f103cc81d8c0fe00faf03f1862f258dc24fd9a4004b2268b077485c707ad851707be83ec33579171d322a171d324e0aea079803eb134326ac41d4a5f6534800ec20efe03c003f3c0fd93172080085ea6690135050aea0576057702f981d7e0761077f01e000fa80fcf03f60101808133146080085ea66901317509a004d1026901d481d4e077003b901e501e5e0f3e97bd07c045b38e3187100088f269001eb01eae078c07b303b9c0eaa0f5f03ab01ec80ee807b003d502e3a62841e840fbc07ea07fb03ffc271a132d03f9325c50c4128f66dbc71369a248b8e1904ca2f83d6a151a64ad34309a1a4d0b98b90b670fc70b8e0fc7040042f522638131e04c802648132899e28576057701d841dfc078003eb03f3c0fd407ec020301024200a868806cb4cf4851bcbbd83f1b2fe4171c1646998684f426701334d0ef813764350a1a8d0d4a8688068b81a381bbc06e406fb04c9c6d801efa0f0c13764350a1a8d0d4a8688068b81a381bbc06e406fb04c9c6d801f12998a13764350a1a8d0d100d1706ef01b90264e40420be3231d9869e0b9669a9078145c74c5da65ca11d80ea2077c03c303c3c0f140ee742a28223e52ac4dd90d4286a34352a1a201a2e068e06ef01b901bec4c9d475f01df81f7c07e207ab21514146e088f26522793c3ec5010828a2137303ed23edd0f6ab1f596414c9b651e87f1a51e81960151c0fe703c101d900fe44b1b0f5b4c9007ab331743ec413d0945e1f620f0407e4990b078d5265beba828b028b8145e051803c84c8383f903f9e631d319591fc8c37030d031b8151c180b03ac9034098ecb8c6044783d9a639c3e380f7c4c7003d881dd00f6131420802893f42671319908f408f6025901e20172c2cb1126d3ca48b3b075903df4c6283f8cc5c83f883e3881a0078203e2cc5c831048fe8200217a998284c5042bb02bb8080c040907aba14600fc6cc07199d4c38647f230dc0c341e4f431001b890dc8ca2f454701a201a2e0516063701b780d4604ce0c0581eb9172c16ec1e5389c3877f83d7a986c85180f5b4c1703d6b2c94151c4c1c430d04c9d0c380c3e037121b914c3c8688068b81b781bee06a302f4a2e5880880fde538ba133869e8c97b05d3b484979fb3064172d01a6972e144071d9043003d6af42d8d5413d097f0065802a3010010bd48cce658da15d815dc0406020481f8d97f2334446cb21b310d100d1706f7836fc0de005e842f4a31d90c748cfe2b6f061a7a5305160517028bc0ad2088f07bf01f018d528c3706370602c79491686080085ea42060267809a004d1026903a9c0ee0077203ca83cbc1e7c07a103d2074b49770078c65ec2151a2d14151865864bbf42b902b980a34078e478fa2e5840561df9133887e300f228f2642ad078310d868d8e434401a380d680def03708946028942e5895dc395845cb080ac95d89df963a3051825daa2d9c3ccc2f59199ecb98429c014e814ee0f2643c8a1e6564128430026701244195e0b961015812754d4aa67a070fa74d90e040c97064b01ca43b188bf74673a1a1201b476365c752ca196624c9e127c8cce456ba14950a488c8f0240c041979b89efa5c502b5d2658fb8a156e4b82430e030f8264ea30b43712794a4bdcf610969e4b71199d0c5f04eb1011428a41574199c89af25a78f7b019be862905d30323c3b94401c0c710ab725b4a1a201abe0def066fafbe593c325ee0d2006ac035c92d05837c15980ad005e609bb21a850d4486a3434401a281a2e0690035601ae41b1e06d9035e034581b5e06e41837b2cfe59bc28b83e341b890dc886e5437321a201a2e068c034701ab00d6406b9035801ae00d1af526967e27be80662f9e080085ea427a8109409d8087e45f3a20be4b94f69113de9e90029081480964866a20dc486e4437321a201a2e068e069701a8c0d1a932a6354b9e528092b4717cf3d3673b149e20bd50a3603e032c7c7b7c28d9f3e4f4e6006c128c129c0cd6901f45a22574a13280b684a3d03c092bdd0c342c6a05cb126152dd81f8c10158f4290fa2851a03e023dbd0ab41e0c4361a1b110d8c8688034501a300dc40def06ff035380df806f124bd125ec28129812172c37fe5ced12bb840561df90fc61261579821f463c30acbb4d89202b0efc85bb1e855295509924a9c42e312b1894ac0781051b8e7b10c344ad707b7ab0b493c00fde5cb926bad117e61f292ee49e007ef32b401fbe9423652dc9af98fc8b0f8585007c055100c7ec0fa2a7f207cb21568f05c16c816cc0b6707efa3f790f020a3718fc8b0f858503972250601f0109fa84fe55100c7ec1ede84e804d701f454fe40f9642ad02a7c3c1886c34362a1a201a2e0d0f034a01a840d680def069f81001199c88ff24f38950194ea126208008cce6538216c816cc0b6707efa3f79146e31f9161f0b0a072e44a0c03e0213f509fcaa2018fd83dbd0b9004e804d701f454fe40f9642ad023fc153e1e0c64f381b0d93de0688024d212610d2806b406f78109009120cdf4467818c4e08529580f020a371cf6218680b90497724f003f7994b4ab3f598f05bb04da40f96454f8faf03c18bcb3083f22adcfee42a99e5343dbd63ea2c2d1940397282e4ca2f851b9290a52942d9e51ed29310b640b6605b383dbd72e43f7a172c36de251e83dbd0f0204ce090f812756dea861a93554a1c45b302e586dbc4a3c45c74a2f83c081338243e049e424eb28d4808526260802861a027ea13f910bc04212ddb48fe430d030dc0c3c1e4f437121b8d0dc8868803450345c0d6406c3036c81b780d2a06b5035181be64b8528350b644a12430d04dcc287e497103c084dd8172d268e9420ca0392e30fde426702e59e7c5282250543f7968de3f7e93e28b6792e3061a940b0fde42da8fdfa4f8a2d9c186e061e0f27a1b890dc686e4434401a281a2e06b2036181b640dbc0695035a81a8c0df20b8e92e10fde61d80fdf866721a791a7e8688068b837bc0d8a32c219bf08ff0647925ed149cb1f70dfb06050b05155c1acf251502e907865284a06de46df2e5f40d10068a03508353c1b3c0dae0371037bc1bfc0d2706d301b680df849c9447f0160495a41001127c85ea466721035936e0cdf59bb0cc780958855e0244125f009848be74232017f417fd16d60bd4862814d182f9d88668bfe055382a98f1c433390dbcc984434402ed8c0c4100509fc84fd44df8138010bc1c43082b0400449f24dcc9312bb395285237791bbe86f2434401a280d1c0d5f0371035980d34498b42288106011bc84630231027fc4c0e12b2286c9464334f093f5d93a12b412cf016e4d8899ee0bd486de4f0921a200c6c05fd06cf01654b2f4157930842e9a4bc41204114cee46191ed21e0d868d8e434401a380dc250ae0c90293a171d23fa0800893e64a022638131e04c80264813280ad0491564a092548095884760477011e40ea2077103be01e181e1e078a02a3028dc111e1e4c03c1ae57c172c3cf80eeb0400449f211200892089603a803a980eba07690ef28223c146e45a54507a2e580c543cf80ecb4931127d093e4667217a50bd08ba702e902e984a3025f05185a1a00176c05dc248ab24bd0ec00eff0959093e6492812b108900750075301d740ed2076e18f8c912823b01d440ee2077c03c303c3c0f14054605cb077bc172c26d4136201de13f181e0c0ef5093e43aa83b9c25641001127cbd0b2485a1128112c0a270eb10400449f212b1101e078343c22233c0a8c0a37161f03bb909fa84e80a290400449f31aa50a70056902b501590159c48c5422502258112e095604ab82038094c05ea646a22f5c199c8afe246d817a18816063a528c3016919fc06f8434401a281b2c06dc02c8a16a02eec1b791b7eb50216dea1a201a2e06c982dd48c9436f21b810d10068c0371037bc0de20c76431d2c3fc3ac417a50bd08ba621d7c3b98200224f990c684760477011e4095204aa03a881dc40ef80eff03c303c3c0f14080f025282f59199c89272444214e814ee077a43bc22e5809220caf20350dff927b405e942f43056d174c05da0344076310dc40def038104da919bebc0c070f83a3c8b02067c03c2306f083b23a1d449ba8e60182c0485179882fdd192e066342b8afc18773a223c80d4487d031d22e586ffc93da02f43056d0d11016a1bbc86f04378a1a201a2e068c06f7835f80d8c06e0032c02e586ffcbc0c03c2321a93c180778565ea6d483bd229fd09220caf1044828fc602a12760bd48cce63cd9212d0cd4108758f4a1b791b7c8dbf437021a200d140d17034601b881bac06cc0378831d90c748c1f19b1119f062b424f9199cc7cb421812039151e054a054b01d780efa079603ea81f700fbc07e002518253819ac481f590a210f01a1e8689641621a200d14130f036f037780db82bd70bd1480f03d52c851087404f60687a1a201a4c06b2037503778115e10d518ed07aa42f53203d58a28d0f4344a1a350d10068a034701b781bbc06dc0373017a18f8c18ea099d05a2080085ea46672e7b08fa4bd3d09b9850fc27b405e942f42ecc80ba205da128a831d90c74a4f3224384e100c4a0cee067f093a1183e061020e38337d0b228def437c21be50af80419034401a281a2e040d435f01af01ade04220212016f00b70415b60a9012f070f8853923ec01e4081a007be87110401449fa23dc172c0ef642673b9d9c99a93cd6c5c0dde4c09217a10d111bee8f8a36d8449f217a98f82333a830c2f9e127c85ea466731e89129c066d23d8a37790de086f143440345c0d180db7037101b300dc00be74593b061c2f4417a90c74c7a602f421b791b7e8688068b81b880d98255217cf31d402f5236dc0dc44d8a199c93da02f4a945418ec8cee16e431b0849f217a9199c8bd723a70b6f46356108702f4a17a18f008c4f2325a31d9152c0dde46efa1bc149f8068803450345c66680d2706b301b308e261652127c85ea46672db61151e054a054b01d780efa079603ea81f700fbc07e002518253819ac066d03da21ea90a34475b063b218e90c02059446cb21b310d100d170687836dc0d3005dd42d48c7d8099d059a08008dde437821a201a2e0d0f06db81b30164e859442eea16180b001036199c843023a0a2a3c0fba47431c99a93cd6c5c180b4c0b181d86278945463b424f9199cc70e4627831d91bbc8ddf437821bc50d10068a068b81a301a1e06a103648349c1acc06cc03700c85058a2108702f4a17a18e1e471942a502a580ebc077d03cb01f700fbc07e002518253819ac07aa451bb1c1849f217a9766433341632816450c0a05800284225bc457c1f5605a51c2d0faa07e8816946ee46ef21bc50d10068c068781b806428108702f4a17a18df6875e03be81e580fb91bea6668e4ce127c8cce42a502a580fbc07e002518253819ac07b443d5214698e0c17a918ec863a4c0a818980c0246ca236e8e4cd172e0f0e079f91b210a7c3d31029d029de01741df40f2c07dc03ef01f800fb287b463642c85114ee0d0f43e4213380d100a361fd8036580dbc3bb41f6d075e03b53933849f233398d62393342a502a580fbc07e00251825380f548a3718e0a343d0d1286880345036580dbc06ca02c8a17a10b50b196127c8cce42e601738210e8dbe434501b692c4c24f9199c8658233c22e5c0b9805cd03b401da80f0a0f0e079f81f740fd00ff603fe81290129e0bce436f236fd0dc08688068b81a300d4206e2036601bc48d148a2e0f8705ea51ed031d90c748f5f42a311a04164eadbd215b04300267028dc8cf8395f201105ea462782f9d18be1f0e127c85ea466731725151e054802a481528152c075c03af03bdc0efa079603ea81f700fbc07e002518253819ac066d231a228bc8c8807aa632682b5d0d8686c646c721a200d18068e037101bc40dc20c76431d217a1189e0be7462f1eba84c70132a0b4417a9189e0c7648c7a1bc10c0a0d17537105ea427a1179c63b846382024217a98bb0063a460f818408bc82c9e08741360427a849b43dec17a90f6890fb054702e588bf407aa58ec28f688ba045e722ed02638809a461662f40937c17ce8c76431d243e0183e061022f201645164e8b3711f5a2f3982aa1a2617ac8ccf43ecb177508ba05fc057f117480f90855522fda10c040563744536a29a2d17ee8686032a018541c3e8711438101c182dee872e03420574a2f905ea828d07acc3c3041665cafa13280860415e15af248c02ca243bd18ec86ce4344018080d1c0d0f06af1c7f926f981583733058d0d1cc7761b2c86ce434401a381a1e0d5e11f584f9862b117598bb031da0dd4c16b1baf0dde58eaa42282f522f9d5f3c33890dc509b603240525835ca1ae90d10068a068781ab41b2f059e8af085160517028bc0a300ad603df03d3d151c07900200a24fd111e04ce22d7903401ddc45b642244586a06445b482cb059d8200a24fd111e04ce22d4a105008f408f6025901e201e2f0d821ddc45a662d24593a2d245a18447c5869a43103fa09ac2e58f0242a38099c40d003c801f108b328fee613487faa2cab09a40fea395f0f7107f81caf87b98200a24fd08220412022601134113c076c076f81d991d5e8ecf42a3458283b483b5c0edc395f1d5d05b5732f0cce46ef21bc50d10068c06f781b8019be867e0bd10400449f217a9199cc46e4327114890894089703a803a980eba076003b483b5c0edc080e0253114e48a9a41c7226710ebc0c748ece46ef21bc50d10068c0371037bc0dc00be7466fa18440cfc0c9f0593a17a11d6c843004c701506268417a9199c866822a2818e9183c0be7629386e382f5237790de28688034601b501b6e06e2037002f9d811a0ba6858305ea45eb914b50c4c0c7646efa1bc50d14068c037e01b80831510ce199cc526031d219f419be86f843451e508378a1a300dc00afe88170400449f23339892084760477023bc08f0047903a881dc40ef80eff03c303c3c0f140404040781284895a898e0264813280acc056805471131889ccc4fd5b17060551bbc868806f78337d0cfc05d2179d44fa4378248e627a4333918ec863a4627819f44846dc3e0bd48ddf437821a281a2e0d2706b301b680d2408af057f02dfd0c0044bd848305ea46673071c899c063a46ef313300d100d9e0371037bc0b2a0be7466fa1844193e067e0593af4a80ef4843003c222e580922b4820bd4c16d199d05ea46ef21a200dc40be74308b3628667219a0896c8dde4344035dc0dc40de720c844ba82f52142109b305ce0bd48be7430902978328c17a918ec863a431401898183c0be7437121a2215ac17a9199cc49a063b218e949e6067d060f112810c4c062905f3a48ddcbdc333919bea30b46f7a313c0d10dc3e199c8dde4378a1a200d180def0370017a50bd0867e2ba5447d2243a37790de29812434401a304a86255e262905ea463b218e949e60c1e1c99a4f68189e06291d0e85e882f523339131e13764be321a8d0d4a867d060f0345c0d1c18930372037d8282431da0bd4c25a21fe22f5c15fc444c21b49115188ba0c7643130313c88c0445b726735020e9604dd9e53c377986b4945626ec86a1435121a200d140d96036533459296016511b2c8688035081b881bde137680e30400449f217a90890044a044b81d401d4c075d03b001da4101c04a62219210c00b2886cc43672345c0d1c06f006af031d90c0404fa878b0ba628d7442a436f236fd6a040688068b81b240d99054e88160c76431d260540c4c0c4f03b2a3ab9146c441b07673107482ae17a2131c0a8e84d31e374e44051450d1006f946cb0345c0b228daf02d402db80bd0b7c844c7011f0151d0a02199c8dde437821a201a2e06c90366016450b149e37433402e9883140c8e03131dca8200224f90bd4c35920e390df087d285d21b170cd890afa436945e721124112e3a1d42cf2307c7642369a0800893e61d4a112008940896044b83a980eba076003b4820380ecac3af076730f1108600b2742f530f3c0c748c1f0858a16290dc6868a0d9505ea46ef21bc10d100d17036481ab80b148c26027c8223c3aac333987628a3603ac23ab927088dde434401ad01bde183519bf075849bf018e91bbc8688035a036dc306a1776151c04ce84d305ea4f1ba72200d100be746ef2dfa8200224f90bd4c35e49ed04dcc5fd0143f09bb0f29c82ce05e956db294540ba20ba7063b218e9270804ac58d821894183e04bc0218016450af80aff0206a10880f2007be205a10e14099c07c487090a371e9f0401449fa1f090f8285b51634a1130113ce2e20802893f42098105008f408f60258812c80ea00788078b90da486bcc36849ed04dcc0860137609dcb1b0a021406aa1af2bfa0287e416703ba21518146e04ce049b22e59b6f5015c48080c764f2db5658f2d13768667219a00ce80ba6218430d08302425da063b218a61a3c4dd90d4686a5468b81a380dc80df6187f8eef9c99a4dd90d468d1706d78b6e8200224f908900449044b81d400eba076902018203880ba0765619a2ab386ef431d90c748625031483ab970668688034801ab01b2c397b44c70132409940a36022e90c810dca868c036c0b6e849fa17a90bc40be74858a3178183e06100218010f91d9c859144f7af9f10b6a057c04d70385d60d6870402568399c0e7805d90b4b430343a803a980eba076085f7181212ed031d90c5242f9434401a8426ece4ce0890076985d706de1cbda2f39131e1376435121a8d0d4a868a068b81a380db806e406fb3764a13422638131e04c8026490b651dae17c649bb260480d4686a5463b2345c0d1c06e406fb0c3fc3e2c1001127c85ea615790ac826ec844902250225c80ba0a8e03b2b0ad50d1006d406db81b881bde0be7604690b010de2868c0370017745e74333918ec863a49b5019d41d5c8b7e451b01b690d140d9784df0dde1be4218a463b41a8526e606888481047c215184dd9302406a1435121a8d0d4a868803450345c0d1d05ee0800893e422481128112e0403202e82a380eca85ea60c290a351bbc86f1434401a300da80db7037101b8017cec171179d0c76431d218a41d5c8a362137a1a201a6c06de0241a2f39147e427f05cb427682180223c088a0442138727d280e0287055f7f8ece824f21c450e0c070c1f3e03b390c641d620dc40def0858a514408600ece45cb3bfc82f5217a580d406de437024f680d10068c037101bc417ce863a462f81d61c99c1001127c8cce423b023b811de0478023c812a00ea2077103be03bfc0f0c0f0f03c501010101e04a10252906f08436866805d3108f8172cdffa0db21e4b6f9105ea431484f685fd00aa6063b217a5179c8dde46efa77290994068803450323c1abe0db70371037381a4e06aa06b301b6817ce85be4f2590618115e0a0f4284227fd09ba89d60613a163827cc17a9199cc1c720e4a37791bbe86f04378a1a200d140d170346035dc0dc40def06ff01aa80d7406da06f301ab80d8c06e005f3a337d182c067c03171072d0bb41e17034001e110a60077a42a0832bc83d2898e02b40179016fc8b960248819256ffca089024eaf05c111e3b9e0bd48ad745cb01244153c37fe504482a7c0ef0c1d9024eb0755086004dd4593a309827cc333d5b969e18464b1e3a824ea24dd473004300242813e85e622fc14773a77e54dec17a10acc1a060c74937e1ddd05ea4667236590d988688068b81b881bde06f005f3ac28c66fc17a917ae0afe20c8106c11b2e86cc43450345c0db406f018e90b7f8667216450b28c1a2063b218e9302a0c4f1be421a200d9206e206f78de8c66fc33391bbc8ddf4378a1a200d14068c036481b881bde0dfe036d01b8019be85be5bd1905c07818162a174c0c8e031302df918ec918c0db50cce42b4019e02f4c16142eec3179406433391b2c86cc43440345c1b7e06f0063b305d819dc2f3a0dbc06dc0372037d86ec82f3a1b6e06e206f7b7648302810f82ca502342eec15980bc81a060d98cd160cfa0c1e46170688068b8343d8fec28de0b348fad684c223c0a8a49fe099ceff20dc486e6434401a380d1ac77e0d8686c5529486c686ef0df210c74bb39128c21be10d1406dc5019058a0b2305ea6064105050ad2063a463b2c6dc6b50a5d65ab2a1a20189e0d96037a893a1183c0c1f81d340e702f4298780dbc8dbe46dfa1a200d140d1706f7837581bdd035a080085ea4667303a9159e411202f4298780dbc8dbe46dfa1a200d140d170687836780da80dae036d01b300b2a0b6e1870103e017ce8cdf5e9522bf80c60058602ca231bd081a860004178b7f820023339176c0bb7066fab2bc47560ba6207c217a518bc0585036f22c9d0b228688057f836780da83a76081b0def46fb21a200d1c06de0352bca782f522e980bd286de46df21a200d140dae037101b680df80b6e05f3a9624a354ece5c99c164516ee197281c605e946dfb0149944c17a9199c8ba605d3850250d100d96037a832f90cbc864505bb819fa0654333964e68cbe43218191466d0337e0aea0760077f83cbc81688a2e1eff230b430885918200217480afa05e9436f236f91b7e868803450345c1a1e0dae036d01b3016dc05be42c8a1651105e0426081b0b962058a2d9c3f250271814207e4449f230dc3c9e861e037121b910d100d17036f01a8c171c05e9602785e889bb21a8d1a2e06e40f2787e4a0371022d26ec97c64350a1a8d0d4a8688068b81a381bbc06e406fb031d961fe3dfe18bc058516af408849ed0c375c9550219174d0202199cc07b066fa37bd0d100dde80ff30dd0bd307e445c70d59527083dfe199cc0744344037780c748cfe186e85e88371037bc0fc88b8e1ab2a94549b55010877261f920bbc06540b830b8e6e0f093f43c08ece9095a04ae04af812c012ce04cc1dc681e680fc8dbd60c5005d4499904cc771b0db70371037bdbb1c31595f3ca4b046eb218b9d90c345c0c860dee197d0ba705d331e182f5228d80f6887bd497c82f9d189e04d9231f3b9209f305e958f205e8a01f9376866fa157825641a850d4686a543440345c0d1c0dde0372037d9f33c2f590c2c061414df04d90627827bd0c70850e0a0d076803c28421d0dbc8dbf4370a1a201a2e068e0687835f81b1c32144c1d0b961feea1279195e0926411305ea462f8287c143c0be7426c81419257227be090a04861d9302e58093a8e1f43813199849f233390ab404e91f1e0ffd10d100d0f035a035b81aee0def1ef1a14707b4886ae468b81b1415ae85520553012b119be84bd03188514835601b0c1bbc3e4213df0a77029d03e590fa2bfe04713a1c081c2c0e1f1ff121170116c3b2605cb049d82392235dfeec24fd7fb684ad05cb2e7582e32e75849fa259911ae048e05cb012751c3e87027a5731f916140b0f821928e16438621c080e0c0e27038882e580802a66b162901275093c8f9643e8a14e47f7807ad4efc843c898ac13d1fb142d986c5cee420a020a361faf01eb57f308a7707cb2fec07eb63f7a63f2045d1614043250b6a0e16470ba1c310e1ab084038101c100e0c0e0f039001c940e820e97039201ca00e220e5e093b8fded335cfcd50b620b66184203f793066b1f9022e8b0a01c2c8e17438621c350e04070403830383c0e40072503a083a5c0e48072803888397824ee3f625fbd8fd687cb4100517ac8ccf42aa815d12f2e84e402728105517ee858c1fb22fcf0090a0a3e052b224d9192c066103300217819ce86830c333d7643169e5f9629099ac0fa2bf141f2d2c2d18fa860cd16ccfcb2127e84f41f9901f457e6a85b105b30c2101fbc9833422e838591c2e870d438101c101c1e0720039283a5c0e480e5e028f049dc7e780966455f812380ae885584b0d0ccf4557815d10ac005000673a18b498b4dbd50b8c3ebf72673f2b45b30faf873d831ab5d090fafdb7acf5e07e2a3f23428083f7d0b64393342e336f5849f23dbd1fbebee242d90ece5156c39ec1d0304dcc690c84ac42e30259dd93c3f791fce3ef242180c1bd0d5886ad435721a200d140d1706af837bc1acc06c51f7c83dbd4e1c8442022281c050e0a87020383038581c6c07230390b2128667226bc7a721e0c44ff82adc66d2337e21928e16470ba1c350e04070407078389c0e320720074b83a7c0e480e5e093b8fb81f5ec2a7c7b087832127e8ccf422e8fb490ad8055805578339d12cc85e0100d88f2118ce0ca772650cce4667a15d12f2e855904d7014000f808a174274818b413de93350673a1ab115ae867c034401544c0c41719b83cee6190a4faec7b7c2ad8f064f4e43e04100517ac89a7026a0135409ac077103cb01e601e7e07a203d281e98103e0bee02fc8fa890b8c079a45b38f5e10ad413765b8006a39f16813387d20853802b5029dc0a7407924793af4ec7a943d691eaaa1c081c3e0e8f024ea9a1df20424fd08dc092705470f9107c9e079d5f3d8f4ec7d0684ad1f308f8dc78f4f8dc1e3cba861f3e03cdd16cc3573767505b5256713764350a1a8d0d4a8688068b81a381bbc06e406fb0f9947c740f1e5f3383cdd7c6c045d09c3a18947c7031da16cc3d372f8d093f42568f9847c723c7a199e88b71f18a2abc15bc05094391a1c910e040704072b81c400e90066543410f738093a8a670ac505b21cf58f91526ec86a14351a1a950d100d17034736fe990a079a851b0f8ec78f42b5d154cf8aa127e8ccf5e9681238f1dc13a5efbcf8dd26ec937345b3879a9e9e879a849fa1c8d5f488702046b9e1a85578c1310e46a2e50e490a8e02670f5c5f13c13640a06137e0c7109271ee88f7387bc23d8544c7815980ad013764350a1a890d4686a4434401a281a2e068c035601ac80d720695035a834581ade06b11f042f5280f24bd49078f22abdec74f7ed147e3d491d92227f80e043d550793a1e4109d210f4027caee48288c1e497ad00f275ed281a850d4486a3434401a281a2e06ac035e034581ade051c7b49040046f7a1be553e28688068b812080d580d16499b0d6e06bbb2138265016d0635694044687a34590d1a8688068b81a381bbc06f90373018e918ecb0ff0f21055902b60f70d08603d3b43cd24dd916ce0b8e0350a1a8d0d100d17068b31df82370f6150ad013764350a1a890d4686a44352a1a200d140d17034601a380d5806b2035c81ad40d780d1606b781ac41bec3d8e1ecf228fc7aa2051c0793af69109d21e42080084f94f480297947d6042474bb093f466721e497648bd490381027f81c4e3d7644b3219d0157e0cdf4793a1e4109d25c3e0c6a3d4a03c92f5241e3cb04c439221c100e8618927af01e6a0d8686c44362a1a200d140d1706878357c1adc0d66035d01ab9ea4c2d9c7a7ad5ce127e8ccf471383a5c4962259a0ad40a77029d01e491e4ebd3b1ea50f5a10ad8f546127e8ccf5eaaa1c081c3e0e4f024ea123812cc8714471721c100e12072a03a7014d5197e0655161c052a849fa389c0e523b2b12cd093f455f8bf8112cc8c960713a943429541215d0c41001135e09ef4f2e013e9081a882f04170f05d0a0a851d427489ff85b3850fd90a410c064121e6a0ab404e9267136e018ed1327429e8ca2d0dcc92e4282f0b67021eb24887f322d9d6d7c1a180caa1996177ca6de3c22333a0c400f5742a30f4787a163d1f1e8e81ed90a341a5872b30a2e1efd0b8e79f33d0b05cb02e384da826c403e4a7e301f3e8f7e42ad078310d868d8e434401a380dc205e94a1805e885cb34d58200a2f595950359f424f212751c4e87144e1ca12400e04070402fa010550e3a071c0210932582651825849f2ef544056121f1dfe0f2310c343c981e74a3c3c0f1404a1025289cc479223b9e79c687a407f3a1fe93c9ea4c179493cdd1e6c83f7d0ff006201e488f5e83d081e650c403c910f193cd543f92eee14982eece79a6bc9169a93ca4066727e304d4a07d147cb22a7c797e3cc4066fa18a4174c0c8f0ee5060e031cc37bd0d1006c30f06215683e042ed80c600ab70f0621b0d0d1006c906cf01b501bfc05951308281c86672f298795c05e84a06bca7866721b79272c068806f7837f856ec337e78d824fa0c520ba63b830cce45c70793d0dc486e4530f21a201a2e0bb6036f01be430ac337e127c8ed703b701288094c273103aaaed246b3eb6de027f2e8c0e1cc1001127cbc8442050112408940896044bbbaf8200217a978d284d0026901dc00f38bc7b0e96bc7882b404dd9776a463e127c8cce528a831d90c74bbb60314818c019be8def434401b780bd285e845d393298200224f926e6143f09ed0f02511dc08ef023c011e41e1e078a03c22ece51bbc8ddf434401a281aee06e206f781ae80db4078145c70f0310acc056802b501005127ebc164efc83b9d782e0778533d09a2d24ee0e1f438821c450e040704038301c041c4e0729072f839b80e30070c039702dbc784609665e13811c5116c04155e1481de93c46885f629b0a5e42748eee85eb211a8766286150b1b0ccf422e01558090a097742ba21744175c0b7e4673a19080ac0c632135e14920bd4a6a50fc601de10ef485264298229790c90061217cf05e942f422e98f0bc4dd8780abc015dfe87fa849faec81095a0967771b32141dff2eff43fc4efd9171cecca127e85b50864aea19095a045c76a10400449f217a917ac8b8e02f4a17a14a2a0ba605d3831d90c7484ac4a04a313c49d084bc034403058183e0d9605fba164515fe040d421104bf076a085b507af2ed243bd884e3610d093f43ae81df00f2a095f1de484dcc26ec3b2745c70945427081efa127c8cce43ec2793d171c06e24372298790d100d17036f01a8c0df2137602f4a2e98174e50160fd41e4f0fe50c7643149d2c963585e8830d018800f62a67c2ba30ece5d9ca37791bbe86880345078dd1acc062905530a0f9cf5b0dc83f8aee4c77400b8e72670b8e128a84e103e2432bc0922049d42e1a6b9870fc34590d1aa4df068b81a39cef42e39abbcce9c200415489e4424f9768484a07407093e49ed04dcc0958b9da03cd02a38768407f203f203f9c40563b4903d6aed981fbe87c049c2215701bbc868806f78edc415ae8a77029d03e595cea1f46199c8ccf454f82a981f2c8cdf4242899e85cea067c1340318c849f217a9199cbb394efba2edc1bbc8ba60344062ed0d920d9e036a037bc1bfc097f02ca8337d0c60068142d52184540e411d50e188706038881279093a84906a550401451b8db783bf2049e424ea5bb1838477980c54104542e90dc1d1bbc8ddf5d548bcf83cd3b29863b2313c18ec863a4314818c018bc8c2e765424fa127e8e27073701ce412cc8b6f763b048e0a693ac7306f076403c101fc5d904247c091cc21a0e1c0e1f0487049e88c6063a83ec013380fc8ec6e098a091e0b850400449f224fd74b48fe703f90ead81fbc8a8e1d50a80ac750c05b507efad4083bf207ad58d5aebe51c3eba56438104dcc287e0e271d78a259974fe04bc048f010350958845402a93ad6824ea9a2c09223a0447cb28e94082c3a156db9093e449fa2f591c4e0e6e039c83a5c12cc84bc048f012750e20ba56438204dcc1d3c04ac45d382f3d0bb41d8c430a02fdd31d206060238a1685d6441001199c87ad58d5a20bc174e0bcf425ca1768176c06a64f2121a200ce8606224eeeafe0bd485e95a430175818ec863a4e440313c87bc2e9c16de0bcf42ed0170d536e9e42465f815b067bc24f96c5c1de61b6e2dc1d0ba4062a0822ae80d179e8dde46efa12800d10068a0a04a36781b4c06fc055301658ec4c3f79151c3a861d3aa24fd082c08b6023aa11c9146e0a3603d6a3dbd6356ba5d5d3f83f7d11ae09664713a1c081c3e049d5345812441f2ca3a5742b093f470b21c310e040706071381c44a21428d81ede87c049c2218c81bbc868806cf01b500b2a77620802893e449fae810093a8e1f4388ae9590e04070609ed04dcc0e020e2703860105512cc9058425e011a80ada04ac54dba1768d6c41001081a923410fd07f207f382a384056e94e1ede8a36022ea4959b6e24f6826e6093e449fa2f594da81f8c07cb21f450a720a9f1d1c82fdd3872065604b3212f0123c04ac424ea2e9c1c3e8bcf438101768ec642f590be805fc1d1701eb5146e121f1b6f077b1093a84e37409040042f52c6ad135e39f65d0aa13b0082c082f05f3ae8100dc4849d4344077910d720642149d05ea466722f9d4616adb10dc5054302ab0938824f41001287e2c6673ed39f6427639f98200a1055610c8703446b82ef8da04100517ac8b17058b125182180c6ad311c1241a44424f926e610454315012b11bbc85d5022b01a205fd293325fd009af0f2e39f497f4026bc4f7c1001208a862a04d782a7c25c28ddf4417131b82e439d88687a34590d1a8688068b81a39c3fc343d1a2c868d43440345c0d1c0dde037c81b9818ecb6e00c7506c349ec06c6979b8dc1c735a93da09b9817a50bd0943f1cd88e6d00fe439b01cdaa1e08146e076403f201e680fe207d807f383f791fbe85461947877e473788b966e0b31f9161f0a8800fa287c0453b0950da1ece621cd9c500128543d3d174cd0f6585c9c86127c8bb71cc084ac9b7b83dbd0f34399b528a84ff418ec863a4777a317c734005e945d3398782f521b7967108688031312b79ccca3cbdc99ce6251d4ee4ce17ac88e6470b21c310e040706039a01cf81c7c1df9027ea6919185c061816bf0a3672df1425687d05e9528c237d90d1c06a51a373480849f2128012ce2c22663d06de4f2d3380836f0377872ec17a663ea336a21930cce463b218e919dce57a63ea336a08648fdf8200217a9726684d00268813480f2a0f3e03d081e901e6cb9361caba13d04e6a04ce0f59b9589258233390cd00cfe120205e88f0c02e59acfc1e315e7e89ef42180159014ee053a03c8a3c990aaa0ccf4267011741e3e9116431901e7121928e16470ba1c350e040704070781c801d2e0724072f0140024ee0a1742ba218b5622414e00a8a09ef0f190b967255093f4667a15b0155e055804b32339d0bc01a160802893f5c860e3e10898044d02270207812bc0eaf45470e471086036d80ec92515063b21894099c0a360238a385d0e1887040383038780e480711050ba12790aaa243a0802893f42098105008f408f60258812c80f100f1703bb22a3871f4049c5c7d81dd16ae61e0a0a34db7a086036d80f0538e01c62a1e800fd20ff707ff03dd90fe88a8e1c75210c06db01fc64a2a38c80c7504ce051b011740fe2b5731ab2a1ec16a0431f51c638fef849fa333d152e054e079703eb81f7c07e203ed21ed5151c2515063b21894146c045d050ba1f610e46b573038103d590e7c1df966e536fb70f705b508eb088f1ead040145eb2e2910af20af603f2a3db9714c851a044781f91099c045d715f0475470ba1c101cce05a342d1218940ba2181218ed25151ab2a31d96a04062503f3216d408eaa3f00b4707ac5ab987e48200a2f596dea89a7026a013541e6e8f1e5c4102a38127e84ce051b01174710889f6438ea1c791c7c8e3f438101c100e0c0e0f071381c900e1807120d26a1425093a84c34821078d5ab9879a82180c6ac111e1e361bbc06f903731451828e1da69c27a24f9199c8ba605d38e1804a308cdf436f21b816a043388067f033fc0d10068c15678343c0d2806a106a781a64702e84ac52f88130908c0e0ca0800893e46f7a37d90d10068e0693034b80dbc06a502f4294f9707e04ac5c0ba1300105e4ca2709a3841702f384102f4a60480dbc8dbe463b21a200d140def036d0e0b44b12900a706a2acf02f4a17a1174e140945b721a201b5e8dde068b897a831d42e98559e17a61b5c2dba0800840d4234220bc083411c208008cce45d3017a5302406de46df236fd18ec863a434401a281a2e0626033a81b880d9006da0366096a10b7a882f0b050cce5be421a201bde380b45d3017a530240dbe463b21a280cea7946700e86f14c0921a31287c17a918ec863a528c236f94808868a03008180170441001127cb6f54477023bc08f00479078781e280808080f0250812940f02877545c70dce5131c04c90265015980ad0056a051b02a386fb085d21b170792d179c86d9436d21a200d140db70371037bc1bbedd92199c8783422e8df210d100def1be0a36f90dc0868a034601b680de20c765bce8df0c66fc33390db20dde1b87a31d9174c067516fd0cce434a0357c0d6806c906cf01b501b6e06e206f3837bc1bfc09fe02ca8dd486f120cdf5bce2de750de08d17034901b30087cb7a31b8a22ed83c6e86814eff08ce82f5218c00c5c0be7563282bf82c8ccdd0777417a96f228d1706eb81bc018ec863a462b242c515fc0600411705ea436601651164e8afe05f3a30984a963bba0bd48cce433402e98179cb7621bb22377d0de0868a068b81aa80d7406da034901ab83b3605be45bf21de115fc064202aa82f9d09bc1ddd1bb60dd783be03b9e0bd4843e42c704be413de88ce030802d5c2eec18e928a2a0320860088f0773adcb91bbe86f043450345c0d5406ba036d01ab83b3605be427d22bf8f67c4ad40ef085551ba4a2e980c860b7e465f249c036d4333919be867c1ba2292f13874333d4d16a67a070fa1c4119ce87020382018b40e4007243cbf37071b8903b9d6e5686de437021a200d1806e206f781bc418ec863a587f8eee8667217a50bd08ba61b87a1a200d280d5f035a037bc13fc1e17128c0337d0c748ddf437921a280d1c0d27034d0116426a008cf0c1a8eee828d01514111ed6aa0bd486d903750377818ec8c564300018045bfc17486c5c17a64e448708438481d003bf25bd21a2e0d1663fb0dde0372037d8a28c2e386db0b5654f7c2c5189fe8b0b9b6c4db7126ec97c64350a1a8d0d4a8688068b81a381bbc06e406fb031d928a230ff05470db8069a88a3704478d6087b3c17a949c2333a1c3eb1f3596336d542180c6ac4c468b8e1abb894b1ab2cdb181ede8b8e1abb8d5950dbc86e0434401a300dc40def0378831d90c74b0ff1ecf359603f903f9c6b580a8e051b36bf9a818c769b1b83f79099c040145eb2333d405636755b44224780920200d1b4c2389d0e2a8716471721c080e0c0e0f038481c380e460746074781c140e44074e1ac20105524ee04210bcba156019ce86540332a198d181c19360802893f5acda2599155e08be0242010550e028705438101c181c6c072303908d444bcbc24fd093a8e1f4388a1c080e0c0e27074b81c300e5c12771b3b815d16cf00966445f24959b28093f849fad960667c24fd199e849e470fa1c410e228702038201c180e020e27039281cc01d2e0718039201ca01cce073c074701c300e5c12770c1983f7d165e35021b248d9510ad80558055789b4cf9ac24fd0ae8b64f04b321310d26c22f812ee85d105d702f3d0bb4790a0802893f45eb224780920049104b321055147c0aaf045f025dd477023cb05d702fdd0c9a06563a6d059802e9077981fbe84ce1b1702f3d0bb4202b6c4705ea466721b790dc08688034601b881bde06f1063b2938431d410056b9c3600024f2387d0e208711438101c100e0c07010390039b80e720724039e01c3016de360a446b8247808e285c2422d02c5c20ac24fd199e85e204b322abc116e1ea1428002ebd19ec4c5a6bf8891e024808035af04100517ac85e2024ea7cd51c3e871042b602b780e0407040380839b80e721d8c4f2121cf01d3c0b6f032b0170917ee8b1703250315c082a8cf7424205d88200a24fd123c04901acda2599155e0484020aa1c050e0a87020383038d80e4607211a888140182641005199e8e27438a21c550e2c8e2e584221c080e080706070781c241c2c0e1f039181ce80e0a0e6f039101d38093a849e45b781240082a883f0210811c50b5c050002e0a14250ca87dda0a8a051a1ad027accf0c417a5302406de463b218e90d1006e206f7b1bd8f598b2e05962049d424f21005127e891e024805bb100e42e386ae635771ab2a1b790dc0b502034401a300dc40def0378831d90c74b0ff1abe21514146ed60a117c045e121d04ce03e283e3863ea07c1486487c29ab903d98099c0a360547357582e906049279c1eb908bad5c209e8d4320fe4b50c0f63354f03d6a2e386aca86de437021a200d1806e206f781bc5a58c17a90bd085e945d302e9c636094094344036580dd40dde063b218e918aca51845eb818040df085914345016a00d94b1960802b1aa5a8589254093a849e5a87ad4884d160491048f012401f2ca3a51a95216d41fbeb537020aa1c05492e8702045f83858238c24fd082c048404b32389d0e040e160238a68f939108ba602a8892ac5e7c1005127e8475482983859082a870202421e1a83702d4080d180fdf4378816d42192b1f9063b2c2101c2e8625133581c101c6e3511048f306b8200ad3ec5eb41005127e96ec69cf31aa45c70c8511a1e8d1659b0a1a201a2e06de4bd530ff0c7506de437021a200d1806e206f781bc4a28c18200842273a0c3434f41399a1eb5171c97c20802893f431001fc81fce0f6f4547028d808ba16ec124a81275093c891e0248010550908042104b32389d0e2c9c3943810383c1c2c07230733039dc0e6410c90597a3b7830d27ef84c7015a00ad413764350a1a8d0d4a8688068b81a380d5206ac035c836581bbc0d160372037d86978861a031d231d961fe348d1e9f34b94a28a4c9d399cd2441ecc07ae47af21ec40b6a34ae539a018e918ecb0ff1e9f0a8e135aad2a94e664dce0bd48f4e422e828d84e6607ad423aa18e918ec8b8e070b21c3121628702038303a5c0e220749093b812790ccc847c0321029390c047ab6264e063a463b2c3fc6916a3eb0f8105ea427d292009ddc247984342a9930441bc5263464ee4e628c3e030e01771185cd0fd1ede87f103f901e080fc80fe703cd01f600ec80a3702a30b0b468e0a72245cb16ec8d2eb44199479df987b7a1fc40fe4078203f203f9c0f3407d803b2028d8687e85460efca1888585a073e473fa1d010e0407060384838580e4607210384014004e44344d0c1983f791fbe9a4d4e441a3e849f224fd0baa1de6025623f7d0978096645578c13136f888d624ab1e190a17b1e583d6a505d8d54333968663431430d04e111bbc868806f78337d0c62cc720b92276d671505c819f38cc780ba40400449f217a9199ca5c909fe818e52708a9a30318818c826fc8cdf430e82ff8187c05fe05ff837bd0df086f946fb21a200d140d170347034980d6406d9036f0347c0d7806ca036e01bd01b5e06e40352817a10ca00b6e0256296540b100b7f44bf023f811fe08af0206a28390a10850e0b228215d67b6043003f881fc80f04076407f381f604e668fde47efa1f451f2c87e403cd3230849f23339189e137e19a02cf650ab8055d066fa37d90d1c06a56599054102a307a982f52ce98679e05e8530f01b7927b48be743440ab819de4cf2c26e6063a59bb18938200217a96778b37645db01a890d46868a068b81a540d6a06e405f3a1838674e1452080085ea46672337d461686f8437d237d90c1a060e034501a300d1c0695035a81b541bfe06d1035281451659e0423119f093e42f52333909403394434401b781bbc05e849c2213000bb80cdf5185a1be10c1c068a035a851482f5233390dc40def06ff0502417ce8cdf42f4298409ed497249c241a20934433390dbc86e0434401a301bde06f119ba0cdf836f236fd0dc08688068b81a301a1e0d3f034c8500197ac24f90bb8cb32145c06310c750723439221c080e080701039f01c784e44adfa585a4e2a145e9816199c8668033e818e918de8a2f18ad057d0b23093e42f5233391a1e8689468b21a200d140d1706cb01b780dd40dde036501a8c0df205e942f4231bd19dc0cdf42ee02ed8095885d5062b22f5c0c022c650b23040042f5215d815dc16466590853802b481590159c053d053f014f014ec33181999a186998e41750bf84ccbd0fac07d8598db32a82370cca80fe2332a05cb2ab492e4850ad3c3213ba031d21a201a4c06b206cb06ba9645a260d4edb093e42502cc992e4863a929f230dc0c3cc8be0bd486de46dfa1b810d100d17034601a840d680d9e036a01b881bfc06cc037481bc40c748639430d017f466028bdf191686218200217a965f684d102690144878fc17a94eda0be7460b01834659ecbbe0800893e53f289fa908e0a7e0095907e407f381fc80f3407d803c101fc40ec8273347cb21f451fbe8a37065782f5965a8a7224380a1c150e108702038301c241d1e074d03a0049dd2a34b10c638e8fde58e0219f0b4b424f965968bb7166484ac82d5298402f7a1656640e326f03f181e6464facb06145c3c7e0aba2b5e0fc80fe703f901e680f3207d803c101fc40ec80fdf594581eb5146e04004667a1518586e142b49fe878640bd0868807ef21a7859aa049a424cac6b111fe08fe0fee23e59081a867c024501f45195e328f0efc8c8c14e4487014382a1c080e0c0e8f03a6849dc19ce8c960cc50740561421c240e109c8a64e4b27c4c3d0cce436f236fd0d100d1706f7837b819be867e0cbd05980d26a22fcc2dcb0dca17c146064e493df037121b910d100d17034f01a8d8d64428432f413d00a301327635504005928a1a850d4486a3434401a281a2e069e06cb01b780d940d16024d21265645a05e9592c09db40b288b27420e810a8206c10010bd4840802f8050bc0b1405bc0b25040042f52c868645a322e426881348647eb247648d05186411255027d3093e42562b35512fc0688024ca953469fc17a1461286de46dfa1a201a2e06b4069f8126908fc093e42562b0c4097a05151e3f0a37588705194f9d32296437040042f5215d815dc164a0bd48cce53b6816510c748c6f451781804586e05e958d622cdc19dc23fe1a7d2c370bd106cc4366a345c0d180dbf035031fe91f5b209828e0a5e91d6a117411ae0500184324c59155e304c431609ce85b3818818d5c37790de086f143440345c0d1806a1069f81b80635817a20c4023eb5a1704fd563684fe8380ab098382c345c6bb4b1453f54385934ba8702039f1df98200224f90bd4881602248112817cea4c311bd05ea47e70421d26422f9e30663f7e127c85d402ea88c2d0bb812b20d580d965a13068d47d704ca0ecfac6a947341b0e3b3eb1aa4361a7bdd1f5c1a201b2cb85a0c0031da08028bd64713a1c550e040706038e81c141cfe2a1c09fd0bd6427f213f5279e84e20279125096289dfa838eaa6cd0e04c0fa199ca5e612eb2337d189c062e5b6d06de437021a200d1806f1031d2975863b417a94a5805e852c89409938d093e827a0bcfd0b8c31a645c70faf8e968c68d171c1fc2609231a045c707f198250c36d0a700a77029d0c4d93bccc63a0802893f43808389c0e322bc7420aa2599085c085e055f938c986f0c5d9892cc6111c3e8710438101c100e4a2ff143941d97849ba1279123c0490138721114610c87014707215580e040e0f072783938ecb4c3e44a8830dd18952c57115ce056e0f0c2389d0e288702038201d081d1e072a05eb218d409220caf0537ab72d0cca8616064b862485eb22fbd1d0cc569171c3f9e09220caf186e22e380fe42089049ba1275090a2ff3464b0293c5fc0bfee127e849106578c4dd0e72873a473b21c080e080709070f83a3c0e28074c072b024dd24ee04850331a2599149e0abf5b8f04912641093e588724f6826e604ac425e0c37861f2254402670c37462520b8e1f2d30eb189302e387ef4c490171c1f46171c07f20248832bc5cea2d4e024ea3f7d1c3e87104e9b22edc0e040704064b02f3d5f86871802e8811700aac048512ef093e587e812b10d4286a34352a1a201a2e068e06ef01b901bec063a463b287750bd49414199d04bc186f0951061f08b8e0ec930dd18758c155171c0fde43e8a3e5908ba04ce051b012445a9c24954d170bd64667a31fc0c800bef07d3a1f355d7c2dcb02488b539345c31780b0a16aa171c1f62171c1f92171c3f7e0800893e42f524f7c60c6305402562c2dc0b9030bc584602f3d0982217a468b834580d3806ae0366036bc1b6c06e4027d213e543148c26027682758081a841e082187c094f0a15780bb82434523db09782f5233393b2a30b11097a19a183b410010bd48bd71242a1a201a1e0d9e02cb0c2890bc6308c14f0a1578612e062e0c750bcf4a04abd090c500d17126621ab809f484f9441b013b4206c17a91bbc86f05110a1a201a2e062e06ff01ab80d02861209f30cce4334033b80cf02d48093d0c768200a403449fc389d60fe8702022d0385823ac10051c4e8715438101c181c2c0705023a2235820ac15780bb8221705f3a88f826a41b8a0908794e09f484f944db01368975c24fd1c2c8e17438101c101c4e07240926096686672bfa0274a84fa4344013641bbc2485031d231d9208a06291185a33fd0acc2e387b7c1a850d4a86880347037781bec063a57aa8c76851b022dc284c2e383cd424f90940096717cd214e014ee053a05c701fc40f34078260710bd64667a1cf81d2e0bf743260ce78200a24fd17acb01742bd02bdc0ec40fae07eb01fb80f9487d04248832bc0b888739439d239d90e04070403848387c1d1e071403a60395812cc9e18093b82afc126e86634527853687f38c0347cb415b83c308714438aa1c100e0c072a03931f3883ec0bfd5192e0c9603f901d900fa2afe00657812445f868702070f81d085fee0937424ea293c0a6c872a438201c0d38742f590c6abf860ec807f203e8a32bd7ee4333d0e020e9717d629c384c668aae0de21d3686cf0596835621ab90d100d170371037bc0de04daa15cebf26127e8ccf455f81580f1dcb72c3a6c2fd4438103a3c0cc685710248afc18200a24fd0e020e2703948b14912cc8abf0247029bd4730beb63c30a690438a218910e080616383f093f56b60ccf8200a74d85b96049d51cc0bec10e040e8f0331a2b7815cc12774c4d81d3514de870602161ef68200a1c04578e842c082b093f471381c9412cc9e18051f024783cbc295a0e468724438101c101c4e0e17569105ea462b22f9d246e1baa27be09270d6c224f90bd48cce42f18bdd10cd00cfe0340018e91bbc8ddf437821bc50d10068a068b81a301b5c13a5035501b681bcc06ae036302db809f48ad742a8012d4171e2f764302818102e047b3c0c9217020bd4a9e15236a92150d100d0f035081b041b6e0def17b1818e90c2004f943572345c0d8abd221bbe86f04378a1a281a2e068c06a701ab80d8c04fa427ca333919be8aa7487905ea466721ab0490a04fa43010bd290cd00cff067f088f92154333948a6337e0dc4145117a20a0305e7c24f9501c333a127c94094260a17a8200217a95e6a84d0026881e500f3c04f856e2ae86855f84c696e702a385d700b965e470401449fa39f91cfe8740438201c180e12071a038a81c2012cc8415455fa01b978ea2e5c1e7e07dd03f401ff574dcbc650faa07dc03f02e45849fa2f59199eadf9453b814e85de88b9e05cf83b580f4007e907fb83ff81f2e87d24657812440b868739439d239d90e04070403848387c1d1e0703073f039585da08ae702b70198d4d0a8a6f464ba0af8200a2f590c6a2ee2426a013581e5c07a203d302fb80bf207924793a32bc09220a6e4394aba84395424fd199eaecf175b215300a9a0ebe07d703e795b8e84910394a1ca90e040704070f81c0c099c270e093b0bd64667a18d40bf40c7f0320019c81dbe05f505f781f355b962ebe1345a9ca90c48a71c0e85071247132383c0e120744074b23a183be83c392c14100517ac8635174da15e815ee07d503f403f580bec05f816fca29dc0a7407ca43e8232bc092205c4439ca1ce90e04070403a103a3c0e9806244d27092717452421d0dbc8dbf437021a201a2e068c037101ab80d9806f1031d21fc10b28ae73164f2e4516fca29dc0a74b9f2199c86ac435721a201a2e0dbf0378017a50bd0a7e618ed2e6c46ef21bc530248688034601b80a13c32bc0922b91a080085ea486a2307c10ac0be7430284f88667218e918ecae60437121b914c3c8688068b833f80dbc06f92b71093e4667296e50ba40cee16f9017a14a30940946fb21a200d1c0d960352842c4095887f203b203e590fa284bc05db832bc092204ce07efab539698424f9199c854904a7033580cda05ea5703a14e80f9c8caf024883ebd4a5805e842ed076310e040e1f1712a37790de08688068b836dc0dc406cc02eea1651164e8585057f0be782f5218e918ecae1646cb21a201b6e06e202eea317817ce8600170a2133808f824de3e942b41216305ea46d7036dc0dc40b6e02eea42c518bc0d9745f3a1a280c0206da16ff1d9f49ef81b0d0d8c85e942f421a200d1805d206db81bc442ea85dd462f063a89ef817a50bd08cce52a18a7855b625026080085ea466721b791b7c8dbf437024f7d272c068803450345c0d180a77029d090111aac0dae06f7834dc0db406ae037882f5c16dc0cdf431d231d90c62060003010180409f08b7f427821008241c24f9094604a45b910ae70f0c25f9c331c2e9d2dcc32bc092214da0d5886ae43440345c1bde0dbf03780a05431d417a91b7e86e0468b81a300d9806f14af705ea527402f9d0c7492b60dc50688067f10b382f5233390be205f2063b818f00c7a063e063f019b819bc0ede03c483c580f4a07e103f681ff81ffe05ec05ef019a419ae2cc1568f2b510172c2d660547024f95ad28a77029d01f311f4cad7f025621a850d4486880345036580dbc0dde036e07c900bd0acf90bbb09670267024fd199e8491065782e9c3e4805e946df21a280db40b7e423e07a35126e8c96070fa1c081c4e0e9713699d8c8f9203f993dea813a09781f2405470b44d14ee053a03e623e9917ac8caf0248813385a9c202b1345a387d3a6c8702064b839b80e720bf745b7818542e249c3908840701500681c081c3e24de0ac62307031d28e3c63b410c03e482cea45cb02a385a3e8d0f5697a1a2014ee053a036f01f311f4c85e845db81fe5195e0491026708225345c24f91a1e8689434401a280dbc06bc02f422edc12fc07f9501603e99195e0491457f2089093b23eb1fcd1f24168ba14e014ee07cc45cb09fa56634b3b05a0e8a8e05cb03f995a1e8d17068b2d0b86df817a1176e210d598f06ae0366013e959da13e6151c0b96167c21a200d720d96036f01ba81bbc05e942f4231d95988a10d4fa50fe6849f2343c0d4204ac56692345c0d5c06cc027d213e51fcca3ef08010430167403f99595e8fae172c0a8e136a01f3159b8868806bb813383f180fa6455b080643e341ae40dbc06ea06ef083400bd2923a18ed093e434f01b789e8c24f90d8a0dbf0378017a50c748c76425c08e3c56bca74c12ceaf16099c81fe14ee26d40f9926d403e62834091d41ec90a8a1df80f922cb7965c278610e2a8706073f9df990159df996318b1a8172c26d403e6228dd64cc387d249ab2a2127c8d0f468b21a201a2e06de0351a3b085eb2387d0e248e264ef221c081c1e0709074b838fc1d2c1277027f213f54a321996243e04fe427ea26b809d02c8b4fc60b2291f4c86b9429c82ad80d100d7714bf2014101587e302dd80fa655bf014e4419e1ef2146e10c956140b0f81c2c9a5d027f213f50e0407bc43e3213a00e022a2007d32156858da07cc454f814e415ae929114bf040149478bd682d4059185cb26c4897e043250b6a8fc6084a1036080084260b151df94311818880e7c8e7f43a021c080e0c0709070b0387c1c6c071d038a81c203c300a3758a122c2080324f408010401449fa2e584cd6049e424ea47dd3bd884210246810b43712273e0ac0339e17acac28161f04c554a1813f60e3a8e3e438101c181c4e070c30610aae19cf06de46dfa1a201a2e0d0f0350a551849f21304097c8c2624fa10020e2a87060382839fc4e447aba0e7c8e7f438101c181c2c07153061093f431a817880f3407e403f881d900f0407f203ec01e641fce2bc615f483f790baa2b4203d6aafcc146e1df9431103dbd0e7c8e7e473fa1d010e040704038301c241c2c0736039a81d140e2a073103840259927140b2e13910af350b6c88d705df0afc4238c4f6857ac17a608028635022d01055383c8b1702b0818d02d84af600f5a8a370efca1cf91cfe8740438101c180e120e16038a81c202714272208648acf87efc13d1505ca03031d4411508ac062a06ef293310d100d0f06cf073942cb41005146c0475423a2116808d4105653e624fe14fcad82570685380200217a9574c85ca15dd2134009a207a315312bb782f523339532cad82080085ea426802698080a040803c6215080f22847d02a8014910d74868a0348834f81b7ca9b2570a2ba202a301e315b74a751080085ea426801344134c05f002a2015040f228f2642a8078fd0d7286ba434401a281aee0de7035681b101b7c09ee456ba2adc2890065002f4a1250298c17a9532c333a0bd48cce55a3229d8532cade208028bd6498aa13f509c009bf251b2b4915a92b6e82f5233390cd00ab705db078494c2005fd385f13ba4a1281b791b7c8dbf434401a281a2e06a106d701b680d240d3f05b72abd86672172856aa86de554681a20289018930371037bc2dc6a96e199c85ca15842a5a820021014081013ba46dfa345c0d240d3f043fa7e883cca9d489c523ad84db840d958e8ac7c56422b40429ea9d4893aa80c83f881f6155a417a9199c85c805d3811f82774942512e481b791b7c8dbf434401a281a2e06a106d701b881bde06da0349034fc16dc145145bf2aaf50bfc053c0ee8a19d556fc1e541e7caba20fc207fe55d105ea466721718560e8a7e14cb010010bd4ab0f461f8a75109a004d1148409ef82002333955008668154ba10140810aa620cd0aa5e0bd48cce5574a13d01fcc079905d3811f82774942512e481b791b7c8dbf434401a281a2e06a106d701b880db40692069f82db84edeaabd42df214f00c0629f555bf0fe654170cce5529a335c0cd02aa703cc8ab310a78ab7e1bfc98420bd485c805d3811f8277486de46df21a200d140dae036d0379816dc276f42df2180c324c1b7916dc86881b5d13ba436f236f91b7e868803450345c1a1e06a106d701b680d240d3f05b706b9c080085c805d3811f84a809e4a42df21064084821fe0fa287ad43cd01f900ec8078203f903f9c2de80caf0b7606e4036fca882080085ea42e5029f8552e84d002688101408102a98461f827bd47a806ae498c85e8953593ba849f23339551a05e842f4a95750d0004b80850a4cac56bc33390dbc8dbf437021a201a2e068c0371037b80de210a1032f219f431d433390b940a7e0c498a9d454b486de434401b881bde10a154b7040042028102054d605e94a2421a200d20069e043f944b836f236fd0d100d17034e81a481a7e048c043f8499861f827bd0d5886ae43440345c1b7e8f8a4bcc337e199c85ca053f0624c0bd2a81142eb137982f52333953d4299602f52333954122a4a44cf2a068200a2f59199caa0b43f20a8a508200eb74b7a01720174e047e09dd228dc195e06de46df26df837200688034504c5509fa8dae06f781b6809e40b6e066fa2fdd16fc84e20647875a8b7601f45195e1b7e03c1017a9199c96f4150caa068200a2f59146e1315427ea13c809e25a82080085ea42680269850fe0a37023f04ee9279e0dbe43c8a1a280a7806ba0a4907ad43cca9eb82f5233390f4205c805d3811f82774a5c9036f236f90d10068a06d701b881bde06da05b70337d16fc8c8e033a8a68c5f3c389c0e527a221bde86f943440345c0d720d6f3027053d53ab093f45eb2333d18fe0640032083b7c1e2e29cc1f4f0cce466fa37bd0df28688068b837780dc813271242831d9472a8c2e0f5a9ae82775291c42b202b3814fc053d14ddaa6e94e2c19911d1e8702071381ca412cc8abf2f85040042f52a69509a204d202f7017c050ee3c7e17ac8c974a6129a842e4821dd4d641b302ca424fd1c4e071902630966838ea38fd0e040e0f074b81d2824ee198a2774840054d0210213ed417a9533285f009dd217214d0417a90c728c1718ed06de437021a200d180d0f034c850013f2c17a9199ca994431e018f93b7c17a9199ca92e42f70a6110dbc8dbe437021a200d14068c06f7851200df806f10c140cdf82f52a5fc312628c813f8063a849f2125852c4297944b784e00a2442f3d52cc063a46ef2377d0de086f2434401a281a2e068e068781a841b6e0d4e034901a680bba9ad44fd505ea42fe817f83b9418e6127c85ea46672a5190c6c05fe14a921a201a5c0dcf06fb811c14fd4896f05e7a51a5498c33391b6e0def0a240337d179e867942eea1bf128c0068a0697a7ea92850a4ed0d100db70371037bc28900bcf42eea515c28c0670a127c8cce46970377808e0a7ea463b225bc0c4c0bcf466fa16a43d721be20bd4879905f3a70bc461686e24371a1b990bac0688034501a380dbc06dc034682f3d28001eb70bbb040042f52a075133c04d0026881348134c0ea703b901e540f4207a303d2010200bdc05f01482a21d813dc86ae468b836fc9dd41e3150f405c80c498a1c0199ca8bb546421b791b7c8dbf437021b854fb4868803450345c0d18068e021801b041b5c06ec06f7851201acc06fc037481a641b1c0b6e066fa981c154e078e456ba146851ba0c76433a9e20830d018d80c4286795417219080c88063203c8a2af90a8409be0296013f90e3a871e438101c100e4a0728051f2720849f217a50bd0a81544b7851210df086880345034b80db808de42d485dd849f218e90c72861a1456817a512de04b802eb017542890a4b0434401ac8282c33390dbc8dbe46dfa1b854fb4868803450345c0d1c043006f3837bc1acc06ba069f81ba41bdc0d8e066fa981c0c428aa7033a81e3915ae8525032ea14680f228ca6429701508137c055502960126109fc847c038ea1c790e040704039281ca0147c951e0aa0055203c8a1e390a349b4a199c866802e428718318814490d68868806e78377941b4a1b910ee27da502f093e46672a13850b405e942f4225bc0d000cfe05db02b5d0d8686c6434401a300d2806b4034c8144808d2237a1b7c86e04370a1a280d18068e06a7035981bac06f106c70981d41ac24f90ac6096e025c012d40bd298120f2521b791b7e86e043440345c0d180694034e835dc0dd2069902462237914bea7dd064f0188431d4333915ae8cff031ca3159114e05d5284906360633219e50a20055a0322023791e4c8791444f81500137c0555027f26f990e3a9e640a01281b27751ad2080106de540521a201a1e50020b9208774ff30cce42f4a17a10bac4fb20b9410a112f3255d825c04fb8a244333919fc17760800893e436f236fd0dc08688068b81a301a1e0d3f034c811c14fd48450025a01035109c24ba127c85e94a25a25bc1a7e8470468b8698853b014f07c7c17f431cc9d810c4007f203cd01f613ae416d046fc9a55387411f80b90126a19dc5026127c88df42382966d12de7926097a046012a0892f8318018c4234c1e793adc24f90dbc8dbf437021a201a2e068c034e834fc0d320470425a1e478200224f90bd4a78442680134409a407940202810204f2e86de46df236fd0dc0868803450345c0d18069d0350835dc0d920de706f7837f81a4e0d66069f81b300d3208df423829ea90940047e3c8f093e4667212b13c7204c004bf81188097a06521184a1628159c059242be811654c0a0506466fa18d8340c24f9199c85e849dd050ad285e068806970237d098004ac435127f710d140cfe034001a540d6a051208d3093e466729d5d129c066d0f27a53290dc486e3437321a200d14068e069701b780db8068d02f4278640bba9f404edd0ba73c4105a935d51e4f437121b914c3c8688068b81b780d4606f902f4a24f9199c93ba27e3088f07ab01ec40f1a0a8e3cb30fce03f82421d2642793e127c94ca4f27a1b890dc686e4437324ed00d10068a068b81a381a5c06de0375037780db806a30346811c1359e273f426002e382f4424f9199c84ac44b78229c179ea59502eea18e50cd0315a111e1e32111e07ad47ab9e4f861f018700c400fe603b181e640f02930217ac8ccf42fd02fd818fe0640078b82a3938f47910200c2e992e3c1554137c14aa0cc88e8f438101c05387412652896097e0959270d43f883f9c0ec807f203f201e680fb007823cb31e4e0803093f5377a1d501dcc0f2e03d001e880f4c0792537da1c081c3e0e8f1349a1d390e120e2e0f0c26f2849fa389c1d2e1e18093b89a111d2c8709071301275093c891e26250bd64667a9b6d0bf40c7f0320019c40ce40edf078b81f350cc88e8f474b21c080e1207010713838983c3099ae0fc80764133f81fc81f2c87f103ec09ac05eb470a8673c100517aca6c81349249dd1a1c0e974d5681c080e3a988a08028bd64747a98dc3a542f5915ce05720f0c2389d0e2a8702038301c741d1e0e7f027f213f50ccaa5190ccd0bd647ab01d580f6207a85352a2b9c3c308e27438aa38b90e040706038483a3c1cfe994e4cf41277132d099bc17ac8e1f0747899ad0ccc871547172325c192c07060384839fcf8dc1c1525c6996a24ee9a120ccca52f4d0b1e184e1ca389d192e070237cf049d424f22478092080361a1c0c960ccd264017ad0ccf4332a19990ca80c9619cf093f4258812c930c422fcb0f499487cb43a5d0e9a874e438101c180e120e1f0382838b9335c99684cca8702071381cf84c400401449fa1275093c8486024294018200a387c0e3a0e8f024ea12790ccc848602940105510bc13f217ac8701438421c080e120e8f03a0095c833342f594c7a8ae61323898cd0e028708438101c241d1e07404c810bd6470fa38990e040709039f03a580cca8666432b1f778200a2f594c642633470fa1c490e040e0f039f038fd31147958200c2f590e028708438101c241c3e071d074781d00093c84fe4271014a017ee86560cc9088f0f5b04fe494784fd871321c252ba41b890dc88688068b81b780d46605e0f1007794e26a387d1c4c8702038481cf92ba417a9182e542a14fe2b5e080085ea426801348080a48ca0c5219e60aa408a60a0b0629292105ea4667297ec0c72862902fe8337d17ce855d2a1505ea4667218d8182e063105f3a337d0bfc0ba60553067992f4893e837121b910d100d17036f06ba90df29462097a04be0f5588df82f52333918ec863a4677018980cea05e945f3a36fd183c0d174b950cce4334018a0303a31da0bd48cce4371037bc4a30936a066fa36fd4808867d068b818001bdc19721bbc942e0de305ea4667294b00bd0942b4344036581bbc05944593a18e915fc0c1f067f230b82f4a60480dbc8dbe46dfa31d90c74868803450345c1b5c06e206f781b200db406cc05b7010010bd48cce48588962417ce862e066fa18a00cea05bd45bf210742c141001127c8450025a01035109c24be127c8cce467f013002eec1a201b2c0dde0593a16510c748c1f057f24e882f5218040c0016f6199e8729074b84bcc29b41005127e847a047b023dc4ade0b964af3059443008c768267024dd1c3e8702039ca57085eb27791192c0c973e3725230f0505ea436f21b810d10068c0371037bc0de20c76431d295850c4c0be7462f8eef86672337d0c623bbe1bde8faa0bd4a3e24344037780dea0c76431d232f90cbc8600060f24e8860f8b27869fa540834f234fd0d100d1706df942b8667237bc2e2a855d19bf09be0a530bf7464b866285c707828667219a11fe41068206c24f927ce4faa127c8cce42f4a17a1174c0ba70a04a1a201a5c0dde0f5b8237d0c7484c04a5d0bf7464b1aad867f07f7025641b791b7e86e043440345c0d1806e2036601bc485dc17a50bd08ba605d3817682812868802e1236580b082c9e0c1470ea199c85e949f685e886ef21bc530248688034602e98174e06e0284d07021c9f04e202790bf78200224f9276824fc09b5237bd0df28df643440345c0d1c0d2e068b01a949d4c1001127c8dde437921a200d1c0d0f035093b5843794bc82f52333918ec863a4c0a818a049d0862e060f8337d42a0798e0bd48cce45f3a8c2d0dc48cfe2f7d1dd90a530c4e031413648200217a91bbc86f043440345c1a1e06e2035701b3047d604f9524602f9d09da0c260206a15f8821c7970206c779c63b418803cd41001127c9aaf0eef211c13c2608a7264706e243440d2e8a0b137682f521f8c20fc941617cf0ccf4380a1c150e040706039181c840e9a05000673a18b450bc1584673c333919be8c5646f7a1a20375424f90dc486e4437321a201a2e068e069301a980d46217a434681304280804ac422c028d808ba249509e904b98380a6928382c387d0e22870203830389c0e180471445f993191c806a186ef21bc10d100d17068781ab80d98904a0bd486ac06ef013e50c2018ea0bd493764be321a850c208e8e199ca43446ef21bc10d100d1706878367842c886ae02ca819b409f4a43b09f30cce43340335848a60c7646ef2377d0de0868803450345c1a1e06a10360836b80dc40def069b835380db406ae09bb013e909f2a18a42b1a2e182f5233390c4c0cef067702f9d0dc486e3437221b990d10068a068b81a380d4c06ac036181b080d46068d027d213e526ec22e015af040042f522f5c136e040d4427878dd15cc17a9199c8c76431d290a917ae23954336833fc0c6087fe199c9e871207a31593b3e062e03752854066fc10010bd48dde437821a201a2e0d0f035081ab80d98107e4e3fa13e5184c04ed11f610438e3fa902427cc2abc4b3417a917cea2210371231d90d108eba080085ea44db81814267210361b7c9e850dc105e94c09036f918ec868a06eb0c56849f2333919dc0678063b21bc53126868c036301b80414c2b5e0b4a9ab41c2f05944593a2158083c10363de41002127c8cce466fa502519fc0680025c049e831d437bc127c8cce42f4a17a147a80cdf51ec144889efa10e91e7c13040cec217a498e0cbe8667233f80cfc063a4997065e820021b7927be8688475f055502a181390294c100517ac8e16470ba1c080e080701039001cf80e480415428002fdd08bc04e60316138782730178808bc062c02c1814350b488558349913b90959043525f506ea18ad05b5022e88e786cb21b310d100d170a24036fc2f4c29dc0a743e3e0d1006ac09f30bd64667a18d418fe064002fa8189033241a201a1e50120802849d441f093782f5218080c4c04fa50b221a20356410010bd48cce467708e1509a007a3027d2337d42a01ab20bd48cce51ae013e50d5886ad435721a200d140d170687834780d420d5f0376037bc1acc0dd606df8337d0bd80bde0200224f946ca040d51b40420909828c460baa233d426c0c56849f25219127c855c04bf812f818cc885742c30fe68200224f90bd48cce43080287c467204fa435621ab50d10068a0350835581abe0d9e036a01bb01bde0d6606eb0319919be85ec119e84209156c04c104bf813c110ac8c52127c85d504b78838c62b424f90bd486021185a8c8046561486420021a850d468688068b81ba81a2c8c8a08008ab60278235591aae8688034501ba80d12040d426c123a8200224f910ac084f1188213044624868806cf01b500dd80c6645ab216642cac1b783e4817a2127c9dee436121a280d44521a0bd4937a199d04994f2405e88200217a91bbc8ddf437821bc50d10068a068b81a301a1e06a1036081b881bde0d4e035701b8009f484f9484381340458e22d1049f217a9199ca2d74f9208b85094a0cdf4ecc88b25110c1c080e080e970396927b8ae981001127c8bcf4260812b13bdc040d420e020d825cc24f90bd085e942608574d0f1280b6127c85ea466721db4094c0cdf4ecc82f9d0c040604453d0cce434001578179ea2be0bd1049d495f0247c20ac8224eea48af1171c1d8e171c07810a43093e849f217a9199ca28042a48158c4528229d46ef21bc10de2a22143440345c0d1805ee035081ab80dc004fa4843818080c08229f434001578d6cc8591174c772a127c8cce463b218e919fe1f0f0f8b08371210e8a1a0800893e42f5233390aec0aee07e7086bc18ec863a467f87c3c3e2c20dc434501be019be8cee05e7a13042eec10010bd48cce50cf219b00cda066810ffa898d208a862a06ef2377d0de086f1434401a281a2e068c06d301ab80d8c04fa456ba13400a0413a542bb02bbc59f410010bd4a24542bb02bb80af00be60203017b4435604fa5124a37791bbe86f1434401a280d1806aa03630137915ae855002910148c28127a5e199c863a467f08680f4943339442e2221031d233f8447c1e9409f50400449f217a909a013df05f3a2f3d0dc486e3437221b990baa068803450345c0d1c06ac06bf81b0c0d5006a30346813e515ae84ac4f0701035109e04290985040042f5237790de08688068b81b880d5c0be7426804fa849f217a9189c0c7646ef2377d0de086f1434401a281a2e068c06cf01b001b4c06ae03630165809f48ad74302826d8167c896e0aa9093e42f5286d443b885ee09ef887891bbc8ddf437821bc50d10068a068b81a301b5c13a5036001b680d5c06c6027d22b5d0c0a09b6030201551097004b533510cce431d233f80c6205e845c707c08200224f90bd48cce50aca818509a004d104d3010200d1004fa434a01a740d420d4f06bb81ab50d5c868a068b837580d3006c5037802b5d18ec863a462b219f419fc063102820154814be04700256211a0122e130a080085ea42bb02bb80bda21ae50d006f0863b286a009f48d5e434701b390a0c868415ae8503062b237590d140d97428306c5468b81b310a0c10010bd48cce50a7885d50cd4217a468b81a700d5c06cc06d7836d80dc804fa427ca267c431485760577214182f52333917ce862604db81814136c0604063b21bc50d1806c6056ba19e0154e048333510cce436281bc015ae8cef18ed05ea46672855c42dc879403cf017b90a9417a927be108710aca85910d1006ac06ef013e90c0431da0bd48cce4371037bc19be9d9f4f13a1b150c040d17035704fa82f5248e1030c17a9199c87d407e7017b419bea06143440def8200217a9199ca13c1097a15d815dc07d407e70850019be8def43440365820861f8e0c5005d4063b27754ed1c10010bd48cce426801e500f3c04fa435621ab90d100d1706f781bc1087417a9199c93df08438845c17ce8c4e063b2789c1bbc8ddf437821a200d140d1706cf037bc1b4c06ae02cb0337d09f485d40302859d866721b890dc88688068b81b0c1bbc06f90ecf8525c63b417a9199c85f102f9031dc0c78063d031f031f80cdc0cde076f01f840fda07fe07ff817b017bc0669066b81fe541a620e6084121a850d448688034501ab01afe06c303690377841b804fa427ca18e915ae9ecd40c320d94f8787c5906a413e90a0a86ae44ffa345c143c06f00c7506ed03568377cf8347bc440c2a0ce0344036dc0bba6b6209780fe645c720cb84d782a7c292c36f90dc09e703d0b1ef503fb282a50d100bd6503203e9909220caf1044882b8126e8ae702b7078611c4e8714438aa1c080e080706074781ca81cfe06634332a29bd181c061617ef0401423e020f841468422414b093e436f08185098217a21a1e06c94121040145eb21055401a07014381a38392dd8870203820383c1ccc072a0727014780b6a12fc053721858984c10010b14040d4593a2bfc1b2e9e1b16ff0bd6470fa802d3a6c87020607039b80e72073e10330bf785eb27bec0feca016430d080ac3bf20fe643d922e38409ca05903fca81901f4c84910657812753a6c8e1f460701c0817ee8e6e039c82c5816de1712156c1fba434401ab00d8606ea06ef013e915ae8c7642818c5685db817a11b7c86e0434501a301bac06f10f7e031d93ce0315a405ea045084121a850d100d96036f037783e9417a208008ba70c09017a50c7486de46df236fd3d008632034401a281a2e0d0f036081b680d5c0abe45bf213e5090009d7081b1fdc100c22e9c84142ad829841005127e873e473fa1d010e04070603848387c0e2a0708024f21275123c04900ffe09668246811b0263413a452fc17a53eea7c6a3f561fff0ff306b9435d21a200d1406a106df04ee48414100525a824fe17ac8e1f471321c080e12073e074b83a5824ee0665497c032b85fbc7e301f4c9ffb1fcd0484082b093e45c707f543fb8108245d3860483eea05e94f9421b791b7c855a034401a281abe06ec0355035980db40dd604ff8319816fc863a431ca1204090004b40310049b862b41a850d448688034501b780db805dd0bd104bc055b07ee90d1006ac036182b5d0b6a07c64fe201ec9146e10154fe1069740f988a9f0f7904e9031004f9849fa38590e18870203830389c0e2213d312cd0400449f2343c1aee06c90298225f8122c05e84206a16281b7e8aff068b81b302c941001127c9f8a45db83f99171c05e8436f236fd0d100d170687835581aee0d9e036a01b300b2a1efc0fc603e990a608a5f425e824580b58840d431902bfc13be86200b290491065792f28fb582f591fcc8b8e02f4a1b791b7c8688034501a840db4108245bf211f00902049e43e6238993e787792192e2fde0ab0339e127c85e9436f236f90d10068a035081b68210484b516fd0ba7084121a850d448688034501ae40d860d96036f01ba81bbc06bc0b7607ce80f788fe645c7017a13e94862003d9228dc243e04fd427407d2d0ac60a9f052f81f31279e3e9a3e902b5e0c7485a8164f0a37090f84c55135c052503e624f3cf95c11f0f94c100108e088df423093b8864b83258f9bc140418ac774e0a3c14da355a07093e37049d470fa1c450e040706074b879090e5c127702ac057487d3215683e3414983e6424f93e469f030f48908285c70fe6856ba1b0d1b1c86880347036dc0dc27bf60c403f9a3c2c2fde0dc29f0f03470363856bc36dd0dba8688034601ab01bbc06ee3e0d06de46dfa1b810d100d17034601bb00d5c06f1027ca18e9143e319a0d4286a2434401a280dbc06dc02ee8bcf82ae07c682e903f99171c7bd20dbc86881a1f0705082b05d202be878942f4c10d4e3dc24f93dba05d205e7a1b791b7c86e1434401a280d1c06a106cf036981b1c108242cb02b5d12dc059e42be8fe687f327ae4127c86a206cf836982104859602ea87b4015ae896e02be859e8f5d86c382002107826f410010d4486a3435221a281a2e068c0376834580da20c6642cb013a8081a841e041b078390baa167a0d100db70bbb068a036e05dd86970377811be85a90c750715438301c141cfe1d6d0efc9a5882002106026e410010dbc86e0434401a301a9e069902612237908485056127e849e470fa1c410e040704071381c6012cc88b712ef05d205e7a78702e041ab91a2e0dbf389104b53d170400427ca10604f7c1244195e77fe1fcc8b8e0f0e85e98f118966836221b190d14068c06eb01bc418ac31da0dbc8dbe437021b850d10068a034601a380d420dd603788363821048c76456ba154862b436fd0dc086e1468b81a300d1c06ae03788363809f48c7642818ad78381072086cb01b780b228b370bd30500142f072849f40937898c04008bdf9376834406a18200a111408845bb6093c849d42430124020ac1a206fbc1b685bf41bd032846b0c2f541114088410560ba4057d0b7d049842f4a4c6469fc24bd09348a7609190446022184158667a3a5c378876320a70054403c8a11f4292425993716339e14ec78c6115c1682199c86d406f78337d0c600bb60b590400449f217a909a209a603ca01e7809588ab602448a5e8ecfa4c9c945c36f93c3616f6195e0abf04930a6f82e4011f827748b7e46df21a2836d4389c4b3417489c744fc049fc610c6674333d1d2c074e35af045208e11e0a199d06d406f7872002d54136009b415520a720a9f15af06de437021a200d180def03789dc28eb6a1c212dd8870903a01df98e9b093784ff05c55262209d60ca504ce24ff103717ad088f0f65093e46ef21bc50d10068c035081b80995426f8820c5bb0eb6c275c09d42afa08028bd64820a13f9081c47e63baa2cfe263e76560a8a1d561c3e8e26438101c241d2e0e962501140411bf048602720295d093c93e80e511da50801076303c09c7489920ddf8267049d831ca18c83e3417a90dbc86e0434401a300dc406f13b510cce46ef2377d0d10068a06f781bf00cf2337e390018e6127c85ea4667217a50dbc8dbe437021a200d14068c0371037bc0db406fc037884c9c0c728630062f070bd17fc05fe0c14016f50b9c337e17ce8c5e0c730a6614ff042302130b578200217a90aec0aef0b3b093e4667215200a922b5e191e05510a4d04ec04eb0abe82ab028f852b417a9391e9d6a4e3a217b80be00b8f0ec3a18803ccc39b80e720b6f0b87067942dc859d849f233390ba40b8e05e7a1885176c0bb706e7a1ba10dd2868803450345c0d420def06d301bf00de004ac466fa18a0154e0639433ca16e4ab641005111c0444082b1ce90e97875983a5a74860800893e42f5233390ac80ace0e9e84c3c39ca90f8429f014e81bbc8ddf434401a281b9c0de706f7835381b4c06fc0e498337d0c5005d405e7a19e5176e0651025627250081a9d4342769ca682f5232380b720be74ab602c3c613c10010bd484d10269074940d6810f41e3f0e1f471321c080e120e97074b049dc331c1a8539ce74b2171c1e66199c86a14352a1a200d1c0dde06fb1c818344037780c7486321e3f0400449f217a9261e1ce5487c237791bbe86f0434401a281a2e06a106a781b501bfc0d4e035501bf00d5c1cf105f3a317839f404ac42ea82f3d176c1c8d431402a9c0cf29c940206a13b413de994346478115826f417a9176e0bcf42ea072350abc1c920340a1848958424f9189c1ced0e2484ac82ea82f3d176c1c7a391b06e24e4421a200c5049a20800893e4e49872350c5005d4063b22f3d1bbc8ddf437821bc5176e068803450345c0d180d1e035081b040dc40dce06f3835381b4c06fc0349035f80d8c04ac4553819e53928040d4e55272ad18bc0b0f0e5d21964184e84ee04ef0abe8e5722778184e852e0a1782e380b72194342cea229c169e044110af0651055f213b8613c72982f5417a915ae8cb70e52832385f3c3178161e05b902d021675114e0b4f0e4b8309d0ca28a7602968215d171c110613bc142f06478a7f822a994385db1c48820021190313816b60bd08bb62f790cce4e440337d21f092b61bdf0cce437121b910d100d1706ef01be40c74863019bf0400427d227bd084a043a081b093e42ea02f3d176e04ac4553946a849f233390c3416360e2d24c9d0c3806e2437221a201a2e06d206fb81be4361e8630031b05ef119be85d405e7a5d682ad894b4459fa25b8b23417a938528630062f018d8388e8cce4850a1b911a2e06f9066fa1750b7dc1005127e847a047b049c85db817485e7c70bd17fc05fe0ab79b3c85eb21c050e109288438101c240e3a0740027ea30bc5fbc2f591c4e8715471721c080e0c07090747839fc0e9c6cfa0bd48be74310a1b890d10373e177e259a0ba40bcf42f4a2ed8176e05c60dce06c3c36821c110f5b072a14df093f439f239f91cfe8702038201c181c2c071a038a86df012cc8492098d0a37381f055a0a2905460e04a1e080fc8079a0ad516f48ad507019366e3e3a0fe2040145eb2333d37d889a7026a83c791e5c1b88427f219500e3a871e471fa1c080e080e0f074b81c900e940ce7493b815600ccc867a0a1507d80dc921f9037c89b370eb30e8f0ccd04fe49f085098df126cdc777c696034ba1b7a4200a17a9199e88bf0dd1a6edd081c09bf027f21c751c7e8702070783a5c0e9412770333219083786868806ef018e50bfa0be7460b05d7d0c94065419cf093e466721a841a9e06c9036a037bc29f684ac466fa6c0812dc6b8a127c893f4dd8018e51bbc868803509ba8849f224fd199c8628066fa37d90d1c06a502562259c12cc8401423516ed8200a6df8251004fe427ea26fc085c1056127c862a031ca37790d1006a106f7812b12cb4045629f71b0f0d9b8f67839f26ab50e040d0e0747866583a721c2471746df04b34100517ac89a7026a03cb80f4007a203d3027dd0a8c071d4cea0e3f89c5022dc238c1001127c85ea466725ef50b8c1b6043440343c0d420def066fa1750179e965a05db853ed0958896e022a86b94081a8be74211030582ede5d7e127c85ea46672373c1bbc063942fe818a017ce8cdf460b018341bec9af7434701768176e06a50d9b812b112ce093f43df01f1012cc938a0bf2a124825020e6e05b796b485a796d6838201c6826342fdd24ee692e199c8def0ab50337d0ba8568e127c85ea466725a1d176c168b0d91a1a200d420d5f035a037bc095889fe0b2d0337d154e0a264d72818385f3c17a9199c86d206ef067a50bfa062805f3a337d0c1c06f8437d21a280d1806b5036a81ac435f089fe05a78a26837121b8d0dc8868803450345c1bbc06a8036501b540d4606f9031ca10010bd48cce43140337d176c14e445e7a58ed0c1a6b422dac6252127c8cce45e7a5a1d0bd09a2a42cc825fc0b549672036aa605066fc1660d6741b7835be17a6284a141727bf07020e7305ea42fe817f80c7286794ceb8ddf82f5233390dd40dde031ca17f4d58c12b1174e2f3e19ce927706538665823085190af1c16b10b5484280b1315e82995093f42f52333d356e1ab0454b815380f7c86320d6081f610c3c0c3717cf06e24344037780c728625022e8285d0e488704070b97778d5981ec10c401fc60e08399e34ba045d2eef0cee18ad1aa634fb1327497294048667a1cf91cfe8702038303a3c0e9a69860bd48620030f030dc17ce86e24371a1b910d10068a068b81b780dd40dde036a81a8c0da006f909bb0165434bc093e449fa33391e9e86320adf218e508cc0c564256233b827141a4d44b3817a50e18896642e301c180e224a42199c8ccf43e0218c834bc07ad4993a1870187c06e2434401b780dd40dde031ca5ee418ac86740677017a50b8c1a4d470b21c310e040706074b81d2424ee0ce7432a06658d26a1c31348c97764383027989edc2f591c4e87154c17a1c080e0c071d073f813f909fa84e021cf045d2d370aaf0bb306560ccb07020383038580e2a64c617ac8e16438621c080e0c073e071f062f45fbc22fc3386861a099381eb50a8c19d609c5068d033a03f7a34161a1a03e0218c82fde0bcf4a4b0175029f692b602f5233390c72968742fe8166417ce9488430601b550dac868a034601be00e00148f19bf098f02b404dd90d4286a24352a1a200d14068e06ef037dc0daa0df60b9d218d8a6b42ed8176e168b0cfc867f50990137642f281a85303a0688031ca1b4818bc52d233c68688036903778cf4c17a9199c863602fe818a017ce8cdf430701be10df4868a034601ad40d6209fe051307c082f525d680c72859d462f02ff85f3c24f9127e86a102562259c12cc84c3023501f010c6417bd42e3107b834506fc8713a4664c9c41c081c1e0e9703a512828200a1174338a842e027ea1c751c7c870203830389c0e1864c6305e177632630a8e33390400449f217a9099408df446f220b8334a19a70a28a31d90c748def437ca31780d100d1705f3a34980db20daf03000180408b2896f025a02db82e0437790d105216127c8cce487c24c7c114e0dde4a5221a200c6052ee0bd48cce4cbd218c018bc0be74cc0a43e1263e0c4e06ef2377d0d10068a0350837bc1b4c06fc09bb0337d0ba80bcf4ab622edc0c06107e455386798cbea37bd0d100dde3211145146ef21a20c92c18e92f8c0dde46efa1bc50d10068a03460343c0d420d5f035a01b241b3c06d406f7835380df806e004ff064ed099c0400449fa33390f8098350513a2899327a8cdf42ac8158c0ab8055a0274016550ba80628083f21f450b30067946578650d113e04550ca1210350e040422038501ca408da84c314df0b760973063502f1038580e6c05b608eb04004c6785ea82f422ed8176e624e0802861a099381eb50a8c04fd4217182f8c1984e281fbe84714c3e06240319418950c6f064950d100dde323d040042f52357c0d6806c906cf01b50c69c64203070093e4c872643c179e85d6025621a890d48868a034601b540da205950b5905da31fd0cce466fa2ed831768688037518c3837c21be90d14068c036a81b440b2a07c04517018c8c4a424f9127e85ea4547062f90c4c0be7460b063a412cc8967025621a890d48868a034601b540da2059505aba1834c5fc24fd08d404c3024ea387d0e040e5f073701ce40b1a0b6f0b85040042f521b8d0dc8868a068b81ad40d9406d5035801b4013fc059503e0228b80c640a2645aba309810ac1626176e18b40c5da1a200dd40dde0c1c017a9317c8c5642fe862f031d462f031cc138027f428b83e0433391b3c06d406f78165419be86300b5918b0437121a200dbc523a080085ea45d302f3d0dbc8dbe4c2aa1a200d140c5e06a781b241b3c06d4037e02f9d0b2a06260647061645ab410a826141ca50e548702038201cb00e9849ee30706156291018ea1bbc981243441448856b04dd90d4286a24351a1a910d4a868803450345c0d18068e06ef01b540dc806d106fb0165428a2983829110cce42e30616d0ad00ad609bb21a850d4486a3435221a950d10068a068b81a300d1c0dcf06ef037dc0daa06e40368837d80b2a14514a4424284264e0630062f0188519be8ba63051184d4c1c1857833ca158ca6c46154174c17a60dbc86e0434401a300de207c045170533831d4333930701842436f21a201b3c06d406f7816540b588bb619bf0cce42f4a17a1176c0bb7066fa37d90d1c06a505d3907e831907c0825622edc2f4418c40aba289e1fbc87f103ec04e28864c10051c4e8715438101c180e3a07052d4305ea431305cc863b4263c099004c90802a1a200d200d96021f05928667237793024868802ea037bc66fc4dd82f4433f82f443138bf341a2837c41474292437790de28688034601a840dc013760bd3180602f4217a50baa05d42ffd05ea436f21b810d10068c037101bc42fe42f9e127c85ea4667250250d100dde0bf902f9d0dc88d17035181be4a02c1878189c31be0baa5026145c06de4b4b21a200aba0d5f035a027f8513c5a70713c187863b41005127e8bd64667a5f0518fe06400320819c40ce40bef0b8705c0c082a84fd4380a1c0d0e0a8702038201c181d1e071c039501c540cc4938a056f011c5116e17c312cd0ad609bb25efc31d4279d124c14da2f600b962e6312b60d4312960bd1169602f4217a5176e5a2e0bd48ad609bb218e50c7486a342fe8345c0dc82f9e0802893f4667a2e5c173c05d0067301da41e7c07dc07e781ff82f2c871d438f21c080e080701039001c90082a845a04df811c50ae005000a13040145eb213f909fa925544df813a009e40c2e030c01f11082a87d24517015680e068704039a816c01fde85b2031905ddd08ba07f44bab018e51bbc868806af81ad0b8b41338238c10051c2c870c438101c180e020e3e2d43040145eb217d009c0101e027f210551c7c8e3f4ba3a11680e0c0e0f030481c300e945a6a17ac925505fba13f923321cfa0dbc0dde05e7a2d3831cc17a90c4a0c4e031405d1c09fc84fd492aa13a009e407c4460b01f49145c055a2e3d0401438ea1c791c7c8702038201c180e02072403860105508b409bf2d3d05ea4667218e50c600c5e066fa5a2c17ce85fe0cf3040145eb2333d2e1c04154380a1c080e3a07460747813f909fa925544df01380185e12884332219c0326c2f9d26fc06e3437221a281a2e06b50358027f8289433391abe06b406f7827f819be86310a25093f4667a1168137e04fe438f25c0d0e080a9702a701c90284c10050e3a8e3e438101c180e020e27038616a48850a1b890d1006de27d70e6e039c82dbc2e0c10050886044603ec01fc41fce0764020aa1c050e0a8708438101c180e120e8f03a681d00b6fc42850b9406e2494b05e985eb2333d25109277032b019500ccc8bf743250ce7849f217a92d2c165a46f7a1be10df286fa46fb21a200d140d17034601a381a5c06a60369037780d2a06b5068b01b900d6206a5031ca12b10bfa062a05f3a27f80c1c16980b21a11943e042f59199e8739039f03a5c0b868bf7493b8195009c00ce7427f219281c7e86664707874a820aa4e2808b411c6270a1056082a84e317ef050d42b8047183810e8f89c504718238a2b9c3334100108c25a3e199c86de437021a200d180def037894988206a51900b3c841908e1093e4667217500baa506e127c85ea45e7a1754095886a1435121a8d0d10068a068b8373c1bbc06d50372018e5214205fd02cc818850c1a16aa0bd4966c4306859950b5494b50d4505ea45f3a18850dc6865a0345037fc340c17a90c1a060c0b1da1a050dac868c0e0105ea436a01b88290e16aa127c8cce45e7a17a5176c0bb705a78337d0c50063946ef2377d0d10068a0350836980df804ac42cea2a9c0b7219e6159c05630a6504004206a233908aa051242cf2158c083a12e6127c85d502cc812b1098016aa0bd48c37030f02f9d0dc486e3437221a200d140d17036f037780daa06f90b12a18c00c6c564e199c863943140337d176c0bcf42cc95ea8200a24f9127e85ea466721fd52b5615de03f9230dc0c3c0be7437121b8d0dc88546034401a281a2e0dde036a81a8c0da006f9031ca1654146e15ea45db02edc19be84ac4677018a412ce05e947bba171808ba088f02670487c08e284fe470b21c31137e0702038301c041c4e0711288305e8458f05aa82002118428c8040d443784708200211c1097284950417844082f521b790dc08688034601b880de2063942fe82f9d186e1fca199c8ba619bf05ea4adb01fc9186e061e05f3a1b890dc686e4434401a281a2e06de06ef01b540da006f902ca856ac199c863945aba16b1163c0bb602f4a33b866fc56a90dbc86e0434401a300da806e206f781bc42b5614d60c7306320f8b155b462f018c00c6c15930ac281748199c8bcf45db82d38167e86d246d32369d0d10068a034601a841bde06e8037f0523466fc17a9199c861e05f3a1b890dc88688068b81b480df20cdf42ea017a5163e55b2127c8cce4aba21b890dc88688068b81b481b9e0df7037c8337d0ba80bcf42f4a52d112dc51a60bd48be745ff017f82ad48688036901748179e8b4e0b3b093e466721a841bde0cdf42ea02f3d176e0b4e02562167512dc0da7433ca1a3037f424f90bd48cce4a92a5291292c896e022b025bc176c1543066fa18a00c728dde46efa1a200d1406e2037e019e50bfc0be7461b953886f7a1be10df2868803450345c1bbc06d50372018e5166c52220bd48628031ca37791bbe86f0434401a281a2e0d5f035a01b880df806e904ff042840cf285fe0a7e8621849f217a9199c94fb4344037780c7285fd0315018a02a120cdf45db02f3d0baa059902d621b550dac868a034601a880dc60700025622f9d0abc060c0d0305ea437c21be50df4868a068b81a300d6a06e4035882f9d13fc060e051307c5849f233390d420d4f036481b500dc40def0a6b018e51bbe868a06a70369829c80cdf42ea02f3d0bd285a045db812b1154e4c4e0800893e42f522ed80bd08bcf42d6a2c780baa060d0256215780984842a0b1305ea4667217f40c500be7466fa1834176c16b61b3c06d4037101654a44410010bd48c37030f02f9d0dc486e6434401a381a5c068d046f2237d105c0866081b06a106f7812b119be8bb702ea0bcf834506d5849f217a9199c8bb705a7012b10d4686a5468b81a380dc80df605f3a337d17fc05d40b3b093e466725259176c0bb7025621a850d4a86880347037781bec063943140cdf85e7a16700b34063942d62510c6ef42a9828341578340c2e985e7c24f9095894480553851a42f4c516c2f5418345f3c2e9c25641001127c85ea46672343c0d420d9e036a037bc081a85950a28a109816ac8ddf45aba2ed8176e068a062f0512019be84ac437e02f9d154e06260647067982f5218d80cf28cb602ff06218200224f908c2046227950cce4318016a419be85d6179f0b57431ca18340bfa2f9e1a5c869a434401a381bde06f202f5233390c748c76462f018c0a09424f90bd284b60935093e466721a841bde138b095906880da912b8093b10fa082b14044687a34590d1a8688068b81a381bbc06f90373136a82002343c1bde040d49b52108ca0842e9ca1441720a11c1a200d1806e002e404ee8284e17a6174c5026174c14090bd105c827fb047e0973093e466724ee80bd285e845d302edc176c04ac466fa1a950d1c37da2564100220121b92105c103618be063105f3a189866fc23790de4868e0d3506a545db01a381bec337e127c8cce4350837bc276c12b2080084320437040d887c84158200210d808621036127c8cce4687a34590d100d17036f01a8c0df213ba02f4a17a1276e12b2132c04cc12cd0cff15af0ba6067f0cdf85c785e98256211f824d41c10388410010b90049a424ca23f8091010360e4887040e3d06de434401b88264e4f1e1c7c13f60dbc86e0434401a300dc40def0378936a8242849e823e049e824ca25f82f44100509fc84fd4270813c420ac12b108a01036174e12e60bd48dbf43702345c0d1806ae0378813e509f48c76431d218400c042f9e0b900ba70bd30451081b0ba602ee0cdf834d13a98200224f90dc486e4437321a201a2e068e069701a8c0d1a08df423821144114c4c8e080085ea468781b881bde136a43782345c0d5c04fa427ca136009b2040d42768be7836f21b810d10068c0371037bc0de2132726d505c80bd30b670fe50bbe098d05d619bf093f44cb813344b34143115be285a137e13fa18ec863a4627818a49bf41a201a5c11c20bd48cce462f818c417ce8cdf43722345c37cc24f9131e04c8095906a14351a1a950d100d170347037780dc80df602f52333918ec863a4627818a417ce862e19bf0be7462f05dd820024d510d100d0f09a7a1035189e0435063b213e90de08d170d5d040049a105ea834401ab027d410f0238410010bd48d0f03710103517ce8435027682c3809f28d5e434701b38841c1ab01bbc04fa44f7a31d90c74843503080313c973c2158821c2a7c135e0ad74361a1b150d100d17037101ab8264e27be26381bc2145c1f16264e92370d870bcf45db84ac822c88de82f52187095fc279c27e41a286d3412b108c01036252c1b8a195e17120dbc92950dc1055612ef0d171bdd12670a11068c0dc10d171b7f09ef421284fa85578a17851b84fe837005e882dd04b982428966827484b4852f4343d0d1a86880347037780dcc43e2127e8bd64382a1c210e0c0709038a81d0012cc8bf744bb01818181e16960802900f127f0d0f081b09d6222f0ccf493b819990cca864a032a8ce7824ea387d1c4c8702038483a5c1d2c4a0a080085ea42760275c17ce840d437321a38346c1c180e9a49de080085ea4206a343d0d1a8688034701a400d5806e6043f02f9d09b213ea090a0486201b040042f5235dd0d7886bd434401a281a2e06ac037181a580d6c10f40288a1449119e8423062f813e5187c2f9e127e849d424f212380908259a24ce1ab6123c259a0dc42f9e0d10377a171e49ce16dc16fa08ba11d610ce0438081b12a804f7a1ab10d5c8688068b81b880de043e20800929f087c21b890dcc8688034701ab00d1a4a6208008dde437821a201a2e0d0f035701035083013e60d101b7a0d10068c037101bc487c44554361c247824ec138809c20bf744f304158363231d90d181bc60e028705438101c181d1e074d093b86658894849d893b866687d7a2d9c937c10d00872103624ee15d20de28ad7434606c68667a343893a4498836e41a18673c19180a4c9236197d068a0ded0b96245f04dd0a0b11170925a49990d100c4f06ef0c7683450d6682f52498517ce86b5434506e382f52445c21e80be7420021b890dc686880345036580d2a06b523f1040145eb226fc09c0041545fba1c210e121d020e041cfa155e1436080085ea468781b88081a923b05f3a313c18ec918f4378218141a2e06cc02c8a10982ca413b888bc174862b4345c36642f9d0d101b8a0dec868a0d750d0f434406908282a14190c5422be0bd49203430d030dc0c3c0be7437121b8d0d10068a035901a540d6a06bc090f013f521fc47ae09d012194211043d8119e429223d611f7027f226b80f7a840045eb228b821e8051142892233d0c6c084e028301ed109c009be05fba1f2109e411c60f9d0bd648af0462c0f688a2f08ed847ac09fc89f6430b047dc80b445bc288c1005127e873e473fa1d010e0407060384838581c3e0715038411df8200a24fd0e3a8e3e471fa1c080e0c0e0f03808389c0e180712020aa1275093c883f22c1040142f522f59135c118f4627818a80fb2919808d8213a023840bf742718105520a685b507db2471417ce91170f7b053914bd06e3434501ad487ac10010bd48c1605f3a1ef50dc486e3434401a281a4c06b2034a81ad40a0a8511487a022bd0804233e080085ea45eb2468017ee8c1605f3a1b890d100d26035901415115e8402041702e388734100517ac84e303040105509fa87014381071d8200a1cf90e80870203848387c0e10049e421084158283231d91acc868a1bbf040145eb2427822d8117044df81380137c041545fba1f210e028702070f81275093c890f023e0457d09d004f203e7214e414bc908a46bba1a2035cc40e05eb4233d08500423164f0401449fa1cf91cfe8740438101c180e120e16070f81c540e104246090842320c4413f6084410fe08ac843ec217445520e18870603888124024ec1a206bbc17a908e88471444f84448224a09f644d7044f80f68850546b321a281bbe0c76431d24114189e07d945f3a16d418bc3eda0800845d04df01f650f90912846ef2377d0de28688034501a301a1e06ba037001035171c05d20241017a50ad4422a0e04387e0bd48c764866063a8200a17a917ac84e8042f02798093a87bd470fa1c080e7c0bf742fe02f9d18be063a4289237790d101ad2080086e2437221b990d100d17034701b481bbc06d00346818e9081a90ff07db216580b6a07d942bf10a2831907bd838ea40d50e04389e145c1ef6093a848d12cd10ac0bd50c5e17cf04e803dea28b80c64144a09fa8421042f041586cb01ba81bbc05944858815f415fc0c5618df09e617ef0400437121b990d10068e0359036580dd40dde03468165118ec840d420f015f80b00083702828c568200217a90b288b2748640307c081a858017cf07bd46270317c5f3c16d480ac17a91a1e868d434401a381b2c0dde037302c9d0c748c76460f818045f3c42c431d42358216487bd47db21ad10c64068806ef063a845f90a882f521651164e8afe060f8be7831d231d918bc0c4e17cf08d603dea3ed90c64289e0f7a8a2e0a2305d20b3d05ea461b018745f3c1005127e871d471f238fd0e040706070781c041c4e070c0389040d4093a849e420aa121008b409664261847184d7026f80a481f22127c8cce42e6017345e7c2e38593c24f9199c866e066f04ac849f21fc01f5e12b20802893f45eb21788093a8e1f4388a1c491c4c870203830383c0e120701039c81cf40e7c070c071f83a58082a84fe427ea108009c604754238a2fdd185e061802e2a1995098a0b5e034305e1849fa11d508e8845c023509668380a1c150e040706070b0387c0e2a049d424f224fd08ea8474425d0130c4b342d980c5431da16ce0620164d040145eb2409d0e040701071381cf8082a9035027f2188c0c442fde0802893f471f238fd0e0c0e0f038601c48093a849e42168123408e284ba12cd0401470f81c74093a84fe44fb2188810bc041545eb21c050e108702038481c740e8004fe43118bf78200a24fd08e88475446b0235c116c045c020aa25990e0a87060e2b0d170d47093e43da01ee825641001127c8d0f0350810351f9c12b2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16734 20829 == neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16734 20829 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 86, 97, 106, 113, 128, 145, 153, 174, 193, 200, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b64 b72 b76 b87 b96 b100 b106 b107 b124
