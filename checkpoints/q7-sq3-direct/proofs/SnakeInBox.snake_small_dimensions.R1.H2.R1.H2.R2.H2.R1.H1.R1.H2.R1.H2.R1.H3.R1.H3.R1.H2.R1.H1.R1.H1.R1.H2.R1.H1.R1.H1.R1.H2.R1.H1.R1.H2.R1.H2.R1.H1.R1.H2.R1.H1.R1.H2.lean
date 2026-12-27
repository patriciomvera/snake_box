import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 125736550106432867944038544))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 97318121824393))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135801968418983)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719513) (leaf 136902151184567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013))) (.fork (leaf 57730333745223) (.fork (leaf 57730333810761) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306960662733)))) (.fork (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250453817950360633488) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 46734814781461)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317923927)))) (.fork (.fork (leaf 48934106488855) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103972048137830297584173080) (leaf 136904298930391))) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123709890961569)) (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 151729562420147570182111414))) (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8389615731) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8255332459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4276537))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4342095) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4260199) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4211063) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505993) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4489633) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895)))))) (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 117661971955796) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 37716295688) (leaf 37850546188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37984780302) (leaf 38521847846)) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195))))) (.fork (.fork (.fork (leaf 42283655735) (leaf 5227125)) (.fork (leaf 5243511) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5390985) (.fork (leaf 5407371) (leaf 5472915))) (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 5554845)))))) (.fork (.fork (.fork (.fork (leaf 45639508545) (leaf 45773742657)) (.fork (leaf 46310679107) (.fork (leaf 46444913219) (leaf 5669547)))) (.fork (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 5817021))) (.fork (leaf 5833407) (.fork (leaf 48458424905) (leaf 48592659017))))) (.fork (.fork (.fork (leaf 49263829579) (leaf 5939787)) (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6431319) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x53fa3ffcc51084ae072f03a5c1dde0f0743c301e2701ac120114fe8fff313ea2298090c0e57074b01d790ec00ec7c06b0480453fa31dd1ffe61e442920292c0a4c0a4e039a039ac1d4c077907a503d2c1eb607ae47af81ec01ecc0f670483831ecc3d20f4f4331013d814fee22345fb82fe82ab88a4606a52353d198e06690336019c00d3806a20357019a0c474854a02a602a780958095a0841a4af80ed28d9f4368a36994e784db306b7835d81af60f5643d621b701c7e07140393187fe87ac100114fe858930f698899876cc0a9444f228e80f2c8626311622d7c2c163d5a9ef2d68b6a2ea13e0985e0c562b75076945b395146b45c1344148c044c02c4829fdc3f4854a02a602a7809581083495f01da51b3e86d146d329cf01ade0d7606bd83d590db80e3f038a01c9816ae4db303d62580d1a4e8d2b46638333c198c0ce62057228dc14740f3b43cb373559a4429fdc3da386645ad82d7c16ce160343b4a349d198e0cc61b0221515b23416a0ad16cef145ab5451856d016c80cc40a462755da40853fb82610b5061df439760828200a120514fe8fff30d8a2078086c0490073781d051d0e07440747169c10b64073a703602fdc0bf4155c46a52352d0d4c8d4f45b382d6c16be0cc70665019980cd20e5a439f239e90ce00676069381a700d5c0cd7033c033d81a7c0cea033418274b3b43ffcc3528e56075583af90ec2076402d95c77853fb86990fb180a614fe8fff30d021ef11efc07c2c06b0a7f47ff9828cc3348c37301a87dc87ff983941f6c0fba03a003d781eee0fff0268983bc1f168a4630c5227a809f056940f250a7f47ff816b80b6205b407d3a3e7d1dbe844c04f7971f18c6e614e42a8015280a985c1d442f8a0c11adc86b846b781ae40db80d9606eb11930c2da61210f250a7f47ff813a4c2b807a1451b91dd0b5e621ec4338219c5198e0cca067f0357c0d0209b6c2b309970b3597372d76c29fd1ffe07a1446d96314c2a485409d130a7f463bb738db9d773be1ffe6125442f8a0c11adc86b8435d235bc0d720d76036e01b880de406c406e5037580da206e007250a388c24c079269962120514fe8fff051d028dc1e6c87a1641a829d8132e09b702a8a13c1135c8896450382519385d848853fc29fdc1ec611f427496e41150d6ede09028a7f431e23ffc0f24b2a846bb01b440dc00de707251841914740a37079b21e854ee80a7604db815450a6005310248a325d0c651df2c2060551452b4775831e23ffc14d40a76053d81e85192e88db2c6283cd9b9dec7b403144c10947136c741c94daa806bb13610789d6e4214fe8fff056d02918c1ce4fe403c9227af073427a8c0bd71f214fee03f053fb80d814fee0de47b56035853fa2d9cc14c8ada033102d6c16be60cf077301dc0bd14e06c04f5027ac148d557214fe85ce463ba1344148c60c245ff018041f7605d002e91776d13d7778a14fee0b1305b97695b54c89ea04f5855719fc807904b3b0f1f853fa1f591f4c96760aae027bee3e429fd173c863c42a217a29b8f88c3e061f818840facbed11f4d13212f45216c83e443ffc0bfc0e8607bd81f78c1343edeadd60541051d5da0a72c016c87c7429fd173ce03d3043a2ee8177605fe03a201d881ef607de301501dc513de4e5807c736da2dc5c29fdc1088f06c0530a7f704023bdc0f1580960802e076420883aac0ec207643015139601d5edb0cb4810fff302c83ed80fb80fba03a083d781eee07bc3015606bb0138a7f853fa3ffc13de5c7c7031a2fe8b48adb221f170fff302f169151f16e02ab6450ada02c4856ec780e84f89bad0a7f7025980fc14fe8b9e701f21778186e0fbb04f7939600f90da4770155b63853fa39bc1d0e0e8e07479810113de08ee30209707839d41626fbdd80d072d41f0301ac4c86f45429fd1ffe0436072b01cb80e808e8603a3027bef45429fd1ffe602a473783aac1dee07ba07bba3dec0f8180a2148d809213df7e4213df77c613dc0bfab8f904f6bffb0a7f427b0173918ee8fff2ffe9805cc02c85fe05ff018041d0e0761bff707d8bf210fff3009b804075f43ffcc01e8fb743315ffc831e23ffcbff886620330032f81f74074107af01ef0192e8e4a46bb01ae8bb4a0fff2d22aa0c07c5c3c3ab71c1622ffac1ec40f7c0fbb02e801748bbc43eda173c863c47ff97e490bb80bba02ff018100c940c9603a201d880bb20bb7032303eddbfc64dd81f1d0a7f456d17f2514760a3707a32fc00bf5447a25418235b90d708d6f035c838781c7e0dca070d02e690c7486340240a2e39ad28094b19d88f279f8017ea88f44a830442f821981adc86b8435d235bc0d720d7606f581be81c3c0e3f037c02e6d17348c76431d37ebd168c2bdc02ba22ca82b143ea9bf265fa243e8a16a9950c1005153c572b46bb01ae81b760df7141838d9a3d12a0c14ac6a830442f835b90d708d6f035c81be81c3c06f805cdb7e4ca6561f4616554c02bf20044cbf170fff073f83aec1f5c87dabd150fff2fc2a1ce00eac07bc43e15e1487ff97df51d1e0eca07dd83ee99bb05b120f915f706fbd5f71a9f45e1482e7231dd17fc0601074381d840f6205d002e95ddf9d6cdc7c87ff97d38bece5f692ef883ed8b4903e2e1d0e5a480e750a7f451d828e8146e5f606f0a23a1efad43ffc0e820f5e2d22a1e8590363e2e080284816f0a210e810ec073a4733a1cc9b480b0bc46bb0372ea50c100509028a7f47ff81158115c08af022c0246c091c0ebe43b08245c1d5edc7c576496901be568a3b051d028dcbd1e8e9e43a8235d8b2bc5e812d61036181bce0700072501ca0bd788a9e90355b37178d83a6db584595e03a821d65a0605f05075b37c7ca43f20fe090085ce42d51487cbdf68cc646672331c199e066c034901a701a6e044e444f22c68110e088f021e0d118121ed51a445b812500c445197164f277b02dd01570165e87054383235bc0d720e47039059c482002120114fe875c6f7337ba81d6c88bb023ca11b011ac040a4487a41e50a58066c6cad3d8282dd0157083aa915d165f0fff2f70816b10d40b6b20d430480453fb7b6808f288ba045b86828b7d4100109008a7f463ba11b011ac047802052243d20f2887a03362336919b68cde4663833280ccc0669033d01a101a2c0d5e06af833b80d540d5b04fb0dcb02f105c3a14fe97870b5381620bd4e8a3a051b97a3d1d3c875046bb17a04b5840d860380039280e50481a6af92152413569986b66e0e9b6d6101d41bd368d762f4e01d656572c57d2840875cae110759838a01c8423329362674e01d7111b65e914b40216aa2bc5487ca1eb15e214fe8a3a051b83a7961781d42bcf68e7e075d01e080f740f7607d781f649cb1707e173c8e1e4388235bc1aec0e2661750400453fb799508120e5b03a501de01dec078503c416c6c0ef8db210765a29180cc405b22d9536901146e283059c50776853fa173918eede1442eb018701874061e063f81d141d8c07b403e082e980c7c5e1507c7a1988bc460772425602d9c148e521842a482a5c161e4f6603e93789965f604f803ca34ec9a7c08d6e435d235e967140d6f06bb035ec1e8e8e3f0725038ac14d6063a681781e710a340a570bab210010cd88cda466383328198c0d160344028797c1859e665f604f80b4a53b2847701344148c5e164587178657ee00ac727f20feb43ca43ead16b6521b8ad3044caafd05b2af3904006ef8a20381cd40e6e03a1171f1bbe407396efb819880b645a40453fa2918b634086a1418302980e78872c59c5039ed23248e6642d50336d146e08dba32d0b0e0331016c8b4208a46a4f30b0f76bb05ce463bb776917540bfe030083afc0f6207be02e801748bbc407706eef96c843e35777c0f8c85b2afb10ada053fa162487205748a3875dd443a901e981e9c4e582d9607a8aeac22b68baf85dc5261ca15481dac84ac05230198816ce56e4290c302fc2ef74faa080085ce4477176950aa40aa605538155015545cb745fd01988148c5db142d402b7816ac5a1143dcb486e617c5dec0ae08d2a43330336c113c843e0b1322cd816b6521b2276da11ae3e255711a948cc703365d7e8587810010900dd89023d37644117408b7026401029121e856602b822129163e583e08008480423d222e8116e040a4487a11249934100111de08da0a6fa10290ab2087e02b82dcb016740626164d05891d0043b6820021201081008a7022a03aa8b8f8955c45fd019881a948d4b43532331c199406660523019c00d320d2f2eb037584af908b0e023d33df1a437507a0b5011ea0e90b2e8025615f21a4308b0e22ae013e1df4575591d556bfebaa685522d5987b6ae62373181ed6588642d404d9111dc0a46053fa1344b9ea855002a501530153c095a02e50420d12ae04a902e484af81b3e86d04368a36998c6e0d6f035c835d81af606c106c7837ac1c7e0dd606e701c500e4c26a705ad83e1d0f88dd1042a001504b5e647742e8e229ac1e7eb3486e65087b1b59a1e620f1cb2a864d983cfd43d886704338a331c19940cfe06af81a06ca8429fdb9f80f3f44fd028dc11b65cea03c735c6c655087985f9581429a47032c80db4818a0088405612d8a8f86853facd21b99449b303cc21e391475739a0cc40b5b05af81f111f0edce1a65921ec59bea19c1a43227da0c5c492ab5e647742d6305cbae7256bcc8ee96b26b68f02ba14fec774151d0a7f451d028dc0f30dcdb1e7f336e135d0481431e21130ad28078e4b074cd685cf218f17eac5cca429e0325d0c500c6f428a0319c25dc26ba173cbf4f6d3da1339fa8d692d0b656d7a080085ce6e3e22a98154e055407b5a19880b645a4042c402918af24a0c61ed686622e52a16a016b60b5f05b381ee10b12456e4b1321a511a548cca0333034e819b62828113d044c02c4972781dac84ac0523957a290c415c51a4e8694469526785198e0cca03330339c1abe0d3a066d81a400d581329022722279186c8480463bb71f5a88e8622141781838111e0a4614242243da728864e049309cf2ca7d70a5797d709cb8ec88a6072b03a5ee1453960757c3ffcb8c08e5b03a501de01dec07820783a1e180f125b1b03be216c8b4808a7f4331021a81d968a46141836ca9671525aab8ba8e8603b0460187ff971640e80075e8c035c4f473f03ae81eec07da2e28216a0b54c8adab83f4e58b12f04004240370a9114e0454024281d481d540ec70331171050b5005b22d3a8eaeae1d03ab93538521a03a421620a31f5f6615b405892e17370c111dc352d45ab950550eb48a9b7e550748425653fdae1581d21148f681ea31f684a817370a2b63e29fe8d3315e608028481440f012401cbd6ac66572c57d02d5075cad7a8f8aadb7db7a87ff969010b505c154292039a80ea45b2c1ebd0fff2e09216c83af43ffcb81e85b20f5d0a7f47ff816c80e800f77076fb6e38b79007a1451b96ff41e6c8fff02d716ae9b6168fa76d6358c5acab16aa08af2db9063da0caa11aec06e006e581ca8b7da8e2646b781b7009b4c0ab09b30b9e431e365650db88dba46b781ae41adc06e60374827e8b7965bd9425e025f8136e0bbf4278a184017d4cb3209028b9e431e214210a12892b2c73018a00c540491464ba2efd0944061019750b9e44cd09c963f0429fd1ffe457146bb01b441b5c0dcb072501ca066a45bb44543028e81e6c85ae2ddb01e490b111e82132e5ae8b3fd0fff2dd6b15e50b5c5b9044cb96ba07cbc100509028b9e431e315e50b5c5b9044cb813650db88d6f036501b980dd40e26027e01459a33a0a2b463388790192ec64c425082efd0850095b596521258e0e43ffcb6ba1e4a14fe85452806daba87ff96e20b7036dfe0c788fff064781d181d8e0f672dbd0fba87dba2d9ad9456ded1cfc0eba07addb2582da5a40adba22d98b6c45b672d2021eeadafc3b981dae0ed6072d01d26d25cc9fcb6185b632db416da4b5676c8a10d43b5a10d41dc609028490072d22d9ad20421a877341ce00eac07c2b64f07dab64b57b61edd0fff2dac21ce00eac5b0a0f790fff2d9c83ee80e820ebe07bb83eb88c6e5aba4523169210b5005ae07d3b1dd0b5e621ec43382331c19de0d5f0240229fd18eec76e05472296c0a5c090f43212235d2c756cd91d5645f8ad290b9e431e36cbd187c0c3f032403a3ed7e56cad1cfe07bab5eb07a6b4970a46056d016cad244fc023d155f5516cc3b5e1ffe0ebb2d250fae87ffd25285b3021aad204146414775f22153e457651c50ada985d05b12d122a0c10d74d228a4110c2606ff038bd973c2e790cc405b22d59a1778b5f064b210d41d2681736c260f856bda1ffe4579445303a580ea40eaa075d01d790ec00ec70757216c8af6c1d62148c066202d9031bdb480c58e1c7f05b2afab0fff2d258fae8673a33a9198e066603380332e0574a0c1b5a88d77427e21af06e7c2e790c78c7b4026ca1b711b748d6f035c81b280dd40e26038b16ac0177e897e031502ae80bd88c6f43041356842f8a0c10d7086b906cb037588c9828ae14fedac942a0014e2d4ac120114fedac3151d0a7f446d829aed45c62e6d45c9c2d0dd48dd646b781ae41c7e0e270392338187ff96acc0f780fae07cfa29180b6369220b6457d5b12f0744b4e1063c4b35a319c8c988c6f4c17a18a00c20325e1c94d9541c970a7f6d4e81ed81f1c0f8a077d01ce409ec5a99b10d0a7f44f78162471d2e09226c8da9605af8f87a806c579863ba19c10ce28cc706650339c0d080d5f03440a0e4c52429fd18ee8a3a045d8cda8151c88f6452d014b00ce08cc706af8190909008ce70677c7a18200a1ae80e28334842092266dfa6c1001090088a7022a131cd9744100509028a7f47ff8207c08200436048f8395c1cd60741474383a381d1e5a5442d41695516b60b5f05b3827bc0b12073e473d239692fb6132969a305b20e750a7f427b016201ceed3e8039d21628afb28662aa3705b2b12f0ede45b35897a9c65a40ac4bb69003e443ffc1f6e0fba07d7168907c5c29fd173c863c47ff96891186e0c3e061f819240e8c0e8f076383b280f120f6703e003eec1f7489ef2d15a16283e7568a1153604acb44d0a461f4503b990b10fbe61ffe59622d0ea39ac1d4c07ae632507a987ff968611d1c07642bce07dc87ff968411d0e076107db319283e64291ab45c3aaeb45d6684264204014240a3ffcb40c881e048f95f803a0c1346be443ffcb34e59fd03af03af81e0e0f5e07bbc6df87ff8f978200a1205b35688a6024703a5c1d56081a048b81d65b3dc8a9b02a701520152ccaeab3d259e629c8a1b31acb61b3a200c8e4a46bb59d9853fa18f1b3ac8a3a051b83a790ea0abc06b2e835d865808c764725165686dd837dc0e291b6657808d7606c501b801b960dfb038001c401c6c0e4a0268959746580d9c4075b357c90a94095ab38505ba1533c59182c4022580af059bd18c80e9bacd601d41b370075c42d554d58318966d4136f4b5e0c78863106330325da5aed2265981a35bc13944b96184d6576afc0875203bc01e9ac4bc3ffc1cac0e6a03a035ed459275cda13d40a9e054f82a681ffe04d1027d013e0b324598d44530395c0ea4075e5b51875887ff810d81cac0e6a2b0b074087ff9661d1cbc0e9703bc13a08783c3ffcb3028e6f075581e988aee3dde09028fff2cba212381d7c8e9b55e025e1c1aec0576438801620158d51de0902d971448fd96e87ff9625c1ebd1b7e1ffe596b2c4bc6de8200a12051ffe0439021d021d80e82840c0245565687ff82c38b29c8ebe42c5075984cb818c818cee2d6198f4e5e173c84da4f7612ee8368a1b491aec06bc038a087449dec26da744c2c9c3dc43ffcb296d37a0e830481453fa18f11ffe593c42920293c0a500e6a03a901de00f4c0f5e43da027bec24d64a50cc4058a0523164bd13d407a9077d839d81edc07cc07cd81d62c4bc29fd09ec592b47b35761a90c348b4841c29fd1ffe0fb603ee01d000ebc0f0703d703ddc148c09ef2c61a15400a94054c054f0bb241ffe590a62fc03b7d8de6be1c46bb036990e280d7b0393148e4a4441dac5e370fff2916876e03a50be1c06bb03b7d0dc00dcb0725163707048b1900200a29fd1ffe07925aeb031d90c74d8e6079b363311c4c8d6f036e0136909b28997026601e850824897a04db8fab814af1c560c78d02f431403899192e8d6f031801b7009b4c0aa09b30a7f47ff82a18146e0a3a23d001e851e6c879244cb91ef0af8c8c76431d235bc1c4c87921ffe21e4131b098ac0f428fa747cfa236c0b555c6e9862d89f1764829fd1ffe45f82c5a0a3883b7058b04543028dc8f4007a15b4d079287ff839291aec32a8b1390fff0e8d874a11aec0e4a2c4c8154514d458a0079b229fd14ae3d82054723479198eb85ab13618f21ffe45f8027c0fc043c951ed0383031da14ac0a8f8eeb588647c53621c9076572f470f21c411ade0d7606b7037dcadd28aee454d0d13d157c8ab690775eea0902863c6c212293c0a5007a86c24a2c380f54c6466c3d15f5e2c5429fd0cc45870428c828d80a380a3b03cf23cb94acc1daa09008a7f6c2714e31148e0a3f029081da90f3c8f2e6a369615d2c848bf606a52352d1a9e8cc70665019a40ce0067c068f0345c0cd15f7e6e4e4e9219cfa19f119f68cc7033301ab0714d48d626528c2e297c2dc9c147e1e7a09a206622c2195e3909d257b96395095a65f70a7f634c95f81161c580f458b81628b068d837451d819898d741988b06288ee635d5830425601344afae3b6ab05004d12beb83b690a44086a290c2f9f1c4cc1538153e10064723a1c911c94872646b781ae41aec0d7b036601b701b6c06ba038a03698b02684d114180ca9ebe3ca0c08dba04d95c378eda826895fe8b012066205230fc328e241540153604ac0841a1db10da28da646bb035ec0e4c521b280a09cf00f88d32c1f0f0a7f428c82a18089857e342a801528153c04ac02548420d0ed886d04368a28dc0d720d7623d003cfd1bac0dce0e94326cc3c741988a430b1902c1d04d1afb34658023ca235808d8090f4ec9465b852357c8826895e3909d35f1e08028b9e47ff82aac0aac0f4e07bb01ef10f6c8f6f42c501988815e15d20cc55a2eaf395efe173c86dc071f8136118ecb2c045eb34c8822615ee51f2c858a23233163eb97d5eb8af6487cc42c5458c854d82a786a475cae0cc40a462b1722c39f8741ec4148c0662053fb1e590f54885f04330a0c1a718858a06b7228e8146e0d6f079721e790df51fca0f6807d92bcc22a7abb7d5dc10da28d76035d0a0c03e035ba6153c10834368b16092cec100514fe8b9e6bbd22aac0aac0f4e07bb01f04679209ef2bc0029180cc5470a21068d9f46b781be80ae8858a1edf576c43da01f640f2884f82bb72a0c10d748d7603688420c64163e6eaeca36a31f37572a2ba595d811f5e0f26427c139f5153610834368a35d9954496769ca55d6d14fe89ef07cb2162a32344c84aea28a9b054f0420d0da28d7613c12162865503c7a6d460662052301620a43084f87e155746454f0e2d2ba3c13e07934c82d9e24a0c11adc86ba46b7835d80de40e1e036883928ae6a858a099095ce11f2c420e1f2c100605235218ab9595cbc250091a1480302919a8ec12050c788b6a05b5c59182a8327e8240a18f10a50052a048d032380f1884f82b902ca0a96f429fd13de07aa42c5119183d54100109008a7f463ba22ec11ec86704338a19c9198e0cca03330339c19de067a068b035281abe0cee0344034981a7406900b210daa4adec85400537014d8ade606424487a2db80c48372c42ca220a855b4120114fed6f218ef08bb7c1f0a8e480f862ed0a58064260118dca8487c29fd146f377a08028b9e46dd837dc0e28ceba148d5ace08028b9e47ff812c812cc04b4072f81d300ef40f0603c223c3c1e2c081b2b5935b20148c56b142d4016c816ce0b5f05ad83be90ecc8eff69ce0781828c829fdad6285b205b382d6c1df48766451d028dc1dd68eee6b5a15ae509f555fe135c86dc46b781ba81c8ecc6e161d376212b54e76ad5b5ac2a3435a820cc40a4628d0d69f82d415a980b640b67077d21d990b13360614fe854502d902d9c1df4b4d10ecd0662053fa27bc09a2569303bf2fc611aec0dbb04d7213e00ee885886321044c02c4856f00ee884f828e1212b0aafe1d9a080284814226158b9086c0439021d021d810ee0e57072f039ac1cde0e8702060122809185656454f012b01cb485882b399376039d429fd15b454c16b270af011aec07000725039dd14fe863c6b2e94cf48afe32c0464ba39e90c620632039f2399d0b55535a1c7e872246b781af01c4c06de037e46d9a72c01ce92f0e0588053fb54a162d2d64669c6228e8146e07324733ac2f11aec0dcba6a30b9e431e2880915dc857646bb02b181b960e1603880392823428b9a432882ca80b800c9745bfa32d8171430c55f7e817e061b41cc6ab1251e16b0b158010ea20eef07a503d7c2d2804f8078bb585c1e9e85892b0f158043b4c55642ab8386645ab82d581eaca8cb0f59283081630400424021018101c086e0437810e00e841694027c01cc1ac0407394bc38a0c00aec858805630226d24e89d960b133ece6ed757e2ab7655de2af2157bc5d98076c5bb585a5071a617382af8a35d80e200e4a0b3191a186cd81b65bb0c173915b405892af522eaaa975579d1dacad7fa7d515bc027c154bc76741d2109f0521a1bb583ab90b12f0ea080084804477156e115b405892ae7a1020114e0454075f931cd9ef8b8de46bb453e853fa173918eed5c145d502ff80c0205d002e9013e01e4ccd3e4bb2215069d8410010b9cd57f455302a9c4faa3dba9c5a969414182b31aada23dad2d282830817155960b0723ab80f8c0588176483e19a4520f876acd9568c2eacd0b5066da1f11511606668edf0a7f46632332d198e066603360347819d4f98e14fe8a3a051b81e617f0e3cfe2d28178714180c79c09f0220242bb235d80b100ac6038802e690b815182153c04ac0841ac9f91b4c8d7606bd81c500e420726aafb0ada02c4c013820024201a45aa73c246681888a4f2063a462d88790a05e556c271695589101c073942c4cd7e8240231dd1496052607a7a1da50f588f3b66c6936128f1538b4aab60770076b01db12f584fe41d9d0a7f463bb3610aa6e0f6b280a03cfd0f3087c4475701f181f0ec774046d8cf0ca01a32be10ed219c10ce286724663833280ccc0ce7033d034580d3c0d67066d8b859aa74532a684f0c2b030b0d05d9f0410010b9ccd8d02c4954c1154c0aa74f934daf80e7376b78750e8703b8212b0a430b76b027c3c088200a1205a9a688a6022b022b8115e0458048d81d84122e0eaf6a8d3530853fc291823328c7646bb038fd0e408e4643700372c1bf60700070d81c401c6c0e4a06b781ae41af60d6e03750383c0dd2070606cf15400a7274e4614fed4e342a501530153c050a074f228e80eb2a8fc075b222ec0c78b190291d215e01d3685aa03ae3539c172c8aff45c50325d658c9c8a0c7885c802de09dbc5a7429fd0c788b9a43acacae58afa210e05c721d710cb205aa051701d41146e08db299388f7aa662395c1d5cd46f0523149e463ce1d6208028481453fb521510ec0e870206012300e74d4c15f5930f385230466518ec8d76071fa1c890d8c0dcb070d81c401c940d6f035e038980dbc06fc2a56039690958086a022831ca85cf223b8a9328a9e2a5082bb90aec84d9426d217e017ae2efe14fed38c42a2828e8146e0e6759d891f7c398c4685173485c0053fa18f11ceec57d05c728438618a865909cb0399d146e538c236ca15d909f00ac61f7e8731aa3b21f19a8de0a46293c948612332978702bb213e01aec0ac6079321c406984fbf6a8e00a46063b21c851aec3f181f0d546b454d8466993f433a94c0c973e09a20a4608cca5a5018ec973806bb038fd7e300d6f0713545f9f7e8f1e941811b758c8c5571148c108006a52353da7288cc70334813e00cd806680bc88f1783b4a291c09584f6627bcb30bc3c2837fa4aae213e2740410010b9cce2d29f0150ed154e0554073783aac148c10801417d394aa1983abc0e740eae0268829182100438ea7294d752a14a2a6c153c542c44530395ea1554fa0a83e1080a729540b6a0aa2fe80bf40bf7052315078a7c253e828cca1d866ec41001090088a60453811501cae0ebf2639b15727be55045114c0e570523540daa0402918a81a8e87704938666617cf7ca9fd9501d114c076183a353fd29ff2291ca7d0386667b3130bca33284f83c59077070490e5729cdb86685fd017e817ee0a46063b238fd1c8c8d6f06bd835b81b3c53e729f4a395c0e90d1994c25013e1e1d54f891d0f376208028481422b022b866081d26a33284f8872f05ce463ba17581874061e063f81d141d1c0ec603b202e980c7c0f8f69e021464a79453a526178e1991f56d39e05ab077285fd031d921000e3f4841835bca4308d6e027c0fdc29d954e9d148c1080063b2420c1c7ed2186617835bc09f03bba46b701e51a76007724c253be785ab05d5967dc8cdb466381998198c0ce703394e83a9d222a6c2100420e70ccd39e03b922d581f568a468ad30a47a3c904faa3c316762ab9074862ae8291c985e780a14fe8540029b474e8841d1e1843501d2541841005090284560457011f83a4c100509028fff297c210e408740876043b8247c1cbc0e6f03a0a205c0818048a024601988a6f2858a1cef327f4477018f1a6320e7a699d34cb9a6c08e26438a235bc1aec0deb037d037f81c3c0e3f0725018e90c620c97432883138a67a519b8b23534e09b1218e91aec0e3f46e5835bc0d940e06070782c6c09a2058829a7b0295676231900e631c1355e70b9e5318a31981c8e8bbf46b7831380bd405e8037d037f80e120e1e02ba22bf8168c0b7f172d063c43288194057fc466518ec8d76071fa372c1c6c0d6f0365038181c1e0b1b299301cf90b5432a12993d0f585358da9d203e48da0b11487e09a20588073bac6408afa873142a502a784e44b345031882e28814a2d3aa62aa61e46bb01c0297f418f1a5fe8e264713a1c511ade06b906bb01be81c3c0e3f037c039280c748c7655338313c172c8c974595018c00ad815d2a5fa457f1cef0dfe4380235bc1aec0e47a4f9063c47ff94bbd0cc40660065f03d78192ec5821c950481431e34959a4be88ee2939949f50a500529029501e98122c091a032203238a5ac858a0f552830442f81ae10d7206c406e501c68112c9c8a173c8c2619410a0c110cc085f06b721ae11af49b2546b781ae41af60c5b06c781b700dd006fa070f038fc0d880db606e501c680e3c0e2b063b21888a5060f575f9594ab10c680c6605dfa17a80ae88b46030882e69153c1eff66b30f5a42d50ca84815c86704338a331c19940684068b01a580d103b94294ca2a7809f00b9a43c62170093cc29fd173cd28f42ec0cb2018d68f2e4286022ec31225f9e173ca94045dfa27ec8fe40bea05f7827d80f3c84f1046d8465c3c642e790c520bbf45f7015d10ab81eaa09a349ea26c4a62b2333527822c1d257858701628a4b2521856bfb19282002173912be04b103bc0a0c1814c26da06b721ae91af48780477f235bc1aec0d7b02d5038fc1c940e2b90f34e8b22c5010d0a4b25257458731ae8841b1608368c5a5141843ffc1e0e0f5e07bbd25184350edf87ff821a85060c0a6076fa35b90d748d7a4d92b48201f4e8d6f06bb035ec1f3e8e3f0725038ac0b540c76681783cd911760588a43d0714a4150401420c810682844ce7d0cf88cfa46638332819fc068104db371b86d3296751af6072651c50a467eed0d76072528e285cf218f11c4c0e4752d7052108ccb40bc9b1548703384cfb908f88cc7a0fb0a9b814f0a474edb0cc70d0905ce463bb47850bac0bae063f81d141d8c51ec28ff03e3d1f36858a142833f188cca87909b1435b90d748d7a4d92a35bc1aec0d7b071f839281c5698ce15b4058928fb01dc99ecc4ff945fd1348dc33423b88026cc2f07d5a2b1c16ac3fad1c3321e5117f53f921f368b1619cc2880050a00d7606dd81c86070d3d98985e786211b6cdf608008a7f42e734720a3888552055302a9c0aa8073603aa03bdc1e940f7a027b147241edcce8407b5a5dec5afe282d076b34681e1a5259c7b7412b81dde0ef627464e2d8990d1c287874f888200a2e799ef251aa4555815581cdc0eaa03df146c9161c352146bb037dc161e05740f6d51ad1a90a35d81bee0574a3570f6f42c5137603db41005173cd1994259025980e5c0e9607870ced5161d467e09d339f26c664dd81df50632029e051685a3015882ba5402c0b114656178c2ada23ea23de089850e368c82d4910b1439da9d0b462214fe8a3b023ca19c1198e0d4a0b214de0853fb45d90a8a0a86053fac729146e4d4e28bc8d4910b1407a0478f2ce28a268da6a14feb1ca451dc7a0a8b7ac691a2e44e8a6321517068b707cc978eaeb9a745513a853faacc90b142200289c8d4852f0e07d446bb01be42332936243110316c6a9207a2446d945580fa085aa195f058bd0a840a87a2a10b9e4314816e80ab80bbf45f73a9382d50cfb9654208f759bea331c0ce2867246732339c0d080d16066501998199e09f64c5da1a2019b6067e232c0dab4503544818d2416284400220e1a90a35da883c12050c78a8306053035b90d7086ba536d06c951ade06b906bb0e2c50de40e1e070d0392809101f9f0db711bf8200229fda2228542054384ca57b0406b146b3211390ccc06690447811181996e04a5e72866c466da331c0ccc0cc6067381a580ce40aefa209072108ccb3a709b14d4910b140f1e687a01f29a1ea07c9536d0a0c03a50bf061f8ba35d818ec8e4a9d5f05aa815d0480431e3029853d81d285f830fc5d1aec0c764318831981c940c975621819307162a77224b90739075701f18a0ee88ee1f84029fd0c78d0ca42a282a18146e0a3a079fa1e618f40078e453b0265c7e9ecb7246bb014c499d08e4a26ad50b70e94296743b700d7606c501b801b9607100725140540f888f8658c801e396bac0c765ad6942087c3d42cc63201e3a985e450e6363048147c3342a5985e450e05cda2e6916f40b8b2051849183e2303290800840142e7342081f0ea6da02dd1318c548cba6903cc22f681334444b44d722f1c0bc4041a020921080a108866c466d2336d198e0cca0333033180d08068803390102908b8050162b90479844f2bcd82274a22c67dcb2a10663902b90ce48666066d81139111e04467023076c637081f11a0e08b1e1d6d89dd9d7ec30981f0ea62d46bb01b440dc00dc706ed81bc01bce0702070b0386c0e200e4a1a90b40b530948d6e46bd235bc1af60e37071f838ac0c748c766261940bc0f30858c4200212050b9c863c5679232180cb40659062d215450b9885e0052b024d80b6c0baf4248a3068159e049c28180877908bc36704663833180d2c0698057786bf40814b811443d166e9b388ce785cf2cf8831e4100509029db80e16823f911fea83b24d613a0409b85016020926d3910760460041b86ccd0948094702e6215455a880af7421b4bfa0c794c2f652107140390898d80c748c765445898ac7c3c29fd0a8aca7a15b40b0f27da13f689aea040042402eb69114e045403ad211309fe4074863708780870cc8bfa27f2098b578128d7603780379c1c953fc616af31ce0c78984a4217035b90d708d7a59c5035bc0d720d7b036e038fc1b6d3f8e09d337521c56063a463b2cd880aa2865a053f2325d0ca26f520b9c8c7745ff018040e840ebf02e8017480fa0cfbe03b830c949f10cfcb64b387cc853fb01442c5ecd3e42a28ca84815cb3ee43392331c0ccc0ce7066d90af853fb3e219f6e984a59c501e8914d65d929f1084e926093bd5a7b34fb2a1dd38e9a7d693eb10e8438e961d41192859b4c6a853fa173918eecf8045fd017e817ee4f8267be13e1d17fc0bff030083afc0fa8cf886028858bd0a84054519f72331c198c0ce7033d01a0825c216774857a276d19b695c342652199808b408db489f4e8d1e4d040042402eb65114e045498e7077003a44c399c3333df00ee007487d5f0b5603ea03ade6ec4120118ee8a4a0525814980e68075103bc83d2c1ebe0907063d93ac01e9e8589277f33d25163c4f6544774dd583b4b3d7c9de08b5603d633bc6634c100114fe8a3a03cb2d1099de28b561c33255711a948d4f4663819a40cd80cdf03380349c0cd043b6444f301dd1054ed5608008a7f47ab33cc80ed28b571c3333bc117ee155c451d035291a9e8cc70334819b00d3806a20357019a0876c889e4313160b853fa2e790c78c6e103d62785070cc955c4c25298b51a948d4b46a7a35b91af4b38a06bb0331c1994066906b7835ec1e768e4a033501a700d440d17033401b300db80e3f0715831d90c748622062d93c290a3433e20f2d0400450fa287908d208de04c30cc11081489ae422c858240ab244624b3a1d284edc070b41aec3521677022c789de2cef31d86076985ab13b9e778515a43d64e1992ab88d4a46a7a331c0cd2066c0338019a1ae3c29fd146e0a3a079da1e598f780c5618ed0a7f47ab33b300ed28b571c33255711a948d4f4663819a40cd8067003340d71d146e0a3a079da1e598f78d32e14fec0e2190c2a0ec11fe9e14023481e5908b249ac1c3323ced2ab8851a06a52352d198e0cca06878345c0a0089fe42872188812d40986063b268a826b53aadc4a418f14d4e8c4f13b7c09aa754902983d6429fd5060886a19c509b68364a8769479da3d5918b608db051b816a99bec2e794c6c8c660723a2efd1ade05ea070f015d1168c2e6a1a3c8690466381998198ccec209a3375a8aded49210d43b2e3820d49209008a7f463bb1c2854741d610b14d492651611f26d463bee9ce41db21a968cca0683369d9b5187cc82e7339c917540bab078701ef81f764e73270207c693cb4e2b85cf218f108984e6842ef02ef8187c0c3f03a301e266f95397d095c072e074b03bdc9cc08ada1b1a3852a72c0efaa72b215481cdc0eaa077b1395c0f6c85899bb10ada7d0b04816715938b49c664e452721a2cd83de84569193ba873908e20a8f0248a70311b3e85a436d90b0e1bb2b2809e27296744b081db81354137c51aec283b053d01b801b960ddb0388038d86574cc0f307b048142440ed8c9c063c4e46bb4df6820021026702c12054edaa5991db19389509107f2a0902ce0d5124aec7c11fe88fe670aa237c092286d146d3235d81af6071408cca1c99315c1005118e041246b729d8c1ade06cc10c588fe9c58a35d80d740d9b1c49a23fd11fcc0a3368d4c2e0ef904d19af904814497823fd0d988d9b46cf235bc1aec0d7b072381c401c8c1f9f0c750e1b2379a29ec421c95d20c8afaa6080284814248b37a50da2881b0207035d9e274120509228d9f4368235bc0d7206cc06cb011d990c419c14cdd161e080084805955a23dd11ac046c4dab0a7f44f7beaf85234dd482d83b54853fa3ffc9af8855002a501530986c895a02560420d12ae04a9095f0367d0da086d146d329cf01ade06b906bb035ec1b1e0e3f06eb037380e283c4e43930fcac936609fa26d7cdb285adc0a3853fa27bc0b13369e080084804453811501d7e0ec603a43222a639d367d0b500b5b02e5136800e5807709b174d7e80e710806051818e90c440c5b1ef5136349b1e85ce463bb35f89b1885d402e9031f8879add4a0e5807709b193f2971674d8903b90eb65bc24173918eecd8426c0a30edfa1429fd146e0a3a1e57364d19f725831a68c1d143c3e580614fe844c261c219889ae889ef02c48ed75c74c29fd0b9c8c77669a22ffc0c000ebf04f7816249a784d5703b822d9c8dc23b5403ea21f416ce20cc6034c01001158e1fef0d7e8102970228559066da47502b8423b89a9c4d5045af82d6c0fa0c0410fa94d3e459b4d4da0210a7f99f72331c9a8007a244cb829d896e4cce843190319c9a8240410fa14cf50c7908db1a0308f783ea313b6039c16a09a6c88ee05ab10c959a3c1f520ee0c6e181930a7f42e7231dd991a861c061d030ec0c3c0ec605d3027bc0b124d1c42d4134880ee4bb5423709e1885ab82d580fa48fab530f313b6634429fd998488ee266e8cde867dcb86646638339c0cf40d16034f134001e8ec016429b041f109244d0407d5b1438814644ed20633290846d82cf9358685660993063c44cb829d896e4cce8431a018c818ce0fab596e81f494e782c43063b238fd0e428d6f06bb036fc0dc80719072381c40981e325e0c748e3f4391235bc0d7806e6037501b78659c89ae450384fc8240a29fd0c788a37051d03d1d0f388997053b09dd096e4c8584298014c41aec06d103700372c1c94049144db8325d668a84f1431901128128cfec60ee48b671316b1b847936bb5406bb03ead30948431036881b801b960710071b03928959a4bf506b7235e90c748c7647a3a35bc1af60d8f036601b701c564ca3264946f385cf218f1981e1f9f064ba18c0177e8bd6031502b1c135c846804c3023ed08d20b3e4ee71ac3831e229ec192e862816790f9b82002120114fecc644453811501154040504f78162498e04c7303a42cba070cc955c656692fd41a96863a474fa332818b60cf6068b85c0cd61c23b808f4960d907505a82633a2d5c16ac075a475bb15a44c3c8d766a43074862ae91b84f01530c853fc10050902863c539e031580b740c76471fa1c810e42872263da235bc0d720d76035e036fc0dc806e6038c8391c0dd2070606f381c400d8032ea1ad18173110d689b7137a01330109604f259a28124509e08cb704fd011980a611b6a0b12fabe14fe8fff07db01f700e80075e04f7c6f487ff8f86476fc2cda2b4c10010b9c8fff02570257812be04b002588396c1cbc074a074b81de01dec07820783a1e140f0c078803c48201c0ba20ba70331126a1148c132124d4cbf785b39259e605c316c637c12050c788a6706533a8a8200a18f14c5a886706bb09aa04b3a1d1b0edc01bc01c2c0710047fa23f9366649ac020926d8511be0c868499044c02c4cbf4853b4b23a4d683b9d93ae4b99453fa151497b24be80765a28dc0eec8a7696e50a7f431e22d9c4c5acacd063b235d81c9446f3453b029ec0eec8c97428d018a07754120514fe8b9e431e22a3c976288ee05b3898b5959a4b231daa031d90c748d7603bb219480da206d60388039286a42851a064ba7e7c1dd4865903180e2c5504a84914315028382fac057902be02efd33ac8e2b4a28984a8240a29fd0c788ecb451b828e80eec8eea44cb8297c90b085310298035d80da206e006e583928092289b7064ba127009e28654905b0481453fa18f196388997053b12c8c1d96cb6342d402d7c1dfccb72452b123281dd48a5f242c214c40a600d76036881b801b960e4a0248a26dc192e849c19a2a13c50ca8180a04438305c300e044e430ca1509ec1410050aa2a75643792379d1ade0d7606b701b980dd43c4e642c013f0083433054e17040159c512d440aa2b2ba53ab21bc91bce841a06b7835d8082486e603751216093668474027e270b8240a309814ac4b3825a003bf94e78286a4248a35d80dc00dcb038101c401c6c3521537a195385ab923281dd4c85846bb01b441c94072a94d70492029803ba996588cc703400343c0d5c177104ffa27f91176312e09008ce7034b0243d15de088f13b9211392a825dc616ce4acd19c5018e930940632130225848240a18f10eeccac90765a2d9c4c5ac6e11daa035d80f008efe436881b500dac06e006e58379c0e200e4a2566831d90c748622062d92b7d14ac0a8f032907e7c192e8491432c81960158e4ae546638339c1a2c0696034c0357c143c9ac3457784ca408d2094e4443811390b088cda4613833281aced05e0cd80d0f0227227fc110e337f1dd50481431e2154514d40a7b053d02879192e8491468b22dec0c500cc70775219b01a1e089e653c8501871fa35bc1adc184a6bad08ee252003bed957485a805af82d6c1dfc8780446d823dd0ce08cc70c3c210f8c29c1205173c863c6528235d81b1406d1036a01b801b960de706fd81c000e200e36072501ca00e54352144db92a2516ae0b56077f21e010b7435ad1d348173118eca6f41531a2e281c7e87204248a2be80af40c9746b781ae414ce09374f70838980db046dc02330130a521412050c78ca7802a8a29ec14f40c974248a2dec092418784663819b00ce0089e423e210f21c5412050c788a560547929ac1dfc85ba02e629bd009229eff4533832d864bc12050c78c8570775214c40a602825464ba12450b6c0654024e11e9c300e17f90994827190c3286804340a305c198e0cca134a0339c0ce20d1f319b0b9e46dd81c500e42286a250ba31d91dfc8a5605ab923281dd4862a028302efd133426ba93fa4a2e452b0297c0a640a660775328d11aec286a077f22d5e4654a095946248ca94610b57077f216e9d70c12050c788c26250ba35d80da20de70381039280e50352142a8a29ec14f40c974248a2dec0924187846638343c4bf211ef0b1904804240a1c500e42286a031d23bf918b60b57243ca391d0e4c8d6f06bd81bc81b4c05514535029e866fa8a1e4248a23581a2e8492066526b382d402d7c16b60efe43c02236c11ee86704338a19c9198e0cca03330339c1a2c0d5f0c3c21a200d20050e4d61a4ca409240a6a1b5483ba933728a5f02a8a4af80de48de646b781ae40dcc06c804fd0fcacdb4c29fd0a9404ac0841a12a41d968d9f436821b451b4ca73c06b781ae41aec0d7b077f238fc1bac0dce038a0f1390e4c0b5724d981dd9146e487945ad81e0111b608f74338219c9198e06660be798788200b2160132e04fc0515a10989edc13a4aa5c10054b0884723079058930970a7f4990925c10a840a8702a284ca57b040d5f435823599198e0cca0334819c00d00069206938341819d60a4605879263509f00ee744e3218504edc1201930484ac0841a3b2d4e78044e477f22d5c11eec97208f9044c0227325e01d968b6723708ed500f008efe42d4921a8240325c415cc88f7423e22add127448820b51252a91560a460587925a50b500b5b92b70a370eed48bf44774966858b2617853fa1130918e494a249a22a18146e0a3a03bb23ba992b448af0f0104816466018d06caa0ee7453b01545258085300c2c21270111e04914227296950ca8c336184c0b5705ab03bf90f00a73c130f314381aec0702072501ca06a42858c42dd0173154c686050a6a82279089c888f23150a7f463ba3bed6caa0ee7648c81dd914ec491c03c024c80158e057249692349d1a5499e14663819980c1c068e03480a1210a74d1028a1c48cc20584906853fa31dd91920780628712330920c854024842331c19ce0d1606af0d770143c861a46550c5f86ab065b461b523f01dfca74a539e016e81aec05cc472501ca091b2a98e173c8b1e246503ba991dc8e474725235bc1aec0e3f038a018e918ec8c662cc3063c603e123351aec06d1039401ca891b08e27471521ae40d7806f8038401c10163643c3064ba16f00a6214cf430292c0931b238fd0e44b5d646b781af00d940def07030383c0dbd11860e2914220de4c50c1bcf08bb90a90ac7046d931e853fa13e0908a8ee742a0014b83032259850910480453fa3b2d76a80efe6459213e0908a8ee742a00296c0a5c1819907946e103c0216a4158e05724cf0a183a2b6415280a980a9b054f025680958108344ab84af81d968d9f436821b450da48da642c4835bc0d720d76035e035ec1b1e06dc0371038fc1c9c0dca035d037380e2806e10393122250b50fca61df68a7f45cf29a9c1dfcc87e451b828e80eec8eea5feb25fba43cb21e98f5cbf2b90e748571dd5063a463b298d818b621e413a0878082e482d6c0f00c8630773a4ac84ea0860524348a1b8775418f1299e0c97432a0c33420f4601e90a409b7242b83ba990b0077644fd0236c0a10922d5392c83684cbbf4f853fa22ec14ae047c543589fea42483ba91176047c4904a19c9110e0666035646ef84fd86da57e64850c13f504f80773a4b01181e25980c239807823e223dd11745a323046243e0b143e5a08008480445381151a96c305c278c120514be055162ba229d814ee04dc24150491860b8601c301418660902863c425e0272d09cc892e03280285d0dd086e946b781ae41adc0dba1418189699c528308200a120510cc085f2313826e87e1c47f21f8f21158115c08af048f012240eb28442240221530173491a162be8cd05862d1fe46688050842852cb20135406280515a502c0dd4a562658106e84374a35bc0d720e2603900fc9431d4100509028b9e431e2293c0a520ea703d5210498b128d7a4d92a35bc1af60c670374038ac66dc16610a1304014240a3ffc103e091f024801d050e748e674399219880b6430bc46bb01c401c94072803950c73c2eac866c46638fc381cee8d5f18d8a31dd0c78854a02a611ef4192e864c02de477f98d847ad85cf238fd0e448d6f035e038980dbc40b309b50e3f4391235bc0d780e26036f0874426d431dd0ca806320321232e9181e9e1e09008d664988a19a4087c618e8c2c3e6a4b1c243e2ab217565f570fcdd639e066c46638339c0d040d5f8f210ea703bd03d380f54858a02d94646824031e28121e843e1f09042d98bdc31dd111c478503212303cb8d41739183c100c430ca2f7c0bc22ebe0c8494cf460f27778240b02dd132e0946026ca146125c61b720b111d721a3c8690466381998198c0672815d0480453fa31dd14de05381950902b90ce0867146638332819ce0d5f06770243d0c8488b7021f372ca3aa2d548198c0ce706af8f2d926523e5a7b050fff03c92f1391aec06e006e5c72b824021739198c0ce7034b01a601a94090f445b11cd88e76061945ed82ebd7c1e86884665033680ce265ba1ab6c3804334811b019bce0460b9c8c2702f09112d825a8aef05ef0236c35fa047948f9b81187ff826e87d5c2ec904db91c540f428997026ca1b711ade0d6e1b4d216a00b5c05b11ae803e7d8e2e8cc767dd0ce706afc0388240229fd18eec70546638339c19fc0d5f04db0b8597b048a6e029b01909121e843e43dd0a7f463ba19b01a3c0d560547229b88dee06194607819090d6286660665abb6860b82799110e113a0b12eb6a0da20de707250f8719aac1869182e04016374a279d08829c8e08028c36430d21814182e04e844f3a106a097498b580fb038a1ffe46d41f2f04f8654b0b7e04659ef78f770c9785cf22bb90aec84d9455d33a0a3308a3888cfa0a460200a2e791ffe38cb15e02e2fc8c9c0d760368918d9658084f92356031d9153c04f8076fb1a50507608fe447faf3410df48df646fd235bc0d720d7b036d01b601b7c3dc302092215809b08bd609850a7f47ff918d9658084f9063b227a809f00792634a01e8514d6469e02c41754853fa295c7b044698054721621764c3479198e0cc602c417918200a18f10c680632063388791192e8e264713a18a0383c0d6f035c836bc0db806fa037c015d915dc8abb02b6213080858136214fe863c47ff8146471962bc05c5f919381aec06d1233583b7d146e0a3a03d0a3cd96580965618ed04014240a29fd1ffe3e1c141d823f911fe8f36428d464f8723a39291ade0d76037d01ae98f8c13490a580a1b151d0400424021170116c040a4487a262c2efc84fe09a51b6b0f430e3f5c5e87228240a1284475d18b11cd407a60990918b10f62066205230e32c57808d760388118d9153c04f805cd2fc690b80058861950c2e5d93461e437d21bf11bf48d6f035e035ec1c4c072206df1c24a31522a79913d18a063cac7e6153ec89e173c86fa437e235bc0d780e260391031d94f6418ea0802c5894577215d91ade0abb036e0c79820942e790c788fff030103018180e06040325032580bb20bb70643819181f6e932123012154015360a9e1920b27e8523460082c43824a2fd21570316e8aee46ffa1ae46fb419888bed17de0b10fc228bc9179a08028d6e435c21ae91ade06b906bb01be80df02bdc02c4015d9158c056c4215010b22cbc10058b8a104a08028abb057721be91bec8df7437e237e91ade06b906bb01af01af60e3b0374837fc0e382bdc0391036f815fc863a463b21070106e0c6b462d2136909b08a97051385088240b16b50df48df7437e235bc1aec06bc06bf01c301c76071015ee01c881734863a45c72162018d6894b02520266c10b48ac68b2f040142bb22b1810ae05690215010b00b10459746bb036ec1bae0e3e03908c8bd57ba84d8431d231d90a920c6b42828a2b86e581c4061b40b9a4793a1701f7ec2e5d0aa02e5a1c3c8d6f06b72830a2c2916018fcc21a83b5435b81c4ca0ea0ce099590ce5285142a80c9f91aec06ba50610a9e643705ba02ae057e831e21c401c9438a823430588704732b90eb336a31edd0e4a46bb4571831e26dc62b8c236cc48c1ae85060cd1e0b143bee080098d40b9d0c774693a4be8695410010900c4ed420402298114e0454024281d481d7e0ec622ae0eae9daa0748a287115411c4c87144715a35bc1aec0d7b071f839281af442568a7940a3229da27a809f404f8074d314f91aec0e4a203e103880e90c51045ab81d6975c285ba18d805cc835d0987881c514da8a668e4a46bb098784c5a075a43a422d5e2884120514fe8b9e431e301f04c6cc507607101c810e448748435c81af00db00706072781b7813de451045ab81d694d6c05ba2170817310b800b8b05c50a98d61940491464ba18200af444261d3538664b06847a870f21c411ade0d7607130391c0e4298da184c407c131b303881c7e87204390a1c891ade06b906bb01af00d940dde06f7838181c1e07290361037680e1406c606f381c080dbc44a10b1941c046bb01b440da806f006f3837ec0e000702070d81c401c6c0e4a039401ca885a48e3f439021c891ade06b9035e035b80d940def07030383c1c4c0e2e036c01ba40e0c06de21c4b13051cac0ea6075581d840ec80eaf4aae229fd13deea5e09a244bd4292039aa1c3503888952873407a503d7c1ecc0f4f4aae235291a9e8cc70334819b00cd00400453fa27bc089c8446083e840a853fb0ed48782444707b583e3c0f8c09ef88ff0b160c390d75809b4a5fb10e88fbe8892405cc6249aeb9516ec0b77029a1bbf858dc49085c582e2a126418f1171e448b064ba18c616f410050902863c464302dec194c257442a8a251c1294270d420e43748613011300b18848145cf218f17e04078e5aeb311850b7442e102e622e2c17142a6358e78bb2409228c974302818200af4061945dfad714165c8c1704cd01681973410050902863c458d90f0c192e85bc02e622e2c0922984202a8a29d8814a444e44cd075d4135c841a08250b9e45dfaabcd993c1739175e8bfb53be0d4a853fa173918ee8bf702fd10fe50bac061c061d8187818fe077244f781205173c863c422607775880e07945aeb31048884285ba21708173117160b8a1531a1245192e860802bd07039177e88cb02330266a03c41005173c863c458d81f4987860b571fc18325d0f3885bc0314014c46a9612eb8101063c535b02c6c0fa4c3c305ab8fe0c192e879c42de02999f8fcc3297f5a844802e0015b815b643b642e6233690b6c05ba066501f491a74164214fe85ce463ba3098089809ef21e5a2ea817fc06000300831f80ee0858c453fb0f801e4cc05113d3211202c5e856e02a10151465bccfba08028a7f42748d759639e3eae0b17a2a1c138c896a04d72265c09980412420c820d8879a85ba2170859a83e830c96019d0f241dacea62080085ce5d6ca2a98154e0554864f425243082694820021201101c086f03a101d140e72955c46a52331c0cd8426f14ff04004240227a809f0438e45fb817e8874c880e043781d080e8a11f44aae248303364173918eec39d42eb030e80c3c0c7f031f0fdc03b9410010b9cc3974553815504f4c3c6a14fe85ce463bb0a5117fc060107932c73c78f45d920e720f6b07c781f1a14a4116449bce3a48706852403d301ed084201ea214fec378027b436b8240235590d588cc703330339c0ce442e2121f0ea6075581d840ec90746173c84da426ca227d110c897b05dfa31980bf02d3e14fe85ce463bb0cc90bac061c030f019001f1eb866607101dc916ae07d261a5a61c809f4362d026d213654bf6079444b508744130c0f47453581e71146e0a5704ffa7568b4cc1205173c863c5d70a16e885c2389c42e6213e0639e0b8b05c50a98d09228c974302818200af4061845dfad714165c8c1704cd016802fcc10010b9cc326455302a9c0aa80f4a07bd03dad81c40ed653ff0f6ea1923866a07607c68240a2e790c78baee218223d3d81c4076945ab83d59860a3ae1535b016e80b9885c005c582e2854c6b0ca0248a325d0c10057a078ba2efd4e0c899a027c0232c08cd01e2162c1ea60802848145cf218f1184c044c1c703038884a8bae1535b016e885c205cc45c582e2854c68491464ba18200af40bbf538322cb918cc08cb023301680082484c204cf026b90bf284f80c2508b608f3063c42dd0313cc1f41205173ca199458d8122027c28b4e612922b5817d608ea429e0cba831e2134483d0429303d401ce41ed60f8f03e303d3c80f826366071038990ed88d6f036e037ac84ac1ed1064ba193008980481453fa18f1184c09ef2065218e918ec86340311019440ca00652031403cfd0b988798451b82e2c0b188491614a0154514fcc29a597a8533908782ec9052b8fab87c242e625d0d0401426ca136909980412441d93de9764bf0c8200217390c78c27b455302a9c0f4c407c207103b5984ac07b845ab90a103da2325e0c98057047b72349d0b780cc702e621a601abe9dfe08008480453fb09b910de074203a28e3a52ab88d4a4663819b013de47d214fec24a429203d7c1ecc407c207101da584ac0f5645ab8e1992ab8863a46a52353d0c680cc7033483ced0cd806700334028de054c7b4454ce9e1a14fec0ec83830401431882e2816968b4e442b8ad78240af9f4248c29fd0b9c8c77431e218e918ec8c660318818d00c444232461d818780f68407c20710b10c192e89ef03b921f490c500b571fc1879c853fa18f18420407c131b30388192ec20a0713a19480ca20770035c8173113de15be038402d180b4805a107672e09109f0155c42a8a352d0d4c8a6a0665019981ad40cea035884ca5375429fd0f62271a44f7813e02b781e3209008481453fa18f158860c974314019440b988b8b0248a124883d8c1f243e821e891e6e8b57045d828dc13de120959f72223cb4dc29fd2ab88d4f4334819a013dea77a14feb86645ab81f420e0c1005090284560457012381cac0ea6075581d840ec80eaf531b238991ade06cc198201d2583a00eb6431d231d918cc0631588741c114ff0b57053fa18f10c748c764318818d0192e87504314028dc1d3c88bb19558557013dee09214fe86ba06cd836ec0e280721027b0100114fe85ce45cf304514c3c063a463b231980c68062205dfa178017ac062a20cf22a9815540eab03d303dad0f708f3e4797a146881c425d61dad05ce463bb063d1876061e032001d140ec807b407c7a1f490f38c0e203b922d5dfc1c29fd18eec17c432081d080ec207b103e321f410f448f37428d103880ee08b57045d811f167dcb6b20ce504014240a29fd82d88456045703abd1d6c8750474f2cc102ab8851a03a4a2d5c1176caae09008a7f463bb055d2ab88d4a4663819b01a1e41584292029280a4c0f56479da1e5981c4051a03b4a22ec28044649d4bc29fd0f50073907a783e1d1e7e8798428d0134481c4076c445d904550800c13f46632331c0cd8067002272227908f2888f0210ae8c820021005825a8cc70336019c0089c889e4bb6011e50890088f021085838228889ae4413021382094100109008a7f42e723ffc19ce0696034c01a901a943b9405d7a306817bc0584458326bf4111e05c442052243d688c8a6e02963d829f859c249c74810050902c0fb422b022b81d4c0eab03b081d901d5eb30403a4a29fd173ca61e031d23ad918cc063405ab82efd0ea085e0051bb354a06f903c481d487b407c7ae1994c3c40e203e922d5c3b941ec40f8cb866530f103880fa08b570ee138e0530f1032c70ccc0e21c1221da516ae3d5a3094ed8e30e404fa3849040042e722a98154e0f4a03d303de81efe0f6b42b8a349d1a548cc703330357c0d581329091c8b5fc789c3c6a0a48e7461d5ce3820f8cbb540f0807c68240a391d0e4c8d6f06bd838781b4c4b361cde0eab07a503de82ef63aef5aff058871d331e71edd04f804cb8cd15264a1b9212fc192709b331e70f530a560aa313087e310400447ba986023e47bb00998cdba14fe89ef6b8f40a3210729ec50610401421308ea86cfa1b451b4c8d6f06bb035ec1c7e0714039326368200a38991c4e871446b781ae41aec06fa070f038fc1b5606f807250cb0118ecaa671d72a9e190b98853e031802ca815d6856c442b810a84a741049177e84263aeb137306b7235e91ade0d7b4d7304c2135d04004205222fc084211ea0b9c8c776009a17500bfc0f0e03d881ef81f5e05d002e9031f80f9884d1053fa1988148c3f7603e822d5c6ea4c04a0793301442c5e854202a28cfb9198e0cc60673859dd215e88ba24110d5646ada331c0cd20cc6067383378857c29fd09d24033453b0265c806e07d46020a15158e8429fd67dcb5d0195f0331c2c5e8ce706af82a1c680c633616b606341f8c2fe1cc3cc29fd0f448a3719f72331c198c0ce7033d01a101a2c0d5e1af6858bd0a8440215a0389f6820021088b81c1001802c8c5f50f62236c0ce49a305234a199808440cdb23e9337d450f211b0b81c173918eebada430e030e81876061e03c501ed00f8207d903ef02e980c7c0f9b433101344148c3f7603e922d5c7f06079c5ffc83d1d7ee0ff9608008a7f47ff828dc66fc33ee596e8cb542d00337d4663810290a6c0696034c01a900b883b94022302b28583c2e797fa2854a02a60255c210692be06cfa1b451ade0d7606c781ae80e2833485f958fd3543ac04ce0b308a178240a29fd0c78bf8607d5acb750a820ac719cbafea91aec06d103700372c1bce0e4a1fd681e5114ec099713ba01545136e053102980cd1509e28c974248a1128128c065803080146166dc3f340dd5044813d32c31c8fa41001080286ba06dd8cd217f263f4f44d7229d812d4041a03ca2ee840824bb91186521080167c85c202052ba3011de05593c4f04004200a2618109c0997020921e5177420826060f88f616304102a699afc6216b62bdc431a1389853fa28e8117633ee596a811f124128cc70338a5e5d1994052c0344050085af89cf07e30908306bb08801954c120114fe8fff027c01e512eac8448060f8c3290cd88cc7033d01a081a2c0696034c01a9077280584456382b280b888a6f024f08f61232e132a173c863c4547814c42cd0fd3e177e862a6a97071419a421005173c8d7f06dd8375c135c841a04bf021ad177e8c67663d0a7f46d329cf01af607d24393098c443c80fab47a3a28dd96ecc73c635eb0e57dbf0d6f036e09ae9f96a265c664c186d425e09ae84fd06da4795ca0f8200c9cf0841c18e918eca6361315966a85cf218f118ce063205dfadc5c64bc18a08f7c12050c78b27e1f84b52183c601e4464fcc8167e10063a471fa35bc1adc3f071f86a13e07e16858a7e153f027e0d3f071f80960e9f810f1e85b50b9b9f590a7f9d4c38239f800d7581e3c858a0f1d15bc060fbefe87c7216287cd4c5ecbab41120183e27a40b0d3864173d0b9e431e230f8187e062103248facc5d923eda0331064b10e428d7603880c9f8173485c01f7283ca909f0fb6e2eac866c466381a580d303b9420bb06b146b3219980cd2bb067d7c85a80331016c816be0b5b03e423e990facb4d1453fa557118de8d4a46a7a59d91c7e87204663819a4146e0d6f035c819c00cd007a446b701ba80dd2ccd67d6084014331018e11c7e872246b781af01adc06de037e38d99f5887ce851daf1b82c501f217530e0920d00868146638332819b4b85a09028a7f4477013d80cc406385f45238fd0e408721472322c381ade06b906bb035ec1adc0d9f036401c281bce071006cf023fd5076044c1f43a16284e241b331f44046883310e34c31c41220dd941f21789af0ea08028b9e4555815581eec0f7e07b7ae0bc3db429f930242a7c09f03e6e4673a33a9198e0666033601a982ab8175603c881e3916cec6ba7cc00f2719e481cc40f220f2a1f3322d9df2e41e3916cc2b321e3d06b11f2d0f8a85474f96d1abe8cc703361756856d3c3a9f212120114fe8c7742a0029bc0a70090f4321210f8181e3e4a044da13a809d809c749650619866d233791994066903408356c43dc89d60c330480453fa31dd7c60866c466f2f609198e066902970296c0d040d5b03212243d183c088e17c509de853faf8a8151c8d1e46638331975fc120114fe8c7742970296c0c84890f460f02238113684de0270862ad24dc18660902894f0255049187ff8291c75b40f8b5e588134476c6f82e0b9c85e105e384e482e722f1c0bc4281a117cd10e09028a7f47ff8f44109d23d47454b813e47bbc08ff4366236691b3c939946b781ae41af60d9f0373038981c8e06e90723031d943c807a144fd029ac7bca0491424e0f7a87bce3cda173c863c596433e1853fa1469ea8c3ffc7bc43ddf1e6d0b9e596409e00ed4cf61453fc29fd1ffe3db6047f21b311b3486ce46cf2ec7c27328d6f035c81af01af60d6e036d038981c8e06c8036f0391818eca1e403d0a29ac7b863d897b7b040145cf22058107604d845f784d08200a2e7908d084124507818a866c613620802848145cf2f5ac7b388488046f8e2e508248d6f035d235e9364a8d8f036e038fc1aec0d7b063b239281c56262b02342283c0c541c2009b104014240a29fd1ffe3d810209211c80f428a6b1ec48e2e509228d6f0368a1b301b5e06dc071f835d9bb0429fd1ffe0461079b2295c0a3417564b808a7f8200a1205173c8d6e435d2ce281ade0d760ece236bc0db806fa071f81b4410ae0856063b2124515d684d84230817a826143ffc118e08c6023003cd97ac6219659c53d5c853fa3ffc0938047003d0a146814d6f5460902849150cb2367d0da2901506b7835d80d980daf071fb7608bab219b10cdc8cc706678339c1abe06910843a4ca5969c100509028b9e431e298b53a361c2d0edc096741aec08fe447faa0ec0dc00dc706ed81bc0797804dc1e8f86c4c3c36b2c0463b2231c08c00837041d8107836cc99464575a251c1ade0bee195d23898177e865202f4210d8200a12050c7888df023902158092284d9449781b790aa286bc053f21c880cb4cb0208028481453fa2e7918ee863c47ff81e49789c84f806bb0746c385a1db812ce8392811fc88ff5aeb0a0ec08d204591960231d91e6c8c5b03110f2f06d3407a1428d0f33079a8041242100237c10ae08560248a2bad09b284920497817a80db8855146b7829a814f60e26064ba2efd0c980bda0e532199819d406b106b589b70843c231c08c03883596699468200a2bb90aec841e34a90a7f42a102a1c26528d5f435821ac5198e0cca0333019b01a1e0d170665828196d5a144608028dfa5902235ec10760dbe09b50400483d01139210e84455d1b0a9f14712391d0e488e4a4393235bc0d720d7606bd81b300db80db6035d0369811fc88ff541e01005789c04d9481eb2fe9e3ca3ebc0cc43b63027c09aa03a361db81e272967411fc88ff52c90d7581aec063a46ed81c081c36071007250d4850802863c4613016315a880c974db081968082485514230183d82a1162f82e7231dd75b4861c061d030ec0fb23b5403e92198809f026a80edc0f1394b3a08fe447fa35d808d204590da301c081c36071007250d4853c300fab5aeb018e90c788c2602c62b510158e0c97459f219640d3c85cc4663816d80d38164a09f0caa21ffe0fba4200a198832588e3f4391239191ade06bc06bd835b80dbc0d9e047fa13e009b484d9441da7239e1a230dc1d8e07c007dd856f0795410010b9c8fff1e04a2a98154e0554055501d500f740f7747bd03dfc1e3486621db181ee54f2e8cc7033601a701aac3c0a024021ee13c100c1f022409d9511368699434d2a0a01994066913ca019d01a0e13290487a1865137edb96163cec82780e866278050fff07db01f700ebc15bc0f250400424023ffc77ce88a7022a022a811560eba03af23afc1d8c080604830ed5077e0246b5db19e028aae2ed8c1a9686a64665019980d320d2f1dca3b6087ff8ef5577b094941df023ebc76a83eda1ffe3bdc4bc92ef0ddecc3ffc779e12195daa07dc87ff81e490f22ed5277940fff1de78ef301f6c07dc38870faf03ec848643c8ce19976c678b21ffe3bc31db18ef001f6c07dc0add879287d781f642b761e467774bbbd47d7bbb79ddbaea5c0fb255720f208fab03ea15bb82e7231dd158e3ba11d4b8eebd0c0027a61e4d05ce463ba557118740c3b07cda7860774a85491dc8bb8f9354023f908d23b69167d06644665a19a119940666033481a641a5e0d4f1dca09d941e4c07942ab905ce463ba1800577c34f94c0aeda60802848145cf218f1167c8b3b42348170011fc86cc46cda1b391b3c8d6f06bb01af01af60d8706cf836a81c4c0e47038801b781c8c05cc463b218e916f405bc0248a325d129c8630044ba2efd08520bd609b1069e469f2331c1994066c033a2ebf8f7a07b0c4b7e98da1d6e8e9a4563a765820021201080c086e043781d080e8a1a0e2ab90ac70ae10b1e1da8239a81d0cec8a0902863c5d91a1490149e052803a901de00f6207b203da01988148e3b315c12255711a9486a646a7a6129198e06660334835b90cd80cea0334035bc215e06f212be078c9c12255711a9486a646a7acae9198e06660334813e00cd80cea0334042bc3c64eb8075ce386e7619276b763106cc46cf235bc1af60e2607238391931a49b684e78276646bb0379c1c2c0e4a1d7d886cc75b62712427d3afd9d802291c4b18a76b058b09b684e7804fa13b32746c4d500d764e4f3af61d6d8291c4e783ae24ecd06cc46cf235bc1af60e2675e10a470f7a07b0c71b68d9e46bd83919353ceb608034173918ee8bab05ff02ffc0c820ebf6c9d0522033127768240a1b440e20e37e1aec0c264da905fe03b001e180f6007de75b505ba75af38245d1a155c92bc8e4a8240a2e790c78b9e95d5f21778177c0648074781914148c192c471fa1c851c8c8d6f06bb035ec1adc070c038803678309405cc52d808fe8200a120575628436021c821dc1cae0e5e0735839bc1d0e0e8e1d4c39da9d54217f81d0c076003c301ec01ef607de1d4c399d8200a2e79752285520555815581cdc0eaa077b03d2c1e9c0f7603df01f04752607b64aae23529198e066c1d00044e82c504f182ba4ea1875123a8d58f28f8a9ce801ea00a44e9224dea17321df4b63404352bbf8200a2e79148c3a5f4257012c812cc072e074b01de40ef40ef7078303c380f14155c46a521a991a9e8cc70333019a40cd80cea03340e9a4135c84f808578774836e236ed0dbc8d6f06bb01af01c8e071003910a99c2e64e7f07462ba48473501de00f4c07b103da055711a948d4b43532353d198e0cca0333019a40cd80d06034c833a81a5e06687461273c13bb09d991aec071007250173154ce8e3f4390239191ade06b906bd838180e0c0d9e02c70e39c73fcc8621a948cc703363a029cfc0b9b8240a18f1162c3a2142920293c0a500752048d032383c2410af0c2501e3109f0caea09008c775d0a2292c149c369d536d013e0309432a85aeb035d86b6e31da173c8aef1d0123add158e2765152329b681d3485d80c25013e022b632a75aeb017311aec0e4a54cf044e578a089e8a4e0111974b423fd08c4e2e60902863c45b5817311c3c8e1f4388235bc0d720d7606b701b601b360dbb039086128233288ff462b37259c748e7851d74078207ad81ee81f5e07d9704939d7472b839781cd60e6f074383a39c1241ce90ab8058a235d39c7429201d480ef007a603d881ed1c124162817368e1e4388235bc1aec0d6e06fb8883d41ec1005173cb9971cce8e6fc73708aab02ab383285cf218f1187c062003e42a3f10b14e36a736039b4478701e29cd74e6c4735cada50f8d2da51f1f04ae1cd4877c9cd5a3a580898e106734a8f6b42c50a0b023428d76655539a147a7a16285058e1ce0a44399e0757382482c5339b85cf218f10c040c0707c72162995dce6410bfc076003c301ec01ef607de7049040042e72e5fd081204ae04af812c01dde0ef603c281e200f12078042910e60072203b9e0890cb8e080085ce5cb321548154e055403aa03bdc1e940f7a07bf81f00148e2d7f1c73213e01e348c1f13b2a1a610d328cc70665035580d60676e72ae38665cb00e5790f1407c1728d0f0e03df39469cac8e568728c8e9670490eaa7049077907a5b94585cf218f1186e0c3e031003d9c1f7607d64523864b10e4086b9038302cb9155e0ac70cfd85719c33231dd148e393d432009b68309438e6427c389c82e7231dd72628bfe05ff819041d7e15c2136d061281e4c84f871cd390602002120114feb911445381150115408ab024301014120c0eb743a729b68309438e6427c03a69183e0448052b84c091976065e02a284ca53fb0a55c06afa312d198e1aba721ae09209f026da0c2538e68240231dd14960a4e136d061286f96e39a0c788464132fa315871d88d76036a0386c0e200e4a03940173171e22825464ba14c0126e8659057b018e122ba703a0a622d440d07acc110af495b61c0e0e0e02c7059883a101d1534ec231cc9741205420826a8139e023f9423812461e9ee09225a617320da20710072532908d7e21b3995907068577215d909b284da4216020f8209412050e428e464c95235d81af6071006cf18fa85cf235b91af49b2546b7835ec0df40e2b0577215d915740bee177f06cc4367235bc0d780e26037e28388200a12051adc0d9f446b061113cf04f80f23076e42d48edb8240a1b440dc00dcb06f3838580e200e361086049185cd216f0983c29fd18ee8987053582a39247606424c2da3078137c30be0f28908c08a090849c4b2198856643e6e70fa8662159907a98200a2e790d740d9b06f701be41bee119949b1223fd11fcb88302092215c15d685ea0ac5040145cf22058083c0aeb45f7056c83310da8c14fe875805230e1d06a4889ef0587387284f534d2993687a983e601d600f52e09270ca23fe0a9c10064723a39290e4c8d6f06bb035ed39641989c31440f5980c25e812f6841608028a7f45cf211306d5488ee1b8a016207080382e44b30259c1d2c07790787027bdc28c6301a90c1df97096b6345bbf0d8f033f6d8965fd83841490d8ddf84d0626b75b1e01dd1110e383761b531ca1df50401453fa2e7915560556075503d2c0f7c09ef706b0c170cf0b76d8cfd8d8786c4a07b647b7a21a80b14c7c214feb7785c14a27bc6ea4704614fe84f61bfd0dffc6d3c380e1345010010b9c844e42230223c5d2c38114663835580c349942460d03599175e86691356833adc0041001198c0ce770010400453fa197826529ca406afa3599198e06690336033ac089c844604478d11820543ab910d40480424301489badc1001090085ce5beda229c08a808aa045581218100c0906029108f9033f60ae642b921590175e8d4a43532331c0ccc0692034e035580d620ab74994830d90c349a49449d0480453fa31dd6f088a4b029302938120e0c7b03d4a14886f2285451bda861286f9484f86be504815316a8410385a259d06bb096100922b218438803ced08d204a4046f811c40b989b5142dd0316c2c06b788143f040046b721ae91af4b38a136d035bc1aec0d7b079da3d591c7e0e4a0715831d90c748622062d898c42c068d27434a234a9198e0cca0333033181a2c0d3a06a30336c143e889e4227210842c12102a0b9cb63c1bbb2331c1a9436894695219980d58de1e23e0349e186c861a460d16439bbf0d8f04d0626b75bb98c84844f44ca51abe86b14663819981996ddda244e37746ed5066c0693b76d8291376b8673a33a9198e0666069381a99b44c2b996d7015ca2d28612a0a4437581bb32dcec3d4cdd65bb1c8739151e618a6e76266f1f0d08ff431d2dc955a5c863012d6283b82002dd082404dd49ba2c12051adc97b84940235bc09487bc20b9c8c7745ff02ffc1d7e061843562356d0ccc0669069503378341a2b9a080084805b9f2229c08a808aa0455b6a0890c8dcec67889c12640a8d7606cd81b641b760721047fadc9550768d9f46d3235bc1af60e1e03931664853fa2978910c29fd0a720b8609410d5f52e686b18200a2e794bb284f91697218e90bb00bef026c220ec261429fd18ee8a5704b5b71682de32c5854725dc4bc4429fd0b9c8c77430e018780c800ec603c501f0413de36e2428c815140b100a7f45cf218f16de4984a46b721ae91af4b38a06b7835d81af60f47471f839281c56051a03ce231d967c418ea14feb6b35b2a81e5109f021041354096743b702584141d81e710a343d1e14fe8c1f053789de82910dac46d6684005b6923319198e066c069382279089c8ae642b9220a8108c088f2ee136b5433301a241a540ae6455783e6d0800b6c81951840a8200210580ab2082e028081f490f388c560232016e84e7826da02cd261280e0c97b950770400444f2d1cc2274336c19d4bafe635c3e3e198ed016161c058907cdab6b07c7c1001113cb214089d0a466d450c774d8336a4863ba407c67c0862e0c85058a63f3359b4587368b840302419235c7bbc7a7c3c5d29ac044813bd04f80e942746c6bac0d76196021b801c940997053b062f80c640c6704db898112e3c29fd09ecda2265ee173a080084805b3fa229c08a80486075f83b1844ec8c5e14fe8c775b298d92d0c8007725b39a151467dc8cc706630d811b374d9bd198c8cc703362f399b3687c047c7c29fd6c088a861b2a8d991198e066c069389ac844f4100119fc2e1644db0336919b68cca033301a041a540ae6595189ac80814882e09c512394224122482e7231dd17fc0bff03208c73c30c44ca52484cfba14feb62c42a28d8d53dde040047a7ad8f06c4a8d2a43330336c089c84460ce0840a8663219a1198e06690693835581a9e704a65fad8ca1df4858a0efd31cf030d230d90c1c0c0f576d04f86bad361403b48d87833f6362503b62162876d417394d6426ab02b9222790ac8120d0cd90cc64665a19a133da8cc70333019a41aac06b106a7994282e72d7cd0b1435e747a7ad6c86c088cc64663819b01a4e0d560227215c90ac805822ecd04005afe2336d0ccc0d2a05732ca8c24da102a0800889e422729ac9088c0d2b42052333c104ecdee0f52d79e1e2e94d60224011392a84277a0d588d5b4333019a40ce40cde6b8f048059f72331c19ce0d5f09948d7751ab692ab03349f00990b061a824021ab1255606660487a19c92e8c38fd0e448d6f035e038980dbcca961a3c86904348a331c0ccc0ccf0663019c80cdc08f75ac7047c85cf218f13f3e06590daba2e39194e8c6602d0815e8177e8b2e4713235bc382c36280dc00dcb038803929ad6c35291a9e8cc70334819a19ba418f10b740c4f0e058173136aea825464ba32d8151e982209028a5f02a8a29e814ec049144fd011982854cefc6a828480453fa31dd1496052603a883d2c1ebe0f6603b4a27bdac541001113c844e441392c99aa703d3d0b1207a951000c8151aec0dee0390829fd173ca952063b218e91eac8c5b1abaa28dc14740f3b53d9079685cf258a86ab20f17427c0caa165ea3568079da319c132e0bbf45eb33b5820022e7966fa846c046d810290f588cc646330331c177e866c08a5022790878a2260800b550079dacdf508d8040a46632331c0cd842120c6827332c07169414180c7e43d4c10050832cd6a08028b9e4633818d0177e85ea02ba2213c2b64100109008a7f5a962229c08a808aa045583aa81d7e0ec6048301d2148c009ef1a9683ab92d28283002c4246182c4a729853fad31d0a8805451a7a01dc80ee00ed76a31352146bb01ae9a47c379c0e2011a145cd212050c78a76e48e6a1970c21cd1ec0ed88589076d25eb044002fec1902a3b391aec0721053faa54809f00edb463b218e94d6e9ba244438305c69fa0ecf428d01da114ec099713cf0b9e431502efd17de063004f3a4dc9151e0b7a30c50a7f451b828e869d687c107a3a1e71699a32051f37040145cf2d3891556055603df0d3440f6cb3c20ae934dc479bad238688407c642c49d599a6885a5069aa0798479fad334640a3e1a506033f158fc8cec99e2416244d0615f0483cb2f186bb01c8418ec863a4315018a0a05c29fd694087c103b9227bda60c17005cd4162067dc8cc706630339c2d2834b707c7aa0c063f23e6e0800b4a9020523e6d4400320546bb01c8452a407d25380a3399199e0d2b6547048049368487d24648ae6449d034a9121e866632b50a7f42e7231dd69148bfe05ff81ef80ee089ef1a4a8d2383e3416240c3086ac4bf32199824da5fa250609e0a2d2833f1427c0cec8793429fd68900ed704f78d1c926528d5f4358a331c0ccc066c06938332c68f2076c4b4a0a0c1a2bc10010b1226bb444f22b990ae4882a4d9b34574b4a0a0c00ed88589076d29add4400320546bb01c8452a40edb4dd12111868b68cc6433426805198e066906938353cce241001081485590cfd8ae69a28235d857801d2843b6213e024363b3a640a3b6a080286ba06dd837dc4d220412595f84d8853fa13d9a1fc1201121e858820f304ba140d2229462b119a864f0a8e8200a2e7967aa342b4555815580b1033ee46638331819ce0d5f099483dbd640a8d7606fb815d00f6c921b680733cc0b4a0cfc40b10d04214fe8c775a11230a82fa0cf82080085ce463ba30bd682e101f0288a19090be204c9432b33d78240229fd18ee8540029b029b867ac243e67dc8cc706630339c1a940d5f09948d00c6802a71443392199819b6b85a335aa2714e030b9e43cc23e194400320546bb01c840c748c7654a9018a81f0e8bbf463301f11657cc6be0902a830134727828200212010cd80670044f2113908f888f744930209c0842093a2289062a031426278240229fd18ee8a8e480f814b00c84890f45c325f382120b3f8dce064299d90cf11440028501902a35d81bee33c9141d33c882c401120242c113a09f03c6e09f0078e42c486585978c13e078f4ca286afc1be91bee97350df90401453fa2e7909640966074b01de40f1409ef19da05ce04d7413e00ee88588649f04f8668b0d4a067da5b38577215d96752883e05eba8328200ace94135e842c08250b9e4577215d9135e8abe02fc0bbf84d3a1351131604c63b25222946bb01ae92bb42c59902c10010ae48d27434a2331c19940cc6034f034e8167c88ef046d05710593435b90d748d7a46b7835d81af60e3f0725038ac18eca1e40c7517dc13cd32d52d1908f7539e8a1f8673047c85b382d7c16b6077247d5acb743e9410010ce00d27023e22b99654648e208028b9e44bf012f98fd434790d208cc703330331819ce06724e29099e177f0b9e431e218e918ec865210f20325d66b29e020834285e173c85d805eb013404d74a3882a8c2c3c33f6cd3e09028956025404918200217390ae48ae65978a1590082ccab20d740dbb038a25fb853b1317831e22a3c0a78767a0c7884ce0633828bd0dd48d6f036e038fc135c8c6f431401418974c10010802b32c0209210801336040a4517a22e92fec1001104c32d202052236823d41820c56c2e790c78863603190319c24a88c9743040bbf8200a1098109c14620c78b30b5989814590c640c97429884af8b2f418f1151e053c053b8325d11d6862809f186ca8517a28ad0c6c0a8f04d729ca8284c10982094291c47dc16f00c142bfe080288fe4dbe0215826847291181e680609f40a4602a8a61d195d415c94d5667ae08028b9e441b07bf82b0c10010b9c8b0f0cfd8cb0c4d5c26a60ae508ce02b0059a85b38748860b058185cf238981c5ccb06183e04ee49812341924784ca6198e49c60800b2a1196a8102911b40566059f2ca8034f422e80ab29752256a29fe08b208bb079d212f850b429d828b435bc6f7c325d0c5031be1b7e06e46503097e03150a16830509b7891a018202c0c2c3c33f6ca8e0bf22efe148c18ea085815da0d588666033921ec995998b785231d1c8200a120508ac045807650cac475b437fd218c2e6e0b740b5e02ae02cbd24cc4686175e92d11a950df7507b072152a506ba06dd81c5009b4a72509b30b0f0565057286632331c0ce087b2080084804994a357d0d628d664663819980cd206700665833ac08f8b28d11ef0481431e22d6cc44422e8116e49124db023de0d628d664663819980cd206700665833ad38a410d03d4426dc278416247c3421a872d412050c7886d103880420d16d40b6b172d063c447f24b890d988d9b45c5035bc1aec0c9746cfa56189908c979153c0a9f054d013e063ca31e74793a3a180ec0078603d803dec0fbcc93e644e87b003ef0c939153c0a9f054d013e063ca31e74793a3a180ec0078607bd84858bab42e790c78b22742ff030180c08064a074303dec64808a9b0841a1b451aecc8be148c048143310c8bd1aec06d106e581c4017368b9a45bd017000922894b02530279861943c9e080286ba06dd837dc09b285764577210b0e07c12050c78b21b45b502dac643c31e545cba1539905415401536320a172d31f9454d8c7a4841c12b00a4423fa1a940d5f328504140211040a970b2bcd45e282ebd4663868051aacc5460b14c8264f061c4250a0320546bb037dd847c39298f5410050df486fc46fd235bc0d780d7b06b701b381b7c79664b70104a5664a85008032391d1c948d6f06bb01be80e28a0e215d486fa46fba35bc1aec0e47080327aa86cfab238368ca1418eac10b026cc12050c788b6a05b583c180fb007da07cb217310b140e1e4388235bc1aec0d6e071331d1964909ea944000d7606fba83a8b17a35591ab68cc703348337970b412050c788662185a8c6b9149e0528073501de80f4c0f4e03d881ec81ed407aa43b52162809580a4704350bab05780878c46bb01c40173485c061953151186d0b9e58d221778177c0e8f076501f391dcc858a0256302c98b4a16281f360f6e076d21d640efc0e7707b783e680f980e7603d4812b0148e086a18c68ba8509f00f1e42240307c62f6113a14feb0a442a28bce50cd88cde4663819a41a940d5f06adb0b686832341d19940669069701a6815de6bf60b9c866c466da3379242c8cc70333019a40d2c069806af81aa81ab60aef13b2a4ca40c328bde62a50b9e431e21f9161e68bba05dd817f80c040c060603818101d0c074403b101ec01ef607de02ec8321c1f34877142560291d8a8430385fdcc36c63bcc4e010d42de642272c52808903c9e08028887027c0bd886280041242660136561b4919e0db90d6e4bdc235bc323a17be436e031d9141e136a0cd88cdb466f2331c0ccc066906630339c0d08069606a50357c1a360d5b057784ca460428fc75872a590810d430f407df2aefc0fccade544fd8bd885eac051e44fb0be081f7e850c07e723f3d0fd28fd643f623f6d1fbeb0fd04fd03f190fe487f447f5a3fb90ff087fa47fb23fdd0ff88ffa47fda1ff81ffc0fca46138fcb8373237391b9e8d6f06bb01af00d9806d106bba59684352fdd8200a2e7961c88aab02ab01ce00eac0f6f476ba12b04f548d7606fb821a85754bd99866cc3750958074903b303b691cb43095210730841700b0d897b3124682792152427a4100509028b9e431e2bb311cee8817020601228091830671cb50c77433626788a6ac112024f2844e4577a9c9833642e7925fe8e3f46b7837bc1c4c056c05dfa2ae82ba42e790e28072109b12319c2cc231da2c84650e0902863c45b502dac1cfe0ebb078303dd80fb007da07cb23b790b140a4705cb238795d701c420902b08e44ab812b009520ed703a481da80ee20ee603b303b691cb4049142c50367d0da28d6f06bb01be80d74071450753084183c210d80e5c0e6a073703a180e8c0e7656d2872c8200a120508ac08ae024701d881d94075943a4a1628148e17a011f704014240a2e790c78b041440f81040123e0e7743a203a3c102e040c0245012301cb4858a052385e1c2f40086a15e0223f911feabbf02bb235d81c360710072504685173485bc097fa2d1c192e8e3f439021c89421c065906b781ae40d7806ca0375037bc0d9006de023b215b108d085f8026c2141028b41005173cb0344555815581e9c0f7e03e103dbd0b1427aa46bb037dc2ba42e790c78b02145df019240f9c8ee642c50291c32588e3f4390a35bc1aec0d6e03880883c17368b7a32550481453fa17390c78afc54326019785ff68a4f029401de80f6407aa43b521628148e0c0f0297021a85d582bc043c6235d82eac955903880336919bc94d545cda33280cd205b606b38356c193e861942f110b69745a291c5fda858a03bf03e6810d42ea1427c03c79181e1756460f849c830ccb8097f2c1b911b948d6f035c838780da007244cc70b9e53b6217641f34886a17ef2bd896f34bf7179ccaefd793429fd0b9c866c466d23379198e0cca03348331819ce0cfe06a501a041ab60c0f02970be0809c894d5430ca271d178e10b6136d0b9e463ba18f15e3c8bbb03010301c0c080c9602ec8321c1f34877142c50291c0fc887f9178d821a81f7cabbf03f32bc985e72866c466f2331c0cd20cc60673819e819fc0684034b035281abe0d5b057784ca40c848fc747f781fd81fd40fe716f2a27ec13ec2f6217b32bda05eac2f8207dfa3f395f12aeaa460f062ad137c1866136c2f7843f121fa90fe20fd747ef0fda8200210050900843e043d8243d0814849c021005ee02094100509028fcf43f401fa50fc08fd643f62bd3d0840041246b725ee11ade094b070f0b9a975e8bd397af417390c348c3643061643855d8598115dc9c2f0d9d044617a781fb01fac07e907e783f381f7e98f9022121b050d848d6f035c836690cbcbd287edc120114fe888e092caeaa8200a3c9d136c170303f121fc40fe087ee07f301f851f8c89970266027e908248dcf435e0d77844f21139088c088f5d1906b146b3219980cd20ccb0675aebd8240229fd18ee861a461b226fc09c204e00c2e8a8e827c8640832540c76538b0b79118b48d761c752f1b5e1d066c5337266c9764899b0113c844e578a059084c72996a0d4c8d4f4333019a419d406685d7b0481453fa173918ee863c57742293c0a50077a03d521da90b140a4704350af015d580d7603c621c402eac955905cd219b119bc85c00663819a41abe06b406ad84ca40c849147429c03078195e861942f7164382e72b8045d98858a076d2291c10d42ea156e3a13e01e3c9756460f855640cd88cdb466f2331c0ccc066906af81aa81ab6132908a3a186517be05e117f72dac076d2291d13344ca51abe86b146b32331c0ccc066903360332c19d6089e4227210010900843e043d9793975a044e86b7835d81adc220f57810480483d011145d2c16420b2984a0920f2243e10d404f83a390a7f463ba5d590cd8866e46638333c1abe06912417262d4e8d896744d501db806bb023f911fe8e16070d81c40da141001090086a646a7a19980cd20cea03340243d20f2102a10f65dc20ed4077103b303b690b14b6b209008a7f42e7231dd5cce0baf45ed817b80c328d5646aba35691ab68cc706650333c0cd20ce703420357c0d6806880348833780c84844e4c5902a39195e852c049f890f853fa31dd1a9486a654310d4e82e721814184e2cc8166b8b9415cac936445b3817e81dac0ecb175f0fff078383ddc1dbe955c02da0f8b8200a1739173c8fff168e8b8341f6e0fba03c203d781eee0edf45d7a5570148e0bda05ef83e2d10d42e2d1714aa3891c8e8e4a46b7835d80d9806dc035d01c50277a88fe426ca2efd12fe64ee14fe8fff027c0b6d43c9431dd385a08ff422c8b849198e068406af8190914fe8a57170b233690cdc8cca066781a200d2219da0a01089e4227210f810f65e5e14fe866c06878227909c07b8a0b9c866216d222b685b560baf45ed02f7c5bf82df143bd03c3c0efc876642c50291c10d45cfe173c863c461f030fc0c9207ce47732a3e90b140a4704351b7685cf218f15bac8c9602ec8321c1f34877142c50291c10d42bbf15ef012050da2071005cda2e6916f404914c950129018ec88fe462d236690d721c725b8a0eda43d50291c10d42d2e46bb01b441bce0e16070d81c405b8e1c2d0edc1fb9827c0b4bc78f4120514fe863c42c50b6b1122c064403b52a6a4148e2d2e46bb0379c4e3484f803c62295c2eac866c43372331c199e185b4c4921a449674a14559943bdc0f4c0f7b03e003db91daca82c56652d9956cea55711dee07a607bd81f016cbc1ea01f1c07c8077d2d9787b7055707c34b5f50b9c863c45230b5fc175e955c05ef81db159e4984a4643035b9364a8d6f032c819680dd806f2070f017315a620b7a0c1e855182002a95c2e7410010b9cad5f455302a9c0aa80ed647b5a291c505e04015316a70b44b3a1db806bb023fd11fc9b46070d81c400f72ad4413c626d84198e041246938231c3c1015c20b9c8c77431e22ebd2ab80bda05ef82f780ed88a471697235d80da20e1b0388039285a621c2d0edc023fd11fc9b4602348b510192ead3f432a18858240a18f1190c05bc12d805cc82002100518ee863c464ba6d840ca804124321220980d60840a4665011190d8c13e00f1cabc32ead040145cf2366c1b6e0dbb038a01c844bb29362447f22efd18ec84f805eb0136110ac0a2a09a1040042e723ffc095c095e025881de01e0e878603c483bed1d96aa6943310291c0ca82cf21680a35d81b36072112eca23fd09f004590773a1405304896220902863c43688386c0e200e4a064ba16f00b98984b0e16876e011fe88fe42521d5b8240a18f13094843106b721ae91af4a6da06b7835d81af60d8f0366038781c7e0e4a0715831d90c748c975318816f00b989e1242440129008d023ee14fe8c7746a521a99198e066603360347819d406b1044f21909087c0a5712c08a8e9659216a0080085ce47ff8b2f512bc04b10783a2d7c50dc3bfa1ffe2867144c011f108b808bb165a23ddd16be1ee20800a8ba08150401453fa2e791ffe2c944257012c812cc077a077b81e111e1e0f1603bf2a19c53bc2bb6477d216280cc40a4613d5235d81b7609ae427c01dd114ae1791429c128d9564ac8b82a702a7c200c8e474725235bc1aec06fa4f030b9e431e23ffc56488ada15988a19c51302c72461f030fc0c920fba43e7219880b140c6e55df81c851f4c8d76045d8af7008f885aa0fad040142e722e791ffe2bef07db83d781eee0f9754da8aed9175e865405ed017b8148c2c4c454f8a3891c8e87244725235bc0d720d76036e01be81b6c06ba038a04ef509b28bbf50eb09c9409a08aba02160aeb831e2b0e1587e2c43063b238fd546c8d6f02df136a85cf218f10c520c4f280f063c54f6098791aec0e4a064baaff9352c2e791ffe0f9f445d811f108f285aa023483e9d53d82c1c4723a1c911c948d6f035c835d80db806fa071f836d80e2825d952c1031d9177e84f8055d2b7d82002100514fe863c47ff8325d57fc0c76431d298c50c680e27471521e850d7206bc0537011b00e100704020522c6c104c295342092331c0ad206b402d321700657c1005173c8e3f439021c891ade06b9035e038980e2c06fc05dfa2ae8189c2b4e15d70b9e431e2198857b08c9602ec8321c1f34aa9615df81f45148c08bb023e216a81f54abdc46bb038e8be5c12050da2071011030b9b95eaa1e9856643dba0b9ca9b505d7a2f6817be2bb6432a0aee90f54858a05230af011aec0de7138d213e00f1897914224019b1198e624a1bee880a0b74055c05cda2bb926101c4256640a4615ca29cf15d4c100118ee864246afa331c0cd82953044f21139081484e004df81110c03c2e7957322b9c46b7838fc18ec863a43148313c28160bbf4635a6548713c2e791c4c1eed22d3261e46bb039280e502a634f0d0b9e43e4a22ec08f8847942d5011a40f94a9ec159daade51aec0db706dd837dc0e2807210e9429608177e8c76427c017a817ac0aeb426c215a4268431dd0c7886d10388039280e502b62064ba19501714064242e62357d0d6285b60663819980d24069c14a9834d8156c0b1a164f04014240a2e7956980c764c56838fd0e40849146b781ae417160e060707838980e2c0b1b05dfa169915ce05690db385ec8200218f155e68c4e0328835bc0b988deb037d038fc0c74863405a301e8115d6846c12da05628240a5e1c44048d76036881c4017348b8a05c5a63782c52b2987ff81de01e0e878603c483bed0b140662110009ea950a00d7606fba8388200217391ffe29e255458ac4d12bc095f025883c1d0f0c078903be2a9a50cc4065405232a7f8200217391ffe2867144c0ab2c55ac0f8e07c5a3dac0cc429b5052302ebd17b40bde15260100109008a7f463ba3e1d1176047c423caa22d08d22ae85579a35bc1c7e2a140c750b9e431e238181c1e0e26072382c6c177ea63105a723138983c12050c789080063b238fd0e40872146b781ae41aec0e0607078391c1c9e0710058d8a7f04cba2d3a080085ce47ff8a779154c0aa702aa03ddd1ef60662052327fe83e00a7783e443ffc538caabe43c481f001f7487ce54338a6d40b14155c0f9105ce45cf23ffc55300fb7078383d781eee2867144c0a6d4175e955c05ed03e2d50608a4606b721ae91af48d6f06bb035ec1c7e0e4a07158a388177e9b2554f6031d943c80fa7431481e851f3e88db045d8479954b01989547c1e181ef60f9a54338a6d40b14155c1f1d29dd14f12aa2c148caa220ef007a614ef87a882002173954b8895e04af812c40ef8aa69432a0a1c10902863c543529cf00b740d7603700372c1c360e36072501ca04f0c8c9755318313c171c8ca7425302a5c32a2552e14fe8a574111063c463b218e9189e4bee0902863c45c502e2c192e8491462798ad82002173950ce2898152a22a98154e05545063040042e72a6d4175e955c05ed02f78543e8b1e02dd0a9195454047c545d25da85cf218f1546c0c76431d218a4189e0bbf4a05838991c4e8d6f035c838780e3c19260b990b9e471fa1c811ade06b90703038980e0c058e05dfa18a4157e2cba1ffe0b36130f216b11aec06a043880331c0b988696034c1b7d82002120114fe8c7747c3a22ec08f884795445a11a4540c8634079fa11b011ac040a54a9a331c19ce0d5f0487a190920f2852c0537128d8200a18e91c7e8d6f06f7838181c1e0b1b05a7a213c56bc100109008481431e218d00c620f3f464ba11b011ac05bc02052173152a68b8b0663977386b721ae91af49b2546b7835d81af60e3f0725038ad31ac3db81df60f8654338a6d4aae416281df607aa144c0291850609b2546b721ae91af4a6da06b7835d81af607c9471f839281c5608bb063b211f14c6205aa0f950481431e23ffc5326877803d303d790f640f6a048b019100f54a86714da855700f508662535304004240235290d4c8cc70333019b052a60cea044f211392ce0102a148c08661418235b90d748d6f06bb01b040de40dfe070f038dc1c7e0dfb138d22e6d18ec84f902dd0316908840aba239f040042e722e7918ee863c47ff8a4e5100e04040413011705130047c54880a54d198e069606a50357c15de0baf4aae0190917b40bde032a0a5a01f6e0f8b45230a0c11adc86ba46bd235bc1aec0d7b071f839281c560c975471070785dfc1005173c866214a803e381f0c8a4613d52a14044000d76020922efd1b7607210427031d917ac09ae427c09e983c7419b083ec16e84bf89a9e529a28511465283085cf218f1180e05d9064383e695060a94046b7216e80ab80d6f06ff0afb85230a0c11adc8d6f071b838fc18b431da08008b9e431e23ffc50b4288214338102908402898145d2a44051f285d9064383edd1f34a91a0aae03e39148c06621418235b91ade0e1e071b838fc17368c7642dd0c5a86a521a99198e06660336033a8113c844e4222010f8844c2e790c788fff061f030fc1f7487ce548001f2116ae0fa643310a3e90b74072148d18b9b9418235b91ade0e3f51f505ba02ae0b2e8523063987ff8a35451be155c07c5a291850608d6e435d235e91ade0d7606bd838fc1c940e2b147106c9518eca631131583e9d0b543e7e0c788660065f0c9786a521a99198e06660336033a8113c844e4222010f8843ca3085194283007c322d5816ae07ca43e4a1988148c2775445306ba4c3f035d80f948e4a02d50401844521f260802a850020921064106c041814180a28d45a4100108f888f753852108430aa339e0cc427aa5100035d81c0e0e0e03908291818ec863a544481638325c0f9e47c3a236816ac23de1176047c423ca2d5c5116846c079fa1988148c063409c4a7aa853fa31dd0ce0867143392331c19940666067381a101abe0688034818b485ab816a83e2498c51c8e8e4b46b781af01bfc06fe239f040042e723ffc12bc095f025883c1d0f0c0789077daa1405060077c4331029184f548d76143503bf916ae08bb023e21405306019c64e94a61e05ab0780853fa31dd198c8ccb46672331c0ccc0ccf06878347819d406b1068718b48200217391ffe0aa60553815501eee8f7b03e0284a941821ae925008d7603688392844d046860cc40a4650630480463ba19091abe8d664663819a40cd80ceb0b37889e820c88cf82ae0aee851f1b7c8290259694182838831206428200a2e7915dc8576455d02aec44602efe505ea08e4efc10064f4c04f81e3527fe1ed7220f42c501ae91aec9eaa09008494049305918240a1b4534f412011edca7bd07b5a9ff81daca7a35316a61291a4e86944695235d81adc8d7a536d0331c199406660725035bc1af607b84673834e819b60e3f071582279089c863a463b2223c0c4426310487a7820cf9c12014fe405704693a34a9198e066606738336c113c844e4447966f8240212050c788b5705ab01ee10f7285ba139e098791aec07100725017310b800b8b05c501245192e8492032609dc8121e86744675a33280cd2069906b31eeb910009ea91aec0721031d231d94f7027c945ab82d580f70a61e0f73048042b8234a91a56866606678336c19cc089e423e224984f62589a0802858a13d5235d80d749dfa14fe8b9e451b828e81e7c8f2f4633966185cf2987818cc07b845dfa22ec0c543cbe0da207100725099888d0c9d95089018550d310f6b42b8261294c5a8d6e46bd29b681aec0d6f06bd878211c949ae60d309d96162e25c84361048043582359919940669034c833ac3fde243e18ee869806af819090b827bae182e18660c7887100725180986bb037dc4d224ef60c602efe0b807bae10be086608250cc70d530e1e4388235bc1aec9c760c0a18664db4612a1aec987a09780a5f4ead088f022725039352418c464bc97408e6c12b02d2888821c3c871046b7835d81b3e0d9b4e3d0448060f858486b721ae91af48d6f06bb035ec1c7e0e4a071586c9518eca62b1318a70084cb829d80aa28de746bb036ec4d741201186c94d506ab24aac20f45a6e0e420c76530f018e90c520c4f03c02316c28160776446d823dd358691f00ce10d9f4368a36991ade0d7606bd838fc0e2807264d4f0d2746952331c0ccc0cc6066d841f4837c1b301b4c9c7a2f561ba614fe89ef44ed0e164e250cc70d2d040152ec0b9e826604128613013c113cc899a0c2305b04ce10e26072381c85353c12050c788a4f02940551825e0297cdbf423dd4e1411f208028481447f223fd366698ca113e91b23a5109974aef04004240222d808b8491216ec0c4f0b35262d4edc0967536649b4847bc12050da206e006e58379c1c2c0e1b0388038d84de0a6f30248a29e8ca8c1205091005324365063c52db21731190c0a7b13048b7f82402120518ee863c42d322d3d17160b8a062d81245192e849203260243d0c84860e373f06ba49b9a6c182002120111b44902247c102a0e04058c445304004240211f1116e162a2489084608151d1b06bb038580e2004014240a61284d502104047f26ccd11ac35b91af48d6f06bd838fc1c569a9e265298551abf0e3f0715a6369341844e8240a18f10b7498960ce8243e08008ae642b9220a898b49aad39488606340304004573267a82b942d9ce16c2d7d31a41590820c313c63b431dd0d300d5f032122e1c0c1c16163816124608008480453fa1018101c086e04378243809ec99e617140a7b03188cba85cf28ab517ae2bba1aec11cd4244098512e8419b119bc8cc70334835281abe0d5b3287066c466da337929aa8cc70333019a41a940d2a06ad9a02844da19b119bc8cc70334835281abe0d5b0994994392c888ff8523a21f86638357c994c19b119b68cde4663819980cd20d4a067d8356cbc842e6d44d02e6a1c7e92e314570c5602dd119d85c582e28410012460b9c8baf5321830d90c348c0f0240229fd0b9c8c7745d7a18300be209a7433e233ed198e066606af81a400c848a4a05258a8e8200235590d588cc703330331819f609a7426a22638b184303812dc474e4ba012460c74a63118ed063a53158c768231223585cf218f10c620c6643c106ba0c251d2885cf218f10c520c4f05dfa18c064bc173117160b8a0248a325d30840c4f23df0b9e438a01c840c748c7646331070846d21d78b4a061c83a5240ca090297871101235d81bce0e1b0388046851734893605c521b2829905518f7fa14c84dbc48d4b2143328332418f13a36055145338325d1c8ea59b1c95046908f5116b173704da50eb04d98311018a0189e0eea477f222ec280c32bd4be0925e0d6904004240232bd1ad48d6b435b233280ccc06690332019d00d0a068c033c8243d11ac04a04288a11e54af6842204fb21170205436ed2c9c13301334874a11760b570593211f1309a34ea11ac23de308a18f219ce8cea4663819980cf80ccb035325b38c7712f08240a30980da20dcb071b012450c220a7a09e30e3f4723235bc1af60d6e06cf83678da8435e925d82efe4ae88a7a30e30826081505ce44d3a96bcc9e412905c741001134e92d443db063c4368a36991aec0d7b08cca1c98f85c18f11b3e8da646b7835ec1c7e07260f85863886cfa1b451ade0d764b2b058a443f10614937258892c908ff836e038fc0e28709236f41206090299250231049185c302238250488a51aec0d9b0390a22b82002173912be04b030b71c2d124488fe831a136282002120114fe85390835090f827c0551853fa29b850fc35d80d74612a14ec28ae1b360df7445f0481431e21b440e200e4a0248a4b9c2e641b311b348d6f035c838180e0c058e0b33225b5107a18a820fe35ba1ade38fe090292e248d0a2e2c16f6124614fe85ce45cf8178049c489ee063ba94184a68074e425c088fd198e067a068b0357c4a76106752a1014050d108cca06ab894fd0c34a5362d3905ce42f20891061b433e81aae188048308996853fa419114b40d574c18248b853fa921463bc2e790c78a507128aa94784a3ea522047fa1b311b3c8d6f06bd838981c8e0e4605dfa18c03e1631da08c81e024d4e221f9274048185cf27bd03d861b98507b82efd08c21da94635139a85cf218f111fc86cc46cf235bc1af60e26072383918177e8c764314077f864bc93d85cf429fd173c8542054384ca51abe86b04663833281a1e0d17124581d3949d40a1f074fa40711aec06d11278892d447f4120508e004720248a84110a600549299b0481462d84d8927321b2506bb023fd301c4b9214fe9321126721508150e132946afa1ac1198e0cca03360343c19ec0d17124581d3949760e9f428724210264c9275152e04f8074d23038186c8d5646aba331c19940d1606af01a20493c074e453fa92ec1d3e8a6b495f0481480e235d80da2130645cf21b311b3c8d6f06bd838981c8c69061d3e8a1f462d868f4494a86540317092883b521b8c1d6f0c5f459b08f94f01419500c5c1da90dcc0eb792460a7f853fa8410385a08ff447f291e9198e0cfe06a50357c47bc074e52432451d1aae8cca03440295c0b9ca46613fd04814238047b4d23426d923f4150014dc064248322311c1aae98300a010a7f4607025d814ae4b020b9c8fff034e01a881aac1064061b22f2c0bc80bca02dc888fc164e074e4232075a853fa13d9232c19e81a2c04c90a1d0bce0a01244e03a4291800cc423e448bf227214ff05ce4d78a9154175e8d4a466383558186c84f808bf8e9a827c03a691836061a4356219980ce411ea0cc423e411f32911c47ea132911f69af1853fa1739487485450d78a13e01d34963905d7a42d80c348d564663a3f98240a29fd0b9ca41b0d78a8410385a065e0994a23f91abe86b04358a331c19940666034901a700d440d3e0353068a1175e862202b20420009228470023883a7d34683ade14fe85ce427c03a692c720baf485b02f6847f28cc7068781a480d3806a206ab01ab820c210bd430d245d10d60865e02a102a1c19941a2846830345c1a7c06a80313288cc310889bb13b70696034c0159015de68420b9c8d5f4358a331c0ccc0d270353067ac56fc173909f00e9a4b1c82ebd216c19e134230eae4d4e226682f00162045e2a33611ac08f5918bc1005432e966006b78786d0db8795e183e044813bf0a7f42e7218f11ffe23a6454308ea5155e055805e782f280bcc075a461b21d611aac8d574356216e8198e0cca03330357c0d100d4606b3819c80a0405b8064f811e80e9c906743a4211900ca808ff4366236691ade06b9072381c18192e862c0b3523a74477227691d20748913b28db00eb0a39503ad28e6d1aae8cca069d04961188c2c9a0b9c8c77483201869186c860e449b0b9e42dd08e191aec06ba06cd81c500e4211994c92886cc177e8c4f031d218c0ddb412050da2071002e62170046f81064091c863bc46de3a6a09028d5643562331c0ccc0696034c034a815de105d056fa3a69158e04f8075ba841096641739155e055805e782f280bcc075a461b21d610b740d57466501a200a02074e462b0119011fe859a48ae0d9a8240a89550d5886660339034a808f407484435061291d5c8d6e435d22b990ae48d6f06bb02abc0ab006cc0382838780da2075a43ac216e80b988ac7075ba2e2c092284620597a168847dc29fd0b9c8cbb032f01508150e05450994a88491abe86b043592331c19940ccf033601a001a4e069c0351035581a2e0cff118c221a81d5c8ae645e782f282094634a462c1a9c1d5d22f9056fa8c351aec1199431107f61164c0c560eb506d10388039280902863c47ff81d610b72059103ad22b1c0b740eb742e622e2817160c974248a313c376431da0b9c855802f301d693fb09a3d51328316cd1f429fd173ca2851159235d81b360714039088ab4177e8eae516e215080a8a13294358218e919940c5b06338345cd1f429fd0b9ca2c6454308b39179e0bca02f3030d91aae8cca03440140844c01d3a4572869c469d2331c19940d4a06af8355cca1c8a8008f40c0e03a4230d91aae8cca069d046654456062203ad21560593429fd45680748451b8690074fc88ac43e41d6a0da2071007250468544ee2e6a08028b9e435d036ec1bee071405dfa2bb90aec856a02fc01049107c13620b9c8fff0338219c50ce48cc70665019981abe0688069d035180d580c36483202f28179605e40833a16e40b2207584280819500eb4874e42dd13728200a89fc1d5c8866042f85a50209489d9309486ba4940235d80da20e4a08d0a89a03ac429fd0e90847a5138a1515109419c10ce48ce6466381998199e0d4a0356034ace094120543ea18f210d4887e173c84640d1ea23fd18ce78820ab0075a43ac216e818ac4672173ca20f46bd26c951af60c672d3d061a461b241900eb0858a0757268240c1c419e0bc806424593276646afc10050902939909b126c9511dc29fd1aae8cca03440295c4ff417391a1e0d560b02050186bb023f911fe86d102310231c092288df082505ce45f382f98d1fc15a82094883c11fe88fe423121a4847fa1188c9d412050c7886d103880392823428b9a45bb02ddd0f9c883c090297a00bc38880911fe88fe46bb01b440e2011a145cd212600948124626528d5f492f18ba910204018240a1be91bee8d6f06bb0367c0e2011a145cd22de8966421780864104a0e28072143d70481431e238990e288d6f06bb038780da20e4a08d0a2e6916f405bc08d1049182c8a2c990b6c062223610c0f138f098b0815131c2c8d0b9e49b1231d90aec8aee45f7017a85dfc2e790c788c67031902efd189c325e09008f4f075701ce4487c1e611e7e88bb317108ba0815040145cf2133813361b67177f0b9e425f025f9082c1205325411cd46bb01ae81b3608ff447f264e8436a9bf350e0a6038c8a412050c78849146cfa1b411ade06b9070f03868173485a4032c8b8e82a8a5f28c33c416c200c84382a8c335c42541205162e1b244978267611aec06ba06cd860a531be0d8b4be511ce8200a1205118e192502092124510ae0d9f4575235bc165662d60c788b7f307d1b9b090304014240a12451b3e86d046b781ae41b1e0d9602342205823b412050c78a17850968842009228d9f4368236991ade06b906bd81bc81c3c0e1a03930154514f6210e3013048145cf218f1184c215442520251c128c215d5098817311c3c8e1f46b781ae41adc0dbf037201c641bb4180e04db813c10a6889e642fb03218308c2e790c788c2602a8a6f3d0de48c8606b7836fcc624100509028c260248a367d0da086d246b781ae40d7806dc037901c241c3c06c406cb037281bbe0e1a038d01b84136e213602a8a29d814f604764214070193dd818460c788a8f108307bfd262a17324228a1064c0724084384c18f108c821254c92a84711aec0ca606ed85348240a12451b3e86d046b781ae40dd80e1e070d21198240a1290345c64960c788464029a2321816ec4ff20c788ca61083214d11c2e8d7b0ddd1b340c7909ce0a690a7a0ca881545420c1732379e8b7637bb1b280c791d73177f0481453fa122009241f04465d819780a840a8702a2815180b1020f33ed704814497824d809327ff63ed89fca0ff68802c413a20a91073083a041c8874510458f8f872d8822c3be41cd841163dae090285ce45cf231dd4164079847a781ce40c848d5f4358a331c0ccc0d0f066581a180d4c20c943110823811fe84600231024bc1f0e9d56062520b490168831908b28226080085004503227dd12d4050c026d21b710dbc8d6f035e0367c0d9c08ff447f26d39084004ba08150bbf45ed0baf82002120118eea08b4437021bc121c06424a078d5f82002203c08100ec60833a1d391abe86b14663819981a1e06a6413904614113048142e722e793108989c431102f38175e8bda05dfa823811fe846004979d5686cf235ec1c8c31da405a207f0e5888ff82002173918ee895e025883bbc1dd49fd913ff18ad192f04804240a1739173c8c77422c8118008c204980231024bc3aac0bbf45ed080f440ca8526077783d280f2c8f5643d62785040cc8c4a2fa91fd40a010c77431e280f40c848d5f4358a331c0ccc0d0f066581a180d4c20515024a188823328c7646bb06d5d190c6eca0b9c8eea079781e690f329e1d05d7a1560c77c10010b9c8a064280225783122850c0ff082ebd12ee040a42101e1b82e7231dd1ffe061c061d818780f3887d24f0c014010d12868a4333019a41a8e0d3b381b048145cf27bd03df81ff5031e223fd0d988d9a46cda36791ade06b906bb035ec1adc0da7072781c080e200e460c210154540268b7b0e210c978200a18f10b989b57432e077583dec1ab33c47048042e7231dd17fc0bff032081d081d7e061846ab2356d198e066906739f00847fa36691b3686b906bb0369c0e201842126f04600497875583d9c0bbf4633063a82e102b1c583412050c788e264713a7b0c1ade06b9036601bc81c3c0e1a0d9c08ff820021739154c0aa707a5078200f729d981e7d18560c850ebf03a72627130ac419e1a1e86884663833281abe06940994a3d590f589e142bed058a0fdba38991c4e87144715a35bc0d720d7606bd81b300de40709070f038680da20d7a047fa6d0847f47e490d988d9a46cda1b391b3c939946b781ae41aec06bc06bd81c301c8e0da7037b0379c0e2006fc072307e7c0aa29f2a42301f9a8240a18f1126c0a67097d85cc8240a18f10930092f02e626d5d0cb21ec736dd048145cf223fd11fc8460024c01188125e1d5605dfa7e051ade0deb037d038fc0ac41c1d0c750401431e235b81b3e070c0da30104910ac08570fb981731171c8cb6032c9c51870fa1c410d720d76037b037dc0ac42bae37e274c209028fff07db01f700e80075e078381eb81eee132946afa1ac10d628cc70665019980cf80cf6068b8332c0d4c1f1c079b270b908c0092f0e8d815453e641cb2423487c280802863c47ff8786d084008560473011c809b287a1436e21b791ade06bc06ef038ec0e44063a462d819680a228a7e4635a13a417b4132608028e264715a35bc1af606cc036e035e8f2cc1005173c863c454781968192e9c1e05dfa31d917dc0c4f032882bad383e24de08c20530047fa1b311b348d9b46cf235bc0d720d7606bd81b981c8e06e906f383918383415460c50325e0b9c9e0544d3a263809a884b8175f04814f7ea24bce17416287cdc3378a4ec6524200c17a863b47b74effc379d3dc08d7602300366c47fc110049bc700916f650361c8e9b2346b7823980d9823fa0b141ea60c58142a0abc2efe13341366080085ce463ba2a9c0aa80f4a07bd03dfc31582c1a14ae281a0c10533a080286f2481c0de787ff877bc0e80075e078384c843bfa1e2e0f5d27b0c3d9c1ed04318863a8f0727b1c31d410051c7e8e4646b7835ec1adc0d9e20690b9e4633072003d022efe1c4c87144715a35bc1aec0d7b036601b441af46d421ffe0fa74f33078393d268bda0f59277e0391429fd1ffe0c76431403cd90c748c5b063381e850a341ea64efc06ce847f211a43b38842002c4013443ae686bc037881bd00aa28a6a053f213a4394c8666066d833a82938421e08028b9e4f3f87a04177e8e264713a38ad1ade06b906bd81b300e3c0d7a047f2104908e40c6b0c750c4e0ea706388200a2e791ffe0e3f439021c8939000d6f035c81af027321b2507130393c0df808ff447f21049177e923402310215c1f3e85a905758f8b8200a18f1190c1e56471fa1c891c8c8d6f035e035ec1adc06de06cf0104911fc885609b31dfe0200a2e790c788fff0f19823fd11fc8461023103e7d0b520f8b4f1ea18e918ec865a0319017a80aa29d9c46f3a215c1aec0df715d70b9e431e22efd1c4c8d6f0379038dc0aa28c5a032d0638831e2366d27328d76032d11c08240a1260e17478603c281e100f0f8486cf0b420bd19ac8cca066d089e85cf223f93b1c1a6c0d99073c42d48e7b83cd216a43ccc100508249b133a2b07d242d48fab83c8216a478fc3d590b521eb21adc9b820d7107d442d487d0831e2325d3b648e4a4ed4a35d881843dad0f7085a90f7304004205225bc26a43ab90eb485a91d6f1def3a4d06300c750460047fa36791af60e463bef06bc3ae70460047fa1b310d9c8d6f035e038980dbc70923ba48460047fa1b311b348d9b46cf235bc0d720d7606bd81c301c4c0e47072781c401c8c1d3f3bb90c260b190b9e431e2325d16f61dd60eea0bbf862704528653c6db918cc4e663aac1d3f0eb727730ec7434690cd234fe0c789dc448182239c1aec0e1b038803928a3ec76a43b648b7b0edd2239822b61d7342e621af00e1c2e3a0802841246b7235e91ade0d7b036e038fce88418f1389a8c9742310391d346a23fe14fe8a36028e0f2b831e2118411fe86cc46cd235bc0d7206e6072381ba413f40c974314050a8200a104924d011da198e1a7218ee8adf4c762349d33c2865624f5040042e7212e012de41060802863c447f21b311b368d9e46b7835d81af60d6e07030383c0e180e4703880391808248c9745bd81731171c8c660ebaa18e1189e2c6e18cc0ad6169f040146bb81b780824899e09b30b9e45dfa70fd1c4c8e27438a238ad16f60d6f035c835d81af606cc070f038680da20d7a047fa6e8c47f46d185c7447c0687c1739175417f00f8d0b9e42ec074fc387e8c4e05bd87538376418e23900114a0653a4fb81c9c8e4f4394235bc0d720d7606cf838ec1b341b7c0e4108ff8240a18f1190c1bbc432d019640aa28de746f5235d81af60d9b0389023fd0930173209029bfa02a8a700811fe849808d0a35d81b76071439450fff07db01f700e80075e078381eb81eee13210e8b015450de48de746b7835d81c4c728e14d4743e1adc8d7a46b7835ec0db80e2b384904014240a29fd1ffe1c2e42300118409300462079b23e7d39c68e264713a1c511c568d6f035c835d81af606cc071f8377c0e3c06d106bd023f908249b460210011c80f42851a02c4018f10c748c5b032d031ad389a8a7e45ed0193009d272b60c7885880e2f232180c981c9445ed073240802863a471fa1c891c8c8d6f035e035ec1adc06ca06cf81b781b3c0412447f211c8368c1b9e09b30401453fa3ffc18b60c67063301e850a341cb90209235b90d708d6f035c81b301b2c701e08401ca346bb01bc014fc84e90e56823f90d9c8d9e435e035ece13411a418ee9c9f0e53219980d5806b130650cf7034619548e508c7786dd81c84e124332d33c867b6080084804b5b0102912de04d44bbd033ed121e8666044797d785cf22efd189c1c744e4004528194e93ee07272393d0e508d6f035c835d81b3e0e3b06cd040c011fc9b4618d70401471fa39191ade0d7b06b7038ec1b3c0412447f2239808e431ae08028fff09b124e64364a063846bb023f90824872243940239810ae06bc091a0329d1f4e86fc030282bac186c97da1f170401431e271350cb41c42047f26c9408248856031d21c890d7806de09b3063a42fca38fd1ade38ba173c863c464ba70fd1c8e8e4a42ec035bc1aec0e372f9712190f250d9e4e0da35ec723410050c788c974723a1c911c948d6f035c835d80d98071e035d040c026c488fe4d598c6b835e06fc847fa1b310d9c8d9e46b781af01af60e26036f03918173c9a33031d2136517de2efe1074158a189c31da17dc2bae0c12329e382c18f20c789c1543140325d0cb418ea0a14932313f50568169f1a02186d07c642c507cc855d841285bf059a82dc85928be51bee831e21c401c9411a20b99047611fd040142390215809e429fa0c7886cc46cda41dd1ade0d76032e0391cc22412051bce8dea46bb035ec1b36071231f51bf109c491cd8240a24bc126c5eba0902863c4248a473532540d9f48f5035d80c708d6f06cd81c241c3c08ff45cda19440b2c2dfe09029bd446bb0366c11fc89470252015452f82173209028de7038801545094c1732090291ab0ddfa35d81b361925047f2251c0aa28de646f521ae41af6070a038902dfc2e6418f11bce0e4a30d3048149b124e641aec08ff424c1b57831e2325d1c8e9b820e490481471fa1c851c8c8d6f06bb035ec1adc0d9f038601c401b3c08ff447f21260368c4ff20c3499e10b1597e685c38caf8200a215823b42db864fc35b81b3e180e092304014240a11c411cc049146cfa1b451ade0d76036601ae82cc0104a090288fe4366235bc1b3e0e0607078124516360b8b169d0d6f035c838781c344ff23218139a0b804c0e11fe9b7811fd180e023084918240a6d1c81841c8532548d7605bd01c405cdc35d81bce0e4a25d3063c4643147c88b50b9a8238011c8da1c297c0978142212fe104a08028481441d8118023da4ef608028481442b0237c09228498049786d5d1aec0dbb09b3063c46f381c401c94055148d605cc8d89863a847fa6d1847f4100509028491423b211801b2c98c108250470362904014240a2398d8b46c50209410050902863c4d93a162836660412446f82398092284980497817310aa2865c171d0481431e223fd11fc88c7023001245128e04a402a8a1731194c2dfe090297a03553138d1add0b17206504014240a391d1c94872646b7835d81af606cc035d0369811fe88fe4209211c408c0124608028e3f4391239191ade06bc06bd835b80dbc0d9e020921369107623fe09008a7f452d0407d0c480a1a029b0140108bc243e088c161209028d6e435d235bc1aec06cc0368823fd11fc8462023884918200212011ffe08a7022a022ac1d2c0eba03af21d801d8e04840d2983ab90b640a4603310173934d4061a46ab21ab1198e0666034c01a780d480d4a06af819c8175e8bda0d5306b100e909acc0d610eb78c5d229fd173c8a37051d03a7d0e9c863435011a9c35831a3714ff0acf167d16940d5e82cf835643ade158c0acf075ba10052f0e17a00575223f911fe841e047304128bc385e80355a88fe45a505768240a4d892f400d76047fa4685093047360b9c8c77462d817c8350c9a9c0d39869dc0c84864c3537058a0eb10fff075ba17100b0c8887022403a6927120481431e21b440dac0de7038803928192e8a7b05c5045180aa2984209230a7f45cf21d2131748a3a03a7218e91c7e872246b781af01c4c06de05dfa25f826d416790b80136248d18b9a831e2195026c48d7607250468525ce4736177e8d6f1c4d1a58061b269900b9c969d4cf28c7782e721d610b140c1a05d7a3529198e069c0d2481d690ab8178715dd05ce46ab2331c1a945a7610ae104a0b9c9a2d05d7a35290d4c8cc70333035580d6219f0186d0c774327032682c942e791b7607140390868cc177e8c670c751a26050f8e9f862b011900c7088ff4723235ec6cf414490a8214421ade1b3218bc2cfa173c84da45eb0c76853fa28dc2874468c2e64306833c205640ae506de435e072287ff816e4d0942e790be88b3e04c303add0c6808e7047f21b311b3c8d6f06bd81b980dd40e260723028bd177e8638431504fc82c90ab782b20adf8224058485bb0ca78a078d4a820025f991054227a0a6c243e1abe86b14663819981a4e0d5603530671030d4331919968cc70333035582e8030da1a4e8d2a4cf0a331c0ccc0d4a06af81ab0ca141201092809260b29061a463ba303cc564331933d2332e0ac82ebe0ab44c5a198e066606ab01ac4cedc1a990ccc06b131590cc725970d2746952331c0ccc0d5f035604ca430d42a3914dc27de205691eb11fd040145cf223fd0d988d9a46cda35bc0d720d7606b7038980d7c0dda06f381049177e85514913083f82e722b992ba215ca10f6089e43362336d198e066606a5034a8cdc4297c9e0c10010b9c8ae642b92411010540baf444f217c019bc92730c3504004240229fd0b9c8c774cb085f98186c861a4cc086639198e0cc60347035281abe15e442052120833228bca093282ebd0ae4860c0695219090a7460b20800921f421092328200212010cd806700693865b5089c889e423e215c9127c08460493114482e7265e015cc857245e5017c032d28cc703490ab78693a34a91a568cc703330333c198c15e4466d833982ed8227a14fe866c068f04a0c44f410010b9c8cc606a501029175e846c05e51232893682b991a4e8d2a4663819982bc88cdb20f30cc70333035281abe06ac328704c90a23194a0b9906b90e3d048145cf230980b8c094b0c38826dcc33416e82c64279909e28429112d040146c781b70c86c18690b9c8c774307030680c849064175f04c6175f0856082504814c92812451b3e8da646b7835ec1c3c072605cda2e6931e618f20b740560165f0b9e4c8f863c8240a38fd323a473a099c2efe0cb231ae080286ba06cd823f911fe88df20b10c3e061f86388240a1c851c8c8d7606bd81c401b3c0b9a425208fe8200a47351aec06c906cd836ec11fe903a08d104814371237191ade06b906cf836681bcc04914bdf88fe8240a14c831f209cf46e321ae41b340e1f081c88ff8240a24b8093408ff45cda468c6cdc2dd80b2c0c97432c8638856398e08240a24b8c4c4120118ee8adf4693a331c19ce069e06af8243d0c84846e03170b3f8c6a983b8240a4bc111fc892f0c14a18f11b1c91be435e032988f7452dc56fc2a98154e2b7e0800848042722271910dc26da0900847c447ba22dc121e88d70c4723eac0fa84ca6136e06e4038c9866835c86b886bb036eca65418f114ec063230dd08db0a23188c0e9108d730d508db11ed055c02dd0afb870f0b9b8321261f109008a7f42a0029b80a72627e14ce61ea0c1c190a14fe8c7743410357c0c848c1e029c09de8240229fd151c8a6b0537827dc121e88b60a01040042402229c115414020930181008a50401426d213650838402626aa31de09008c77429309f782402491453fc1001090088a7022a08f685cd22e6d171659ee2824190a080084804453822a84ff429fd13dc269a2f548b8b25010a8e452b8a7f85bd8ca786bb186d82402339c1a2c177e121f06f2481084650200c18f11bce0e4a0c26055186e70375c09f8145a0a58243e192e853e0aa311ce0de509e64278217d8308c33ac487c120523d40491453d04778be1c24f8195c601e18ee868206af981c8c05060c4c03c60906afc331c0cd8113a14fe8a5b045b8138911ec86814665067185330c97827c154b8200a10c4085c104a14fe8a6f30330e4a097391a1849b05518240a18f1126c0a67098385cc84dd053482300412863ba2b1c15be8d2746952331c0ccc0d5f0356019090c1c186a19941a2208028856021409e78333032780d202a3a080284514229210a0106e104a198e343e18ee86744675a33280cd20d0606b30190914fe8c1e22910c774447027690d048d064663833281aac06b025690d8e49678b9b8200a23f911fe88df202d0a562ff30c9745bb05cc8240229fd18ee8c0f03212357d1acc8cc7033481a0019d6090f421f0296c271412011aac8d5746638332819ce06810487a10f880441d081d7e12d843e821ab12fcc866602ac834a85734295c280410011aac86ac46ada331c0ccc06690663034a819bc5f3614be26de2fa4357e0d588666069515f6866d844e846f811284a742ebd1a948cc7069395f685371246866d810f844f41029233015ca18b44666090291cd46bb0366c11fc84a404a382e690aa2871246bd8dea84a385518240a1b301c3c08fa42520b9a835c8d9a8240a35b90d748d6f06bb01b301c3c06d1047fa5a545cdc23fd23d646860b1256fa0d7236ea0902863c435d24a011aec0b8a036883928234292e7092306cc46cda36791ade0d7606bd8391c0e200e462ccb040042402331819ce15290815155c24331552080105ce4b210135129aa861a44d3a2f2c0be22ebe14dc190a0df48df7437e235bc1aec06bc072381c400e44599614fe88d6029b050e82c48f6b8673a33a9198e0666033e01a982c84135219ce125c09230c0f138d04004205245112ce4331a08008480483c824980814846c08f30baf46070618853fa5d590cd88cda466f2331c199406690b3ba1a041ab6087b0b17a2a1c4e3c2279087c560214fe97430ba2a21ec113c866c43372331c199e0ce7067781a101a2c0d5f0348971d8200259e4b6d4332d2e5c8666035893298200a2e7909640966077d213610b6406dc46dda1b791ade0d76035e0391c0e2011a143911663853fa33190cc88ccb46672331c199406660667834780cf00d17067501ac41a1c0a8e44fb171984fb04ca42e322a3a183e186609008a7f463ba296c0a5c090f432122358111c0a1f465584a082e7231dd2e06050e450f2236c0bdc0c5f45fda32a80bc218660b9c8bdf0993066c43372331c199e0d5f034884ca454741001090085ce463ba5b6917be16df423601088089c866c466da331c0ccc0ce7067781a101a2c0d5e03390243d13ec08f742502287d19560b3718bf04004205213250cc88cca19ed04804b66a11b02cfc8cc70336019c0113c844e423ca1110124c1686121f04004240229fd08148cc643322332d199c8cc7066501998199e066c068f0345c0d620d0e044f24ca413ec0a8e42872249cb3c41739198c8ccb43342331c0ccc0669033e035580d620d4f026a24ca4175e8bcb186d06f246f3a37a91ade0d7606bd8391c0e4207122ccb0e2b177f0c1a175f0caa143f0cc70673890f82e7231dd1874061e143d049809230d6e435d24a011ade0d76071f8392825fe46860800846c046b0102922889674198d06744675233280ccc0d170343167c86632331c91ec1a101a2c09f60a1d049145c512e784c7840a846b11448b2a840086a525901198e08b725a10cc7021f14108222010f8487c24a919b48cca19dd0c6724390b5605ab8f9e864ba13380c64598a0b640b9b497f8b9a8637a18a85dfc2d9c118c23fe08028b9e431e212c812cc04b40284a14590c504d5a198c12e108150ce746752331c0ccc067c06658269d080085ce44c50431c175e92d4081508f7423e2235c98cc30385d7c173917ec4f1609008d4a43532331c0ccc067006751628863ba35290d4c8cc70333035580d6210610923118e825b040a82e7231dd17fc0bff0c33055915cd08ba02ac931b8487a235c47bc1001090085ce455302a9c1554073603aa03d281dac8f6b43dca15c11a4e8d2a46638199819ce069e066d8243d089c88d7049f859e827c078e833824830aae45824088c102a08008fff04150209c0b7216520bc830da0f5895f61ead0742039e239ed2324866c466da331c0ccc0d4a069505570ab0c100115cc85724ab0a15640acc4102080095e44663819b01a4e11f4444f22b990ae4884604150223c8a2412010b9c8cc60673835281abe090f49948573d19b68cde4a6aa19980cd20d2a06ad82b990ae4861a45e5017c05d7c1001090091f4444f211101274040a44150209c15cc922f08f505590815159614ff115108aa8186124e442be0e580748090ca5250aae4173918ee95a542eb02eb818740c3b032001d141d8c079447c7a3ead2b00866c46638339c0d3c107c446b82b1c59f429fd0b9c8c774ac5a2ea817560bfe05ff818040c820742075f817401e4c958043362336d19bc8cc70333019a42590067206ad823dd0a8a18662ae60f4f039c83dac0ef80eae03e221e392af68cc7033601139113c907a0222821ec8a24120114fe8ce706778243d11ae0a6f0447132682002553d0e680751077783d281e2e87ac47ab255642ab815614693a34a9198e066606630336caa94173915cc857242ac02b2c5d7c173917ee05fa175f040046a52353d198e06690336019a0089c889e422292288a83a2fdc0bf4154042002173912be04b00773a307c089004ee4227250383414504466d41001090085ce4a9403c680f208730074d03c7d175e8d4a43532353d29be8cc70333019a41174066c0675019a00814844e4222090f8200212010b9c9519455302a9c0e6c075402b82349d1a548cc703330339c19b6427e0800848042e722ebd1a9486a646a7a331c0ccc06690336019c019d4066808c9042bd114e045408f5040042e7253a429e295000a7aa2a98a79410010b9c895f025801e01158e0c1f0224015c909dc923a1a4f14e24a75215600890487e09008790474d02b1c0ae48d274a508d2a8a731219873da4649158e483e08008480445381120903c1d680e7812191e3f048046a521a99198e06660338033a8121e88d708f50c1f1e2f066c466f2331c0cd20d5f06ad938b83140ca782bc058089eb22c382642531a08028b9e42590259826b41005173c946b42a902aac0aac0e6e075503bd81e9607be03e08522c0aa294b52959132949210d27827d0526c0f6c8aeb4a3aa1bf10c6406bc0391063a8a53a18c80c68149b0a3d87b6831d21c890d7806fc05758526c3db4331c0ccc0ce7066d8243d111e113a0b9c84f8078da486517ee05fa05d7a35290d4c8d4f4663819980cd2066c0675019a0857c1bc91bce8dea46b7835d81af6070c039081c48278605cc431d218c80c682e3a192e8b7b27f90aeb437d237dd1ade0d76038613fd831e2309816f40b7b064ba391d1ade06fa038082bac2c6412050c7893fb0a2422dec09300b8f0a280502c26c48d76072501ca8192e8cba49cd02e79271e8b9e45f5818e91c7e8d6f07030383c27c24d821af635ea08028b9e44b3012d026d2933d447704f9c37441005173c863c4a1a212c812cc04b409b4a23b827b68d76072504f991ade06e8071f814250c500c974319063a8200a2e790c789415471fa1c810e428e4646b781ae41aec0d7b06b7038981c8e0da7037481c401b3c041245dfa173111940c67047f824dd08380a1743140325d17144e5a280686280a05863a88a106b1866506818336089e844da331c336424dd10fe4f7a173c863c43190319c192e8bbf4725235d838a446650c708d760319018d01c36071005c705cc85cf22ed80c540c764200a38fd0e408d6f035c835b80dd20412446513a2831e235b90d748d6f06bb039381c944ada1ade06ea09a0218d028b435bc0dd0142616ee0b8f058d8b4b8613024dd088016321b2e0dd70515a14590c6823ae0802848145cf24f3112cc04b4099ca4da5166c08ee268b040145cf24ec915560aae02ed13c4898411a182fe0baf89e113bc85bd0f6f827c812f00aa28de746bb036ec26d43dbd16f411a145cda35d81c3e8721035c84c510c5031da0802848149c4218c82714849809d0a18a80c70907e4390235bc0d720d6e0374810490982285e26c48d76038802e691714139049cb223fd1b3c8d7b0723063a8267018e91c7e8d6f036501ba89b0c2e79177e8e2646b7838fc31d44ca461b446851aec4d8a26f2137245cf218f116f60c974723a39291ade0d760374038fc0e280bbf43151352831e2319c26e48b7b064ba4d891aec392a0c7891a145cda35d81c3c919946b7818a01c8e325e0ecc8461047fa4cf5218a366a16ce05b20ed907210c7508eb0a310b9e431e21b280dd40e470394823ac0a308c9742fb0cba83190c9783410357c2018190a08028481431e22dec09300a1742608104918de86ba4319035d81c94325e26808d6f03740387820724cf60d9406ea04758a2b8200a2e79096404b40a1104014240a2e7909640966025a01e050c68051643752375d1ade0d760374046850930142214fe8c77465d90b782e104a0826ca35bc36e418e1144c142a09ec29fe158e08d702b9248bc47bc22dc23e42b99245e11f211b408ba2289099709e10aca08150cb6171d0c2606ff81c60976c12011abe8d664663819a40cec0ceb0487a22dc495435d86fbc2e2864bc23fd11fc846125cd0aef160d0b0f056384bd030d418f118ec863a43288196464bc331c0ccc0d5f035601909181e30da1aac8cc7034b01a60864423fd23d640ca12fc2efe182c2bee1af638ae18ae0608194f0551429e0c9785bd8c9782380491836e04da823091ec86b786ea883b88fe82002173918ee868206a502ebd216c0601092e89de82e7231dd17fc0bff185f04b909a90b77092311d6186d0cc70338047c835e071182750a8e85cd22e2c248c357c9234410c340c10842054120114fe8ce7034103528121e90b605379241861b249206abc1ba10dd28d6f035c8367c1c8e0de60841924986538c97852d8a8e861b24184923431dd254492ab061b241841934127a2519048043562356d0ccc066903390337808f88926113d0480494ca41851aac8d5b4663819a419ce0cde213f0480453fa31dd25188cc706738357c121e86424537841e91936125b0cdd0a7f4336034781aac044e444f230d90c3484ec02708a8e820024554205435b90d748d6f06bb038781c9441c62484190a183e044802c4011390b0a90570cd906691ab712221ab7068206a5042d84ef4331c6ab41001082c082a023e247cc44f41ae10d72365a1aec383a080085ce45670211c175e88f746a52331c338410884edc1248487c333c0d222a3a14b6243e1ffe0d3a06a3016e42c8c18f11b3e8da646b7835ec1c9c072608030325d0b78329e0a5c190a200c154619940681138d0c0f0c85093b151d040a4235090f86638d5f849d09de82052235c08b4243e0ce023de19941ac20a5c29fe198e1a0a183e48de082c102a161e186a183c190a0ccc1a9a173c85e924530589047ba2b9919cc8ccf1a570589030d223dd23ea1ab20bd4329e10f6102a13de29fe098204c00a690d5b4227219a466f42db8495422dc487c162423e891f215cd099f0a31058924330ac70ae5109e0856842bd0cd88cde4663819a41a940d5f06ad9147866da47502b942ebd198e352a151c85380c8511f448f9847c853fa17390b1211f443362336d19bc8cc70333019a41a94067206ad82ebd216c047c42fd0151430d4199833941624227447c4339434a90ccc336e198e345a0c14329e0e222e6e1aec06d109230d761b37063c46cfa36991ade0d7b0379038780e4c055145cda2e690b7846b2090284a608d5a15450b780dea45cda35ec389415c90d5886661a5504d4461b233ed0ccc1ab20af02bfa208412460902863c43688379c0e200e4a08d0a1245173484a602e301545194c325e1bce1546236215460902863c46c5a36391ade06bc06cf8391c0e220491464ba17185cd435d8363429ec64bc46651aec4686173691800afd065c192f0481431e21718094c0c9742a8a391d1ade1bca1aec1c420b8c325e0e200e4a08030b9b86b786e4833102e6d0e208d7603908c768423044e853fa29ac146e287e10b60430082504004240221b810de226a14fe8c774830842dc61b4120114fe843e0487a339d198e068006ab02719150e30da218c37fe0b9c8c0e060782ebd1a9486a64663819981aac06b108309067853fa4184186c8618432f042d920ce86a6433306b18723a35bc70f42e790c788e0607130391c0b1c0bbf464ba18a418ec8b76059721c810d721c1a08028e1e482b235bc085c0431218905ce463ba3319229a42b60b9c8c774673a4279198e0bfe05ff902085cf217a063b414e04edc4184861c11c40a7c253a080090050901066619970480453fa173918ee866c466d2336d19bc8cc70665019980cd20cc60673819e80d040d16034b01a600d480d4a06af833b81a8c0cfb03508356c20c210d9086d22eb81874061e063f83b18174c0c7a08780243d222e854220f1096a105f040047ff843cc0814887a0887216a40b880aef20bb0a7f487c2296c21ee0571420023ffc16de092a44158116808901078453fa3ffc0a8a061405ad2135013be859c050f84ca860f8618820023ffc082c0b6f12550445060f82b288644100109008a7f4241029bc111c10e8420110d68240229fd183e0618430d2277913be854504dd8135009948aef050fa12782c2c307c85ec1001080c0745218704004240229fd18ee890f4537822382166040a4861a31fc183e09df421202bbc2c2413104d3c1ae470fc1ae4374c35b82094173918ee90bd45ff842d920c8190a14fe85ce463ba18610c348bfe032f064282e7231dd17fe4236080085ce44af812c04ed41001214241a214fe85ce463ba3319199686684663819980cd20d5603588353c8494120120f2107a121f0a7f42e7231dd19ce8cea4675a331c0ccc066906ab01a981acc106103212197820c8061a460d8baf86952199819b64212090087b0121f048047ff81eb8487c1120227412050952095709230d9f46b7838fc63b421ec44f4120120da31de111c113a10f4227a183e186a0d988d9b46b7835d81c8e071008030b9a83148bbf8200241b083441900487c10010900886e0437889b882f040a8240231dd090c190a14fe865e03030c36853fa32ec183c186a088a113a183e04480b0b08fe447fa2398118e104a198e1a62173c8e1e4388235bc1aec0d6e07130366c1b760bbf447fa40f426cc173915cc844e45e50186113ae271a0ab42b9a1994355e1ade367e175e840a46a7a19a433441005133c0412441d84da824c0b9b86b7835d81adc0d9b02092239847f43928200c40ae080286ba06cd8104908e423fa0d8c06d103880114908a2848145cd22e6d1296049a09230d6f1add0d560c310a7f452d01468547410050d740d9b047f223fd08e408c608250481436e21b791ade06bc06cf81b380922847011fd0a7f429c030784efc266c209429fd09ec138a200218f20814890f4665a1998675432fc0cc2325e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21139 25234 == pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21139 25234 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 6 (by decide))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 2 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 3 2 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩, ⟨(sz.scIncC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scCapC 18 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124)) (b4 : f 4 = false) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b116 : f 116 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 32, 45, 76, 79, 90, 113, 120, 169, 193, 206, 232, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b16 b22 b38 b39 b45 b56 b60 b84 b96 b103 b116 b124
