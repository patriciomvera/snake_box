import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119309428007061)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 14698127515) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 88859811084653856798556166)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723179) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702322573477) (leaf 131779851142528144019587220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 101717107859607) (.fork (leaf 135802102669463) (leaf 105015642841239)))) (.fork (.fork (leaf 100617327796375) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 119311039013061)))) (.fork (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 112713566560397) (leaf 121509793849485)))) (.fork (.fork (leaf 121510062301381) (leaf 130306155323589)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 122609573945543) (leaf 131405666967751)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 134705007239381) (leaf 121510599237781))) (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317907527)))) (.fork (.fork (leaf 65427317907479) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 119311441748119)) (.fork (leaf 122610110881943) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 119311441666201)))) (.fork (.fork (leaf 119311307448473) (leaf 142662397308512430458470552)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 122609976598687)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051105)))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7718330403)) (.fork (leaf 6644326435) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 1908841) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4309257) (leaf 4227341))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4243813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4505991)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4473273) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4538823) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4456913) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4588009) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4407803)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 100067638165556)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179905a08207c1736179b0f1d8232414e21f5d0fb28fd84145609f3070d85c6c54330c93190cc7e0c17a522198b1585bcc18552c1984fe831e42f721fc312644a0662c5616f3058d4806618020ac904138289c3c4e179b052d8356c17b61e3b045d8256c59c125e985b88c38273d30c1305c2830d42ede2ce9063c85ee43fb23ce90bcd8349c45d30d830f514f3a6699209fc9674c30043f32179905a08207c1736179b0f1d8232414e23f610515827cc2e361f5d1eb4c214c17a52d69860082b2413fa0a210fc08d9245d523ea905c285e142ede0daf0bec87b442f7208790598821643ca216f912d485e6c3c761f490704832a43e7608bb042d8296c1bf60a270b428d6a61b86098292d4c2b242e7609fb18d4c32a419aa0c849f54cec446c512ea9860082b2413fa0bdb0bed87f6c2f36085b052d85cec2f760d3b0fa48232417e20ba105848382414e217b9043c8327c19521f430bb88207c11b21e651fb085d4c18561f250b79858aa6c530b310bc889b242f720c991414836bc2ef209cb04f98386c50c128298400835442ebe2611050d8386c123616f304f982fcc15e60a6b0f3587eac2f020cf50b31820b42d9a0d5d0706836326d93179b0f1d49b26180209fd05d0828e445931f491e64c78ec5993179b1a64c209c49930d8304c14e3262f3609fa9464c30044b120b411d88832c4166217ed05f685e442ebe08df13088286c1c3616f304f98372c13960a2b1c248a9246c930a7b18e08e9262f36173a9524c5ee4193220490bbc836bc3eca1799040f4e12619b217d91b7885dba40930c990bbc836bc76123f610bb7829c46de208c9066c878ec5262087892c4cd0842fda175f13088286c2de60dcb0b158f0224d130c0104fe82e142f0a176f06d78e78476120b4104ad8356c3c4e28d1063c821e410b21fd904c14ec26159217d90f68821e4166228d10f288209c144e179b052d878ec11762e098fa48d8261c120ca89304c29442ca20daf0baf85e147b813c0984fe82e6c12b634210bcd8356c17da1e3b053d8789c11be1f49146882fc418f20879066c8dbc42ede1fd905ec8b78413060c9f0f3282964103d36f185c28378c1a093af1860082f6c3fb63f810bcd8296c17360827069d879ec51a21f490464821e43f820ba105a04edc6180208ed0b768c44468420d5f05ed85e6c104e28d118b8cc6844e420b409f38c25747422213105c285e142c6a0c350bb7836bc73620ced057685bb4622208df0baf8357c17b61fdb06a88fe042f360a5b0fcc8209c3cf638111468821e2736308010f7e827741abe3b310b7982bcc103617811fa887eac10d60bf30bf9837ac1236089b057e82f4c1ba60abd05a982f8c4e631f8305894ecc617561eeb058d85e3415fa1e9d06e94d4c66ea20b409298c2af411bd3931853d85ee25263179b04138a3424263080113e885d042f020af30b798382c3d960bab1a1889d4454213431857685bb46222085106af8fe0419321f990bbc836ba4fa30c0104fe8f54417b61fdb0bcd8296c173608270f3d85e1c168238d10476833b42dda08df06af822347f0228d10ba6821e4158624d1851c8260a71a32f5115084a34613fa16a305518260a7ea30af50fc64bd4646a227509ba8c5f642f712751840087e3441220af50bc048d4662a21efc9ea8c7bf4622209dd06af8fe443f1a31518bd587eac10d609f305f985fcc15d60deb048d8226c19261f830b3182f4c1a7a0a350b7e4c1461bda16630baf4fe46100220910bc08370419ea1ec10baf8ea4419a23991046f896461bda3a409cc8c3834157a178d05d585bcc14d6096b056682eb275230b310658835441bda0daf046f85de41c1a09cb0bc6827cc2f5520918f7e82bcc2de60a1b1388c210c19253b118f68827445222176f046f8b4461b960de30b798e446143608929488c3344642131118476833b415da08df1d2085d7a4c23166306494e8463e462a1184ee8357a64231ed104e885dbc11be341186f182c12482317d9043c4e046180217d10bec82cc416820bdb1bf0c5e6c173527e185648294418420b3111f0c2dc41ba20ca896f0c336417b20b25064f4e78618020ac9053d879ec12f6179b052d8796c1736173b0fed82cec63822ce18fa48232416820b7105288c3861952176905984fd86193217990b628207a4ec30cc90be985f743fba0cfc91b0c7dc419513d61840087bf412220d11164087e14574217810579837cc2de60bf305d58286c3f1637a10b768328c1926084306ae87e3250c31e6306494c186199217d30619828cc2c5137a1866485efc1abe162895d0c20043dfa0c75053a8297c107e34011ce085bcc175531a186008b28411920d3b059d8296c3cb61fdb0fc382ac42f820ccc9650c3004178208211c50c2ac44c420ccc9850c2b2415620cb104a885b441951272186008c4843e920d3b059d8296c3cb61fdb0fc3832c41b4208cc9890c30043d4217a11710c32c4119a26218fed8e88614b617869510c300417b61e3b065887a843e91342185cd8316c2f360a5b05ed878ec11762fc18fa48232415920ab1065887ea42ed20ca89ee0c2bb412c60c929ae0c5fb413ea0ccc9ce0c5bb419460b8c98e0c300415921e7b04bd8296c3cb61fdb059d87d2411921ea1070482cc43f520ca89c60c2c2410721f490bdc82cec3cb6097a9ba0c30041736177b04fd82d043cf216390f68832126a8308c912a0c27f43c76093b0bcd8216c104e1f5b04c18303418413a41860082b2419620ab104e882f446883165104a88e10616820ca9062d8810614b608ba9fc0c27f417b61fdb0bcd8296c104e1e7b063c85ee43f8616a304c14960610020cc90f6f822fc2dfe30809f40c27f43fa617a30631827e412dd2a81860082b243d22099105984b20610020cc90617858bc2e5e30818bc0858a41be60bf30fc54dc0619920daf0b37858a2560309fd049287f14168608c504c187fec3cb616269480c27f41736165b04ad85e6c3cb60d5b040387fec3c4e08c504c182d0c1049340184008332415e60b8b0bc0834fc2c51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23390fc18ce34103d22cd9fc0831e462220a7b0bcd82e6c7a9a17ed0baf8e6343dee09e90f1a8598c569b16ab064985fcc1a353d4d8600832c4156209a105a08a53614a23dd506d74853618020ac905c285e142ede0daf0bec87f64734a3f81063c829ec2cf6179b042d82e6c2e760afb05a08294416620dd10f828b992671b1f790bcc836ba7b1b0b410628832a26b1b0b41052887be2731b09dd18ac4a6361abe16ed1a1a87bdc13d208dd1c8682c8c661a08010f7e822ac155616ab0b7982fcc2fe60af30fd58346c192608430fc68ec3612c208e10bc04cc3615ca1e349186c346c3c6a2d0d8bf985aaa6a1b0ca906e8896a2721b09fd05c285e14186a176f06d782c8c4aea17d90fec8e6945aea0a5111ea82b2413fa0c130b3e82cc4156217d106e887c1451ea179b0b9d8311c104e0ca904e68260c172a1ef9057d85bec3df6085b052d8356c2cf608c7046d8351c18f21fed06a185d0c1842086906564a3d6159209fd053d833ec18f20df90f7c8350c172a0983065488104144d2d7586008fb5413f9257594da8c5d4500a17b898bac300415920c130b3e829ec3cf6179b052d82e6c15b6173b04fd87f6c198e0b410f6882cc419623c0506a8879443fda0ca906368218417e20889064f85d4c1ba628190f924a6d615920c130b3e87e6414a217b9053d859ec3cf6179b042d8296c2e761f5b057d87f6c198e0b31055885f441ba21fed065482e543ff20d2d0b78830827a6b09fd04c18b514726925358bcd82f6a726b0ac904fe8260c734a0c27051387b4410b60a5b0598837ec11761e510b7c8c6a2686b0b891cac82574754a0cd90f918eb541b5e1785194c8835459aa174112ea48f5659920bda9eeac5e442ca231c513044975678f239d58b798a7563cc60a1b06494875651320cf89f6ac2d0412b60d5b0f138932275ab3d1514028bd5414a220d5166ac300413fa1fc3051c831e459320b40906ac304c7b4a3ce897aacc9545aaa0b311cca85dbc3fb21f0506e889f925aab09fd05ed85f6c3fb6179b042d8296c104e1f5b0f3d831e43f863ba504c14c956180209fd114a85dbc732a0bdb0bed87f6c2f36085b052d82e6c2ef60827057d879ec16820979063c828e41bf2259586a18260a732b0b31055883344120a0dcb0b798286c11260c9318288378c11bd22958600827f4182617d90fec82d041736179b05ed829ec19f60d270598831e43d461f0506a1837e27a2b0c010564827f418260b850bb785f643fb239a51332837443e0a27e505a082e6c18b6179b052d829ec19f60d27045d831e43d460ca906a187944440927e585288d5945dca0c79053d859ec3cf6179b042d8296c2e761f5b0f5d8331c4b092ee584fe8c3942f36175b0b5d833ec3e8e0df912c28350c11760983052d8289a61cb0ac904fe85cec104e0ca904c182e542e861ef913f08f5962df62d65852d8236a6acb0ac905ed85f6c2f36085b0b9d82bec5ccb0ca905ca87be24ccb0c0104fe8ce9416820a51059882f6c2fb61fdb0bcd8216c14b608270fad879ec13060c791dd2c5d0c574b0cf106104ce9618260b9b1ed2c5e6c14f60d271174831e2734b0c0104fe87e6410b23ea585a08ba96130636a584ad8356c3c4d3aa58f918b894170a17850bb7836bc500a24a5860082b241826167d0bdc829ec2cf61e7b0bcd8216c14b60b9b056d85cec13f61f5b0f5d87f6c198e258505a087b446f092e259bbc8d2142de60af30535825ac4a8a0daf194c85ee414f61e7b0bcd8296c1736173b0bbd827ec3fb60cc70f3c89b141662168512d485e4415c6095104498c7162ebe0e1b04b1827cc13960cf89362c200418020ac90609859f419a23b110be883744168208df065485d0418a217810558824343fda0dcd1efc82b3415c617ac96a2c2f6c2f36082692a2ca01418020ac90609859f42f720a7b0b3d879ec2f36085b052d82e6c15b6173b04fd87d6c3d761fdb06638961416823b111bc2c2cc419623c050f288354419521fed0704831b410c12585860082b241826167d052889f8416620ab1041085f441ba21fed0654824b4172a0c689a42c300415920e0b0f658286c11260c9305718298c600a28050bdc829ec2cf61e7b0bcd8216c14b60b9b0b9d827ec15f61fdb1e028ec441ba20b41065489824440b0b950ffc4f01615920b3104c28794419aa0ca89402c3264567130058400836bc7b82175f1efc85ee419321779149c8280410a13df9860082b243fa60a7b0b3d85e6c10b60b9b0b9d85dec13f60da70f5d879e4150a1685066a824d415aa3b110654832cc16820c5105b8822f418d137798bb78bce42e822bb906d78f1e42de60e0b0f658286c66b208931ee0898242f720de30baf879ec11be0a5b06f6889e63fb60ab09e3cc20043dfa0af30bc08798c19262499048d8790c17e61fab06c682c843f192bb98564829443f3217b9053d859ec3cf6179b042d8296c2e76177b057d87f6c12f20df9059887be414c60cd105ca8324c19520a1b05e885bcc11be0dcb1a084bce67c720c99114c836bc56731799040f88ce63eca0853169cc2f4c3d8a25398b8d827cc1455293984008f9c43e8231d89f1cc2004180217b9053d859ec3cf6179b042d8296c17360adb0b9d826ec2ef6082706d382bec3fb60cc705a0825e414423b111f3882cc4196226d906d78c7641982229898ecc20042f0216e1176cc2bcc2de6080a936cc2b2413fa1fd30609859f43ca20d51065487fb41c1208610b46821b413060ce90b6a824d419660b6304fc4cd6619321f9906d785de43ef2096304284e5661646215894acc21e462b3364919cc4856613fa2d69104c836bc2f0a329919cc831e42f721fc3162cc932468b30c0105648209c144e1e270bcd8296c1ab60bdb0f1d822ec12b6369899ccc300415920a7b0f3d825ec2f360a5b0f2d82e6c2e761fdb059d8da6616821f49046482f044bd13299864c88a663cc624989e4cc29ec10f12c9985cd8d2662f360a7a924cc7de41926289984e5827cc1c352099860087bf473c239e9100c8b0643f32) (ReplayFast.packedGroup 6 0xa5b0b238316c3e5a0df505a04bb4e18020bdb0bed85e6c10b60b9b0f2382d0459a70df50b2887cb249a70d451c69c228c115d28d38554832a261a70c011a108c68416812f538bfc832d41bf127538fcc831e276a70d6115a9c34342f19335385f987a6a46a70cc90b7487ba42c5135539cea82e2a4aa708cb0ff9831aa52a716a11ce04c54e3d323e5290a9c31a419513e53855582fcc2e961723055c4e94e4f26091a9529c5bcc14d6096b056685eb258a716f304f98332c139616790bbc4c14e13e61e6a9029cdcb417d53f9386ca831a25f270deb06e989e4e17e61f1a9dc9c30742e392b938bfa8308267270d1b11c9c5fcc17d53d9385f9837aa5b270ab9069087ae24b27094506a285d6253270b9505fc4c64e1a8a0c7890c9c33342f360d869749c300415921f1f1b818217a55270cc90be983054142a0e15048a8285c122e1637049b8363c2f1e0a5f0b2f87b7c17be0bc913018ba8c12463463061787e1472273de30600827f44c2608c906788fb526c272e5d05794984e180209fd0f1d824ec2f36085b05cd8209c3eb60b4104c18a5343e86174319f1830826fc70d430ba182ab277c70c011a2082b2267c70c0105cd8f5f27bc70a2106728eb8c11da0ced046f82744111a396315b18591449c6176e9d71cec4413fa20e30b2285dbc49c622c89a71c2bcc2f0124e385f882c24193e0ad910e14838e72c617ed0b2685d7c7cba2d6315b1c7d2410c21e3b0bcd82b6a5ac70bf105848930c193d39638600827f454420cb10bcd87f6c104e0a5b04c1834ec2f0e17430fa485e8416993463860082b241a8a3af11db88a344104e0a271a2c85e6c14b61f810f1d8a884117626890fa485fb476220e090baf82cc468460ca89751cf30c144232a306178351452b132a38564827f43f0a37c3064f82c243e921e3b069d82cec2f360a5b0f2d82b6c2e7609bb048387f1c104e1fdb0fc38260c6b82175f05768228c7622086104468323470460ca91a1182cc4128a3cdd06d74d08e2f221e51194e4e08e3fa6167d0faa833a418ca1f73063e4df0e12ca22c30fa482fc4114621c3056c85dbc2c8a2721047685fb46986175e90e1c2004164a162b0f1585bcc13e60d4b0f7989b7245873cc904fe4f30e13fa38c3162c4d30e7cba24c38ba987c9271870d850b22825141a8a176f06d7830bc608616d90b9183394180209fd192185d0416820b9b04ad85e6c1ab60d870f138260c6b82175f05768f372648708010bc082bcc2de6080b06a587b8450871e990f5c4c10e180209fd14c1878ec1676179b0f2d82e6c104e1f8705a08260c3fea35c1193e8333253070c01056487d2411920bf11c418cc0c164a0c9f048487dc4195208bb052d8316c7af93883860082b2412ca0b65064f8207c6e0709090bb8823c470812b039d24832a2660708010b15824ac2de60bf306a582c2c2f9636f1048282b441c4217230b5c4980e18020ac904fe833645afa22fd103e836142c8a094506a282ce42ede0daf0fdd821ec18f6179b042d8356c3c760d870fcd87cec184e09870fa482324168209830ffa82dc474fa0ccd065482fb467b922fd84918a3f45dda0c2f0fc2833946b7928fd8600859141a8a0b390fdd821ec2f36085b0f1d87e6c11923d7d867882d025afb0c0105d087d243c76179b0fdd8209c40fa164506a28bb741a713a7d9ae08233464fb175f047682fb412c608df1b788378c1b96215d0f89481f65dda0c2f0fc283394114635bc9ddec2b243e9208c9048482dc419512dbd8f1d87d226b7b271d0f7b8d37417b617db0fed85e6c10b60a5b05cd85cec13761fbb05fd8241c2d0e08270f5387d6c1a7617870600827f4447a1fc312f687d0c2e86353d0fa488fb4174217389a9ec30041592095d0f6e8ab74193e2edd05a082ce4529a1755061088f8447b9223d84ee83004159209fd0fa48232417420b4118d08208416e20bed0fa6832a41c4633dd868487a3247bb0ac90fe98592411e20b710fa2832a43f4a0ce90fb982b4a5dbb09fd1b6ec24e4499126dd8b5c8907415712add8ba985c9450320dd29e6ec258c59bb1e99124c4d3766222211d114e85ae415720c99132e8bf34100217ed05f685d7c11be341d04908f974164a0c9f0f1c85dbc5a2236f090aec5bcc14353e5d8b158b9762de60a1b13084997613fa1e9906d78277468b2098306008f67416820a510ffa8e6542ede379d0678823226f3b1e3b049d85e6c10b6173b0fad89f827b3b0b9b0fcd8316c2f36085b052d878ec10f608bb0b9c8277447d9269d8f8487b743e912a9d8baf8ca7657da0dae914ec5d2c17e6091b06498598c3cc6175f06d7882762fda3f1d86a882ac25e3b0bed1b8ec5f441961271d8400827a43c6a08ab055585bcc17e60af30ba585ae4523b1e610fb085e02423b0c01051082684196217ed0baf8d0741572174b1e0ec2fcc123626109a0ece0744c21241d866085e02703b0801050d8246c2de60bf3057985d2c2f020cc10b5c4afb612c621d51ee048fb615921f4904648242446c125ed84fe8304c130609a3041385e6c1a4d2eed8600827f41a462bad06dc87f0c51a23f8104138789c6222179b06ad8256c50da256d05c285e142ede0daf0bec82d0414a20b3106e887c1451e9256d9ea685fb417da094d0baf8237c2cc60c93050d8346c2de617f306e585aac70921e351a2c827a43ded286d861a82b941aca3d4d0f7b8327c129a08391a2c4aeb6429a3b2d165687d94103e31ad063c8e63415ca1ef698d6c3264755a0a590bcd82f6c6222212c9d56c27f41736082712568260c595b0c3906b28327a495b0c010b2c829641682081f041c87994193d372d8bf98346c4c213b2d9166832645b9a1ef71de68c444725a229906d74e4b62f32081f05ae88ce2425b09fd04c18789c1ab6095b1ea685fb417da175f046f8598c19262499050d836bc2de639a506e58e1225f9b3d4d04ee8d0824f9b0d5b04ad4ef3613ba3af095e6c296418b223cd84c1828e416812dcd84f4833743c6a0cab0555827cc17e609cb0f8d82f4c3dfa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39c69013c5bcc6b8d3fc78b3085e025f8f27c70f7e4df1e1a121f4893e3c2e0c3e253bc78be98af1e112633c78f71878ca478f0cc90b7e8b71e13520c489ae3c5f4c4b8f0a9b0f194e71e6536223b0bc88dc1c2cca1eb504da834d4688e0e0f04f48951c2ca22633169d8ef8c5da60cb1067f833441ba20bef06f187bd4628e0b4d0666828341246089315298286a4a8f0c010fc08991c628f095d06a8898cc12de233b067f4991e12a22d3b1f3d830041b42247b129a832c2688f0c010bf28279417ca08af042f87c7c114620870f7a82774710e179b05cd87eec13f62e870fc08c61c5a760b4c98c3c30041b420951123d4ba1e18020b410b9c87d44150a096f05f78f21e192a0c55056c8c54c3c69388786098361c1a4e355a9043c8d4c17160d511c6d4dc1e63760e0f128388d4c17160d510b79825bc1436345a9283c27744d760c010564830642ca20951173d8801c68420b41151085e6c2e760ca91850838243fb61f49052d834ea400f0b3506a2859141a6208af05f78f7ec124623fb8f7a833327bf72861050d8386c12360d1b0b79827cc17e617f30fe5858ac1396174b0b55885ec2f361e3b046487d2417e2277b054c8325416ca0ab90bbc820143c69277b85a28b5ec5d260c55056c8259416492d7b851082c2410be0c55056c825944385217b923d8f9ee3dea0b4c973dc300415920d870fc385e6c3cb60b9b0b9d82cec5c120b40923dc30041592167d05cd85cec13761fc705a0832a42f420c8d0446831f419d13dbb8f5e85af46c7535bb8666823243f0e29bb8f2d82cea637709e91f5d486ee66a60df29f5dc92ec6d752ebb961d82bf26d773abb135dc354412dd3abb9e5d88aec4e7608ae915dc23945c353cbb939d8e34a59770d871a5dcdf84168124bb86a8825bc4e7608af191d82bcc2de60a1b1e0d49cee1a8a2633067f833744677225b1e9dc2af415f92d3b86008361c2f0e179b052d82e6c2e761fdb185082d026c7716290f198312c3fe6099a991dca4741001223b9f2d8f56c77b52c3b866485f4c17160a9b1f8d858a260770801053082d842f012fdb9b0482d026fb7164713edce9246c653bdb8f7a87cb42c8e1e470bcd8216c1736173b0bed824ec170e28db07078d8cc1562080106a2822bc11461f610f3085e04128a0af31c6dce75412dd28db856482774169a275b17adc2fa43fd20ca893adc30043e9208c90bd08f5f246b71e730f1a4f56e3d6a09b51cad4d56e13460ccc92adc59cc3c65395b855885f6c10b61e4713994f96e7f362732972dc216c1275365b86e9821cc3c653a5b857d8216c2cf5325b8b9188a6a44b70beb0bf98346c68b70d2314304916e3cf608789c2dc9c8461a5285b85f585fcc1a3628609fcdc591c3c8e179b042d85cec2fb636330558825141a8a096f14cd822ba7337177104644a66e11460ce5170d4866e10921e69057e4ba6e18020c79043c8316410720b40994dc31845e35229b8f7e837ac17d60bf30bf985d2c1a361eb906218324a7e370bbd0f194bc6e18020d11058885f8414220e0f045782d0411ca0b9b0bcd82eec19f62c1b04b785c8c5c372861048d82fcc2e962842950dc2fac2fe60d1b1e0dc5c8c50c12c1b86a8825141bf20bf904ca87d6260370c010564823b419da0aed0b76833fc1afe087f17658d8cc79d6096f06a8825144c6617e105088bb4c168208b105cd82f442f360ca9067d8a64a79d70c011835831841a220b110bf0828441c1e08af05a0827a411ca0b9b0fcd85e6c10b616470ba38eccc159237b30b4c87ae42e960bf306f5889ac17a20931065485cf41159226b8bb682db4197a0c4d059685d743c7a08fc9835c20044c661eb50b228351417de08af1355820d4146a235305c585bcc1a961ecb0b918832c2d321eb90fa08daae3cc60af89355c300419920ac910958bb4c19ca3b3316a585d042d320b4105cd87e6c2f36085b0f1d8591c2e8e2fb30b9885db477c60a6904748fecc7795392b8b14859c41891312b9b648232242570ac904e88223416da0b470bcd82f6c3c760d870b988254419520a6906728ff2c1246202b8f7a85d327f970cc9100585a647d963bcb870787d843d720d4b0fa585bcc2fe60b8b04c5858a42ce2175d06244fb2e1c123fb29765c30042e761f3b045d85e6c10b60a5b0b2385d1c18b62cd31c65c2d0413a2088d05b64832e2dd21ee9051a88d4c4b020b8b0b6c85bcc46970d4b0f4c82ae25a970801056485f4c19ca34f310058bb4c4e160cd1069882f4419520aa916c585e044b020af30f79837cc3caa16f304f982fcc11560a1b05e587a6c3c6a1e3304f185c4c16f20b0496c5c5f4c2db21e6107078ea2c15720d4b0b7982e2c1b960a9b10b94ea2e18020c99054c87c7c2ee22f0b0bcd82e6c16820df50f96830845aca09469785c78ec13ba08c89385c3004159217310b288ef8c16820a6905cd87e6c2f36085b0f1d85d1c2eda08e91d058798440e53a0b840085f4c2f0225810579837cc2d2a16f305f9822ac3d363cf29005c200419920ac90be98288413a2088d0bc082db415e60df305a385bcc17e6179b045587e2c3d360bdb0b988254419520a690b1485a5479e71e3504aa878ca69e70801060085f4c49661781051085b645da616b906a587d2c2de617f305c58372c1536098b173982d042ca2173110b9cd4cc7ce709e30f194b9ce15920b9b0fcd85e6c10b61e3b0b2385d1c5f66176d0b988ef8c11d23d331039c383c7f6709dd0fa44bece1a6227329bd9c300418c20d11058885f8414220e0f045782d0413d208e50fcd8216c10f60dfb1e5982fbc2c8a17d10b4287a142eaa17389e59c2004616617811259c2bcc2de60d4b14214c2ce2db216b90fa585fcc13163d329399c7bd43e593b339269898cc1622172304574f4ce1012175d04244d4ce19920ac9066882f442e0a0ca90f2a82aa42c513633901982b224c670ac917e982744111a0b6d05a385d1c2f36085b05ed87cec748220338bf48206419512fd3860082b245da63a410bf48206477c60ca90b9d822ec2f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe15048a8285c122e1637049b85e3c2cbe0adf041987bdc1a460c931b098286c1c36091b0b79827cc17e60b8b06e58242c13960a2b0f3587fac2e961fab0f8d8bbbc2fca09e505f2830bc193e081f16f7ca7bc13321eb9046085b1253df08010bc087b647ddf0d99055c4bbbe10021efd11b7826341a2209dd12b78aa4c68c60c2f1e6e8dc045f5e0bd3137b82df42f021f911217828b41a421e43055c48dbe1abe396f061782444525d256f9f178b1ba72df08011bbb899bc2f020d610486823d47381266f84008338419ea16c10fc682df414592c6f9e97826345526372f06178f3746e023ad717d7c200418021efd0fc98290c2c8608530f5c82ae4103e0cd906908265415e217811507823243e821e3b049d828b42f36085b0f1e82e6c158e0dc70f8e82d04183a0a8d148885c2456c5372f86a28ebc462b228c918c985d0466b13d2f86af87d7417a6312f06178a4be1a8a298c9897c7bf42c8637769f17c200418c20d1106af87d742f1a1f8d04868f0be19ea17809617c5e6c6b1d342f85ae880ba485f1efd0f5c87a643c862e4e9017c873c19921efd0be985f743fba083d1ca787df2479f0cc90b1482e2c189616f30ff98286c133638a690e7cb33c3cfa0d2306498a3dc14361ee30b798366c12a60d729667c348c40a628ce9267c20441bc20b409467c2af43ef930cf9ec987a2a419f0cdd057287e243d160bf3048d8d93a569f09e106244cd3e18220be105a04f53e18121f8896a7c3004142217e105a04e53e40a609eb04f985e0c3cd617cc9727c7e441459364f86918324a4c9f17d304b582a6c3c661ee304de87eb2589f23f70b918ad32489f16710bc04e13e180209fd0522831e410f21fd90bec8a49a4f1f1eeb1d8785e72571f173b06544ce3e10b61e5b068387fec731d358f85fd8241c731f1f450bd24a63e18020e110ff082d027d1f288f06174ba3e17360c5b0bcd8296c3c7608bb134e8f23e5eb60ac89647c923c691f0d2310294923e157a0b5d057e4a23e11460ce5064988fdc5a1a0d1a9b87cf83c2fa5270f8f758ec3e2de61f6a9587c7994192a1e349187c35747a753d0f86548216c3e75350f8592830da4a1f0c1914c64e43e10b209829487c2444195d310f98ac8843e48223d269f07cbfdc3dd52e0f8bf28d83e1146162e9307c803c11913a0f854c889da541f08f10f2c8249411922c0f972d8301a681f0a5b0fed4903e16ae17110b6b4a03e108e0d5b06bd4803e69761e3a9ffbcc14c1c352ff78b7982fac153617f3068d8a29a67ef1677183048fde199217d3060a828543c6925f786d3832ca73ef0b5d1d5b4a7de2d360b2504f9878aa7def36f70b3d4bbde148a32769b7bc216c180d26f78b7a82e6412852af79a2c8a34265ef17d305c58312c2de61ff3050d8266c578d28f78be9878cc4c22215d054d4bdde2de60d9a9bbbc20043d720ab906908cdde19c2178091bbc7dc411913d77860082b242f621fb10ba485d5a52ef09fd0f1d82cec2f361e5b0413825ec13061fd9043c4c9de17b20878913bc32543ef13c778bae82bf258ef08f306594d1de1622164e923bc31e474b61ef8943bc7f6c5fae0a5b0fec8916a5f6f36330f2882cc24f6f0c010564879441952173b0f9d822ec2f36085b052d829ec1bf60c5b05a085f64464e1fb8935bc228c1a5d3ab7857e826f4474d32b7969b88272456f0c0104fe8d704199a08cd04c1837d4151a0b40905bc5d8c10b20c791d2d827e24e6f09fd04c188a9c406e0826919bc216c3c8d3d3784de8d71a5a6f1fdb17eb8fa9c14b60a39122d4c4de13fa173b045d8ff9c2f360a5b053d8289c18f20879042c89342586f09fd0bb187d0c1bf1383786a88f89a506f173b1ff3880de2f3617d91e4c4bf5e13fa0bdb0fed85e6c14b608270f3d8935c13052dd7859e85eca6baf0afd04de88f9a73af3bc7054d8266c2de61ff30f758312c46a63d3a9d6bc2d7417a52ad79c0b8d8cc742e0b31122b82d7471ad24d7842c831e271af3f5706de82bf4692e23969fabca55c15fa09bd11f38d71c1a4616f3058d87bf4692e08930589830d464312957856487bac472e16f306f182e2c15de37a106e88a34a64af179b04834895e17b217b89e2bc31a41276085b0f5d4915e2c6a2353142bc2e2c189616f30ff98286c13360d231de34ee5e1a460bd3061a8ef1a472f0ac90f7582fac2de617f305c5829ac12d60d1b056687eb41b7a37a10554832a41ba20aef05c28bf1c11253497866482b242fa60de30f7182bbc3c660dd1054d8266c195216f30ff982aa43dd60c4b0b14836f415f9391784f182554160931179b0b82b22422f0ac906a8879446c2f097f0faf832a2742f08ff066f859fc177e3c179b1988272582f17ed05584d05e19923dbb0be94e05e1b7e1fbf05af8805e6c6625909ff3c30042e7608bb0bcd8296c14f60c5b1c9348f9e2fa62227050d4b79e2ce60afc9af3c598c4ccd25e78be982e142c6a0afd0b398fb9e17c61e33060d827cc2d353ae78ba285b1255cf0a1b068d85bcc2fe60b8b05f588d4c2df938e79fb382bf42dfa093d13b34fd9e17d617f3068d8cd9a4ecf2c3b0b798286c66cf0b230b3182c4a7acf093d161d4b59e15921fd30be882fb415620ab50f7c87c5412f12e6785df85f4415dd266785918324a74cf09551533c7bac2de630a69133c58d446a633a704494d19e11da0aed0f98832c41aa21f5f1b194fe9e199217d3060a83854122a0d2315d64ce9e42ba0b8a91d3ca89c15fa16fd06de8f09a4b4f1efd0b1a87c4c1706089290d3c794419513ea7860082f6c3fb6179b052d82e6c3cf639269153c27f4734a0983063c8d264104d38a78be98a29e678e1f129853c5f4c19960dcb054d829e43c6609e306824ac9e2d9a16f3053548c9e2df20c849e93c31e410f21fd91cd24949e16220c3e9c93c9d4c1681292785a08596413052127858882ada7c4f363305984b89e162209110bfb4989e2fca1ee50b7b4a89e2fa61eeb1113c5bcc4b8d3c27866485f4c127a363a9213c2fe4126a1e849413c21fc2fda) (ReplayFast.packedGroup 6 0xa8b0b5e8809aebc3171d0f7a87adacbc30cc906d482f341a7959e1862588f1c2c5149e1856085e02e3c30beb175d5478614b261e1861c8260a83c31ef51e5f5fb863f4a325704035bb862ec23fc6a770c25e43df176e184fe85c447aee1e3b049d82cec2f36085b0f2d8209c1b8e097b0fc38227418f208790fa68330c1c460982a270c22e4db4178e1867287d943dae08370b8885e647aee2c0f0fe25fd86111a09d117105bd86180209fd058c87c642f1e0c4f04a78233c2d9e1703060c85c8cbac22353172e82e2abac370610b569a5842c9e2611050d85bcc15e6428137105a586f0c21791040087bf42cc60c93050d8386c123616f304f982fcc15e60a6b0f3585d2c2d9a082d0f2185bd4c4c3265f0bc05098615920cfb057d9b1862f36085b0b9d85f6c8741646186498ffdc105978618609825141a220bed28305c18640a65da0a830c2ac42fb6085b057d8329c3df22f530bca8238aaf430ac906668e2841b0e17870f2885e6c14b6173b0fed90e8619527da185e8832c2bb4339f705a75b6861b9a4081045199682ab430a6d06745968616ba4c20a2d0c370c3f860984acd0c23243e921f711b045c6862daa0cb2a8d0c2e54c3431f7120d0c5cf418d17ea1929c83712bd43176304c15ba8613fa0c1305a6833342f860b4304d15ea863fa60da704338b1da95433a491e475ca861a2252a184fe8304c128a0c1906a885fb4413a0bdb0bed87f6c2f36085b052d82e6c2e760afb069d85e1c2e4e28db05a683334116a17c322c08268ace43170d2390c27b416997b2184fe87f4c2f461fa304318318c12061f0314135f4862f3625f6ae90c300415920b9b0b9d826ec168224df06545e4861c3e0af104645a4863c760d3b0bcd8296c2e761fdb05988334455ad6e21850d8246c2de60bf3057985d2c3f564a20ad10c260c2ec61ff8a510cdddcc44216b8a910c2e5419516221840087bf417321e4314a985e0298430cc904fe85f4cfb8217dd0fee8233c1a7e16ff0fbe8c96cb2020c610bdf8360c128a0c190bf6882743dea0bdb0fed85e6c14b608270bc38260c199a43c18be182d32fb831efd2cc085ff42fa67241276087ba444ce235305c58312c2de61ff3067587bac13360d3d0f19859cc3ef94ec1866487bf42fa657410b798352c11560ceb0f758286c2dfa0afd06498224c1a7a167305d4837f418861e330f1a82ae42d360e0504f98306c417d50c18f7a8251418320d510bf6882749e830aad3ba0c8cdc2fb55741866485f4c13560b6b0fb582a6c103a1e3338a09b20415fa09eb05f585fac13e617f30ff982bac1a361eab069e8224c1752235ab8a0c7bf42fa616fd1573837ac192608931de382fcc2ce608730b7185d2c1886265f058683672e4830cc90be983054142a09370bc787b7c1b920d5f0f7a901043c6a0cab0f55827cc3fe60aeb0bf5981061a7a16fca020c27f415d2094506a8834442fda209d05ed85f6c3fb6179b042d8296c1736173b057d834ec2f0e28db066682d34116a17c312f6916062ec61f430ffc56606c1024881040082bcc85025a81048d82fcc2e961fab1bbb85ae4ad031f8d0bc685a841b821780ad40c7bf419260c4304218dddc4aa61f8ca140cf57c10017c8184f982baab9030a9b3640c33242fa61e33161d859cc12e60ba911868224ad10370812440c5bcc8c017081857e8cbfc6b8d60818bfe87bf2810308010f7e8257413ba08a33680831d414ea0a5f069f820fc1b1a0bab0fd585bcc17e60b8b06f588d4c66fd6d01866485f4c920217dd0fee85efc3efa5901992d8338462fd490184009d0042dd21ee93500918042de60af311a88ed4c2f020ce11fa8518063dfa0a1b058d8a862d40317d306af8de8444ce0b8b062585bcc3fe60b1b04cd8d96ae8031efd20008357c66fe780186f582facd0030bf30bf987c6c1a362a18b000c7e0c192540019c7f8effc19c2325b127f82bf277ff1efd0be98c5fc15fa36ff0b798352c14360c930449859cc18861e3310dd8ddda6dff0801057985e041ac224fe997fc5f4c2ce60c7304498e94c1ba524ff8b5e886fa71ff1efd1f4788fdc11560aab0b7982fcc18860af30ba58ddda66ff1efd057e85af447ce35c7064985bcc3f062dbe98bfc20043dd6325b0b798e6fa6cff099505f2879643f892a7f840882cc264ff0c0104fe82f6c2fb6179b042d82e6c2ef60827057d82d0412f209830fa8835642ec62f5299dfcab9c73ad23bf84fe8d6fc3fa52dbf858d82f4a6b7f099305c982272737f0d611a714a6fe1a7a16f30675486fe47ce3ebf9a5f8324a5d7f27cd05a04dafe1bda0d5104584eafe10222584955fc809c175532bf8b7982bcc60753cbf84f683332597f179b067d4d2fe3dfa0c430f5c880fc2de60d4a905fc2af417c53f3f84248c33c15f9373f8fc8820b24e7f17ed06888acfe11920ab1119fcd03c1a753d3f8400833243d6209b10bc482d5a527f0c011a10832c417b61fdb0bcd8296c2e760d3b191fc7d24777a0b0905a04b0fe1a220cb69a1fc2ea41a79243f8bcd8216c2e761ebb10a9480fe3dfa17d3054d878cc47ee2c4f05558310c17e6174b0f5c4b77e2de60a9a9aefc3444107d25df84bc82fe273bf0a550f924a77e18020ac9046487d2419e21f71068485c2470812adf846487d2419e21f7117ed4b37e3dea28da9a6fc9e3c15f924df870487f4419d128df868685e0261bf0ac905ed87f6c2f360a5b0b9d834ec73360ca899afc21f419d1235f8b7982bca7abf0d6119bb4b57e100216b9066082ae272bf1799112b4a57e152a1e3498afc5e6c2ef5215f8f3c82a127cbf0ca10bc04b97e19120b409b2fc21841681265f96c98200274bf2c8f057485ba43dd209e906f482f54106a0a3506918324c143616f305c58ee7c2cae33f69dcfc20045b3e16810f408315c593d2d9f94cf87d5c1b1e174f11a94a67e1002269f059b8297c16020c811a0049a7e553e1edf164f4aa7e593e0c770b7f88f3a793f16f305c54b27e613e1e570f3b82f7c1bfe23ce984fc2004199217d31a17828a4102a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f0aaa4c2a5c3d2e09e7068894302b2931ef539505a52671920bdaa4a4c5f4cbc924e49041983394ac917e49846894682bc93276106728c96a9c930ce534245d926791e6288ab24c8fdc115616f3101f5e926682e0afcad24c24ec10b60dc6a524c352c2e9616f305f982a6c1bd6091b2b388224a98931efd06f582fac17e617f30fd58346c94a168498be98c96c2dfa0afd2e4094dc42de616731c885be2617fa1efca7c4c5d2c3f5657898f5c85ae4ad020800bdc4c20043d16174b25c4c312410921eb90b5c827047cbd7d89866482a2c3dd6219aa6c4c32f419d175898fb28b4e2ab130c0115e6827f28b131ead06c65e62617da385aacc4cef8cd313259106f693d02e3130c0105648a34413ba082705138789c2f360a5b06ad878ec1176095b1e479aa2619521f490464838247af96289991f8300285136ee104005f22613fa4f092a448c64ca3c20878aa44c29ec3cf6179b052d85cec3fb62016a444c78c4c4e25470a844c2c84161960899d868200281130801042487e3415423c2ea784c209c144e57098bcd8296c17b608bb100b56c262fda5308b584c2cf415394b0986a187fe2e613087306e954c2618020d4505888a344104e0a270f1385e6c14b60d5b05ed822ec12b636332484c2ac461424208a884c2f6c5da6179b062382732bc130c0104a282ac419620a510b6882d028c1317ed05a68361c2f0e179b052d85cec3fb63c16a104c594416817c0986a888274156a1ef8a604c2f4419517409a7f882b22a81317f504f88796414a20c211eb287fe290130c0104fe8c64c10f24009842c87e6447995ff1845182ae2dfe31651172f53fc61b0e17870bcd8296c2e761fdb06548d8ccfb414bf1a97885fb41b0e17870bcd8296c2e761fdb1b1982ac42ca22d3ab2f8cd8cc6d7d45f184f6929c2f3e30b3304fe82a0c2d060a57053b962c2c3e30c01056485ec418e275e0b778c5f4c1bd60beb05f985fcc3e360d1b06918374c10e60892b978c2fb4eb6152f18bf688feac5e30d87042385e6c1ab60b9b0413835ec81e154f18b7982fcc1bd67080bc78c5fb43dea0d5106668e2844fb60d86b078c2b948ce140f18600827f41a8a319327b8c21e418720839149359dc615361e9b0b7982fcc1856082b1d735cdc62c8a0c84a9b8c5f4c3c660a9b0b798286c2e463ebea6b8c796c1c0d757186b18b75aaae30ac90b9d826ec19d20ca8acb8c2b242e760907065487d5418c96171853d859ec2f36085b05fd8301c118a57b0ab38c5f4c4ab60afca338c33741a466880ad38cf4ccd4e3244f0624529c63dea0d4cb938c2d5c11ca3d3eb138c200410920c490b9092782d8e31ebd1e3b531c61a227471971387ddaa8e31eed0b18591c619920d7d16e35e1c61892487104245a1c61a7a08fca438c20047a6617f10bc0859c46f417fb1848887bdabf630b230bdf5bec6521e090ea7d8ccd3c180177b18be88dafaaf6309950bcc820928f63084911e3879a42c516bb186a887fe297631753060494ec61ba60849064d87fcc1b155db18bae83024fbc14db1926783002eb63170d0466556c62fa21f30b2d8c300415921e9106c885b9c3fce09e70f2285e64132a2476bf58c300415921f490464823c42ee22fdab358c3004159209fd04ba835d4112e08b7061f858fc3c5e1f4d06a285fb471420d8704a88ac0ac9630d9d0bce82a84161958b1bd90835fad1630d232898522c610ea1f170f9b8313c3cbe0b3f0b5f820fc2c5e1e3f051f85f9413ba1ef520f08361c170e179b042d85cec158e0dc71e47830742e3a7531867887dc45cf565318be98896cd461793186ce964c612a635c6b498c2c44107d4931971383444125d5131b71897f4482634ed114305f8c62ef609fb10af5b8c610020cc90be9826c41762225b3c18828d4d4630afd2518c5af43c6572318f9d82aec10b60d5b063385e9c58ed6c318f1d82cec2f361e5b05cd825ec5d3578318be9878ccd06316bd04a98374c2f3a3b0f058d500c63d8609c30fce57f462fa60a3511a982e2cafa316f3058d8374cf7a309530f1956f46c7a20cb10558837443da23be2b1e8c2f6c3fb6179b052d82e6c104e1e7b1c2755746626e2d371b198e902f3a309dd0fbb5674613ba0b66b4e8c984414360d1b157385bcc2fe6093d38f057b462f026ad10b1453b4614360d1b0b7985fcc17d67ad1857e85af46b8d6ad18400828241ad208a1042e58b4689a20afd06f582fcc3f5674d0a668d97843c6174d195a989d42a9a33f51146f85e3289a31efd0b5e8aafc47ce4a50a468c300415921e4104a085ec43f620871063882ca42e520a7706bb972442dfa1e3d2dc89394413fa0ae5067287d941aca17570f6b820dc146e0d452788824441832093504a4878ec1676179b0f2d8241c104e097b274882e929ca30ae5067287d941aca17570f6b820dce4a20a36a528c9c443f19725184fe8304c1a8a0911060c825243c76093b059d85e6c10b61e5b04838209c180e097b0f938a3449f2208650bdc82f0c14b21ea2a7c8c27f418260c3906dc87a8c16860a24adc8c2b9413fa1757060c82d243c76093b059d85e6c10b61e5b04838209c1b4e0dc704bd9da443eca08370672835943dae0a3706a28244410f24e91a8f0831e2ed2309fd0fe987d941aca0837051b87c7418a60a5306598260c11aa1fc305d2572463dd60deb05f585bcc17e617f3054d87c6c1a360c93044987bf42fa61e33043987e0c2da55f1186a8830644e7d4f1184ae938441bae285b2d888e754e1015b11a58882b942ead4b1184fe8306419ca1f6506b287b5c106e0a3704888351412921e3b049d82cec2f36085b0f2d8209c180e097b061287f1410f20cc330f0538461af2094523f085d5c18325c11067287d943dae0837048885e643f8a2c0f04a45704613fa63e10f6b8244412921e3b059d85e6c3cb6082704bd821e463260cd9042c8260c52ee0c390beb828dc18aa2a67344051f863dfa0ae539f085bccf0027080b9f0c7bacd10153e184ce8374ac7c3325b344050f862f321fc4bef0c21247e7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbed04185a7e615921fd305cd8316c2cb62e8f0bcd8296c3cb60cfb04e3822ec3ef60ba70f63832a412f20cb3060e933e4eb121f9304ee87dc43e7a1f1ca67cc32641532474906d7593e618c250f9359c830bc9d5209e9068887bdaa1f30d5f0fae90ae43dee7fb133bc5bde62de60bf3057987eacf1d1677984fe8304c9b620b9b0bcd8349c1b460e0305d158de613fa0c133e5c830bc3f0a4179063093aa413d21ef70688936c4ad720b9b070185e6c1a4e0da2a0bcc27f4bf72527911fb93aa4115616f305798c8ec3dee0c192e3c8277417863912a93cc2ba413d21ef7303c971e66b1e179b0f1d9c1e493d21f3b045d8216c14b60d070bfd8e63ae0f31f9b19c78596ac0f309fd05e19fee61b0625ecafdcc3004159209fd06098357c3eba42b90f7b92ae415d256b9070187d0c2e860da3069382c9c3e4e179b042d8796c1736173b05fd8241c3eb60b3b0fa288fb4174a090905848592419520b41062883082ad7309fd060982e8c4bda0d2705e18b0ba957323f72754822ac46be4280a15cc27a4a8317cb9845c9e2e484724039399c82ba4791e74190f7b5e2e618c26b3906af87d74ff6250b984f493ec43f36165b042d8796c1a0e1ffb0fa285e94174a1e5305f894ec2d67328d11b528a63ae6734239201c904e42f720c99289c8a344104e1e270bcd8356c3c76095b24f487bdc13d20cdd320c544e61abe1f5d119c504e613fa0c13053d82dec2f360b5b04138d63c114e28d105e188ba2d47308ed057685bb42ebe530906af508e6170a1785042285dbc1b5e175505ec900e46c66298d2c1cc5a8c51a20aa304138f4d42f363930a01cc27f41826173b0f9d822ec2f36085b052d829ec1a4e0d070bfd8289c2f721f45146887d0c2f4a0bc30f515b766a3d2539906af85bb4c5b20c3905ec85dbc170a41d90f7b827a411ba5418a0eccf23c531a0de9256c8207cedb31f5d0f9187d9447ee0aab05f987c6c7ad14ad984fe91ba459920a7ab16cc21e414f6167b04bd85e6c10b61e5b05cd8241c1b4e1ebb060382cec6c66298d06f482114f4b20ac90fae87c8ca8321ef7314494564a6b20d95065482424174a0bc504a454d6686b20af104a450d6618020ac90b248242416120ca905a083164124a0a1d063485e4416a21751154e5456615921fd3049a823543eaa0cb3065485dc412921ea5062983092f4b3081f3fcc87bdcc512095d0fb287c8c47ee08ab065585aac3d5616f304f985fcc3fe60af3057587c2c1a3617eb21448324c99a216fcbfccc237415c2176511fb822ac155616ab0b7982fcc2fe60af30f4587c2c91115399a9f487bdc13d2363331f49206414f6167b0f3d85e6c10b60a5b05cd826ec13f60bfb04838209c1b4e1f5b057d8301c124e0ca70fed8321ce8320b850bc2830d42ede0daf0baa82f64656e0cdd388c826542f321fb53b8c9926613fa1fd306098260cea320c0104fe829443ca2651905a0965c43da208231e025dc6618020ac90fe982fd414a616c3049282acc13e21ef1065982d04195217730f688222419d175198ffc82acc11c56519860082b2414a21e5105a082224195171198400830043e8a358f05d28794c17e20d2306e982c6c193616f30ff982bcc1b1608490fc4829c411821781051082d04d8331f9905288ae4ae8330cdd2a0cc348cc8331efd057288fdc155668010b555206618f22ef7043c91ba41932176f041c830e4103e0b851cd285d9447ee0daf0655827cc13961e630fbc54fa6791e4de8b1f4c33b415da08df0baf95224e3d14de9a2f482e6c2f360a7b38f4517a6e3d2097b0f2d82cec93d309dd31445c7a67f4e0878a8f4c300413fa173b045d85e6c14b60a7b062d8289c9ee20c78a374c27f418f20879174d8296418722ea4a974d82248512250f0f7b5f3a6180217990bdc820e4168208f11b3f82694129178e9aa6882002b1d31e450f31836ba91d35a6938b493b44c5a26f6906495fda619921ea90f4a5bda6d3a240691247983c4101e61a93a388383c2eae0d0f05fb827dc16ce1f770bbb8283c2fee1ff705f6859941aca1f6506a294c242dee7c89057b5c5a64ec20c0f06f582fac17e617f30f8d8346cccd20c92ab34c2b941ba566698f7e87e0cf4d30ae505e9569a617125c6913b0837ac17e61fab04ee9d3442f7d5c69b16893b4419260a6334e8986a42cca48d10fb2901a42dfa0afd0f1e924c4d75140698f7e85f4c3dd60deb0b7982fcc15361f1b0fc1878cc12a616d2b5d4c2af4682e0aa90f319552413ba0b5f0fdf836fc125e0e1f05df821bc1a8a0ded060c826542f320d51213087fe2c35317d3344091804dde22226b754d1ec419914ea985ae92522ed531e5b0f6355aa66fc216bab354ddec4d2921e84bd54cf9cc2fa55aa98600827f412ea0d75215487ebac5531ef11fc950aa6b152163ebe54c37b4c45225911a1087f6c61be0a5b0ff7834ecc51158a984a2834448c1148a98f718224ae1530d590610542a6180238410564502a6180209fd2614822343e1a6929040c8d8cce812173b045d832ec2f360a5b0f2d82f6c19f60c5b047d82d0414a217f50f9883334710e09030fa18b59ad2530c0105648304cb192622906548794415620bdb0bed85e6c10b60b9b0fad82d042fea16f12bd0830841ab209a2b114c5cecf992179b052882f6c15614c298600827f418267dc9040c8d8cce812173b0f9d822ec19760b4d046685e6c10b60a5b0f2d82fd42fea0d270ba38316c148e09a305a087c0c1b8609d10f6682db2fb9358c922e482d342f0e7409052d8794444f145c9860082b2413fa0c1305fa85fd4f9920ca90f2882ac417b61fdb0bcd8296c17360c4705a385e1c168208cd04e88268c1b860b6d0f8187b32f9930c010b9d822ec2f360a5b05ed8316c196278c984e882d02b1930ac9069385c9c2f360a5b0b9d87f6c19521e5105585bd26116679f0a7a4c33743fed7749840683082ae9344e137b059d262fa208b0a3a4c25143ca21ef8ada4c27f43fa6082706d38260c19a60cb2a1a4c33ec15f6179b042d85cec2fb6) (ReplayFast.packedGroup 6 0x16b10bd8831c43cce09370fdb825dc14821eb70f7a94bc41b0e0b870bc387e1c108e179b042d8296c3cb60d5b0fdd8209c1b8e16a70fed82cec1af661f1044e878f4167a1f9323aa836dc19da60d504da85f94413a175706eb833742f0a5294b06ac27f418f23d770661833742ca652950bcc85e141bad4755b5aa8f5dc19ba4d54b5aac27f4136a1ee506f28bc742ca60e03066187ce43f714d5584fe831e410f23d7706618336415ca09830fec830e42fae0a370ba983154181243e5140c83292ecab0c01318a85a5c16fe163f0baf85adc3cfe50550b3f82fb498aa0d870bc391994e8114c558600827f4199a08cd0bfa82fd43e1a088d1f52521562fca0c193cc45415619da669505c285e142c6a0c350b77831bc1a4617d32aca9e294421e36331cf093d24491e1eeb06f585bcc17e60a9b0f8d9ef4484c955958bf2837949e92091f378a9065415fa3d370b7982c6c7ad141958f75837ac2de60bf3054d87c6c10a63b96b34aca15c46a662950b3285f949e9272958691986a2a52b0d2319df58a561a460b5d3f8a8378c2dde6895053d85e6c2e76363318ac91f843fed6895977b8843c1b3e0c6f06b28896cd1017f1586918224cde2b0d1b11c98d75aee2b0c0106c387e1c2f361e5b05cd82cec3e9208c905d08f5f2c62b17ed25f894bc4f1e217170b9b8597c2e7e1faf06c385e1c2f0a179b052d85cec3fb63633065899ac417a20dd1049f833bc19da0de3112d8923c1a462266b50ac27f43d060d7725f885dfac42b172327f25085697e2167ebe0aca03ca5e15c158f7e85f4c3dd60beb0b7985fcc15360d1b0f198278c4f8d4815856487f4c1a2a171505d790f84183d5fe5b0449e3a2dfcb09d11cd253f9664764ea8bbf2d6f941a7a0afd0575827cc13d55be594df8b0ead7cb6f490fe952f961c420ad0b9f2c260c196617e33d5050f9615ca09d2bef2c5f4c3dd60beb0b7985fcc15360d1b2f72878caf3cb76a9060e5679618020b9b056d8d97ae3cb0ae5061887c8c13c26f64bf72c25541a095ee585c28278c11254ee5b5d89db9619f60afb0bcd8216c173608270b3d93ec4901172e5b8728224c108a09e0a172c254c1ba57ce59e9a85ee2b9cb17d30579837cc2de60bf30f7587a6cd46178e5840087bf418ea0a7506c65c39615ca40e4a872c5fc43d7a085ca072d5494acca6e64afb2c2b74e5e16f658f7e87ff4e6c97765b1e88bc72aecb09550f1a59d9610021efd070c82464161e1f85065c5cd96fbc217f104049a59410020cc90f75837ac2de60bf3057982e2c3d16392b0bc05a596f5a216f3054588f1cf49161658f1393c241ab6095b27d85b9963dfa0d23190c82c4aaccb0b1b1e4f9f6928ccb08190bcd8296cfec24a6585cd87f6c16820c510558509961a460dd2be32c7ff43df95c6596ef87baad8cb0b230fc685e3488ca1ead27d2511963dfa17d30fc685e3413864fa50b3982f8c103616f3054587bacdd514fa5840082bf47e7e1eeb055085bcc15ea34e2b5d2c7eac10d60bf30bf9837ac13166124bed2c7c6c19360bf30ff9837ac1b166124b2d2c300417da2f1d2bd09fd8417b617f51a5d546963dea4024b0d2c3004c7a231371087829ec2cf61e7b0bcd8216c14b60b9b0fad87aec198e74a505a087b442fb20b3117db892942df225a8ba52c7e64757d54a58664824f42d520c2cbc52c22ec626e0a5b05138a342e14b4281269254296d86246e928f4829ec6fc27eb0b792c29ec18b60a2714688e13ace4b0b45059251c96f9020d3cbd92cdafc1aa277b105e8825e4a152299305ca91d242ec61f58b692c5914ce914d258b768328c9d515525850d8246c1a3616f305f985fcc17161e8b05f598496dd520afca092d8224dd517e25865190a049f116e2584fe87bd413ba0af10464878ec12760b3b0bcd8216c3cb60b9b04138301c3f0e1f27115b82d34dd4217c312f687d0c124978258460835c2b04b5b0906f29209610f25589063c5409617365709062d5009618020ac904fe826d41a6a1ee512c882f6c2fb61fdb0bcd8216c14b60b9b051d85cec13761fbb0fad8791c2f0e174d044687c3416820d8904c1859442cb20c210fdc838742de21f390b96832a42fa255a0bb62c300413fa3633040c85cec11760cbb3a0485e6c14b61e5b05ed833ec18b608fb0f98827445ace0b4106ac837d413061f0d0ba652316681e2590b862c79c47a9d50c58f1985f4ac18b16f32062c2fcc1bd67ad0afa2c7c8c107d6f45863f82c44195d7745866485f4c14520c15050a83854122a0a17048b858dc1b1e0a5f06ef837241066081f0fb290914e28a1f2304518357c185e0b1136ec5c516ac8a414505ae9d412828b0c2f36ec9d9142dda0b1106af5d916cc0a7fb0ab22c2e143f0a176f061785d5417b26dd906309fec419ba50b8a122c27f4124672852b82833643f86684505c287e142ede0bd906175a116c9f266050f7b98e14185e4b8514688209c144e1e270bcd8296c1ab61e3b045d8256c791e49e8a5c2c357cedb20ae92a8258e1618020ac904fe8304c117225ed0fa185d0c183235bd06d18349c164e17270bcd8216c14b60b9b0b9d87eec104e1f5b0fed8bb7416820b3914a68a9fc1ba2236106105ca162dda6a3906af830bc3f0a74850f7b83444a109748584f48337447ee08ab0555962162de60bf305799c21664767b88a842c306462220bdb0fed85e6c14b60b9b0b9d9c012ae0b6379049a85cd42eaa08d50faa85dbc170a64f9330287bdcf20a0d5f0fae95414ea0b0d99119c55416185e298d06f49db62f20b098d2b02830bc51a2082705138789c2f360a5b06ad878ec1176095b24f455816f40a4604b302c27a4e831460585c49c812f40b0de911fb93aa4657e08aab902d881416ba69f8b102d7fe42f3609db0b9d82fec120e1ea70fa29401410ca0b093afc87f6c14b67005869d927a2a00b09fd05e18aa4c3dba0ad2affcc27f417b61e3b24f489a743e7608bb042d8296c1bb60d0704d385fec3e8a75f905108938c10ca0bc305695d7e618020b4114a682cc41562))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fed860082e6c168e38cab3f6c33c42fea6ea1044e56fb6180209fd1a2c8d08416820cf10bfa82324169a1e3b049d87c342f36085b04c182b1c1b8e0b43060e82272e3db6f151430547b62ca251090558507b61b0e17870bcd8296c1736173b0fed9d1b2cddb17ed06fa85944b5db797505585abb615920d870fc385e6c3cb6173b059d8df1c19516ced840085e045db21ee0aa76c20042e820cf10b28820342f020c21064c8997aa1db536d2bba583b610020a1b048d85bcc17e60af30ba598982aedb085b059359db613fa1f430ba183082b6db0cb30bde8234c2fc608f2a9b6c31849d524930a1b6c324cc8c22b27050d5b5b614a270a8a6b6c300417da44b4aab6c2fb498a9656d84e885cc28adb3193053d879ec12f6179b052d8796c2e761fdb059d8bf02bcdb173b045d8c4dc2f360a5b05dd829ec1b0e0c5b0513831e410f21f4d2ac482fd42fea08d8ae36c2d74d3a16c6d86a29215298db175d23f05d1b615920ab12f048869a88db082706bd8300413fa08792004831e2a0db28772ad8581b6c95a08f6a036d3eb411ce47e1325682d9a9f5b094526569f1941b0647e104fe827dc141e0d0f070787fdcf95a08b937568318491d262d10bfb8a63cd6720b9b04ad85e6c1ab60d870f138260cbd5a080f0f86917c2bd5b6d751e9d5bab613fa61a9227a928341aca1665057b8203c2dee179930b29522413060c390bdc5f2b6d2ea1f76ae56d43942c516cadb04485e32995b1efd05c487ff4c95b7bcd23e683184da5958ad856487f4c126a0b950bca832a41966087d047957cb618020b9b04fd82d042fb20984b396c3004159217b10fd887adc1bae0db70beb83064128a77b12e96c8cfc12916d2daa9682774845a0ab6aa96da5d48a59652d84ee829fa8a5b422d36165e4b61802091d04069fbd41291712d84fe826542f320af1277287fe419f60afb0b7d85e6c10b60a5b05cd824ec2cf60a070bdc9f3a43f862b00a116c7bf42fa64ed134165b0b69da244f506498298c80d216fd057e878f4d751682d86498224c80d20afd3d68859cc2de608430fc18aafc163616d30f4e836328f9b4ea92d345ef3618020ac9266691d343d220d9105c887a5c13ce78f532e6831849d5255cd848885b9acb9b4acd0f22986a489ea0d650ff38305c132a0af10bcc87be415f616fb042d8296c1276167b050385d242f7209a50fe252b362dce73f5054b87bd4183209450bf694132d99b0c1915405333618020ac90bd887ec410e20dd73c7a9dd342e92093b042d8301cbe9a69750f6b57d3689ea083704ca90f82ee9b0c612754824443dad474daca6999343cde097f3c7a9f53418c24ea9048887cbafa9b0c1904a28354489ea4a0d0b8f823fc15e20ded159f565369c9a78f528a69a5d4145d514d860c913d4183e0af104648b03c90294e4d863093aa412220a2eb326c300413fa4b8d04ba82dd42eea163f0fd79e3d4f71a1e450488830641aa2504d06f6824fcdaea5ef50b7e8287c3c7a0af133c654136156217db042d8791c3e5a172d0531878f455ce0c92b3c6c2324b492171cbdc6c78bce7ea5aa9061f52e36180209fd324682c642e321f1906e78253c111e4c8d3c7a82b241832094506a89ca342f720a7b0b3d879ec12f6179b042d8296c3cb6173b057d87f6c167638370f7c87d242ed25220b946c5c3ce7ea44e10b2782d944e7e0af10b475323618c24ea9048885c3ac91b44f52446831849d524975249852236ffea17e506a297c32c11b0b4104bc87d443df15f0d860c8c564961a0c6f0f5782bc411924a0d069d9231414dd4b0d8600978341afe091f0578826542f3208c90bdc986a41aca1e3b049d8367c2f36085b1c6082f641736177b057d825e46b195e0d86a89c83415e261a906b287fbc941a0d1f06f694fd4f9514a0db78a8e75ae41b0c010564823243c76093b069d85e6c10b60a5b05cd85cec3eb61ebb0fed9f92416620ca90b6882d043f327748bffada5d4f1ea0bcf069798fd48fea6d75118751fd61832094506a898dd4d2427920b9fad7394e14953f585e88a4fac7eb0c01056482f3c1a5e0b2f06f683064128a3a4131148d0842fb61fdb042d8296c3d760d3b3f249aa22fdeb0e0905a057bd619921efd36ba9bc542dfa0afd06498224cb7ca3d3704d482ea4ace216f30f4d8310c3f060c2b05f9827141b8a082b3fba513d63eca61a8bc7ac5994c35158f5853d825ec2f361e5b05cd85cec16767648bfbac79942e895f75850d8346c2de617f338f055dd618c24ea93a3851dd62ce60892bdbac7bf411263bc73d54900c417c55375bd548224ac6eb69b52ca482f3afaeb1f8714dd905d2daeb1eeb05f585bcc2fe60a9b068d8ef1af2eb1fdb1d1082d32d2eb0ce530d4525d61aba62d0b8bac2d748c0151758f7e8310c3d714175ba9882322fceb0c010564827f4afaa6a15205a9eed412ea0d750b8b85cdc2cbe173f0f17858fc3e9a1f850bf69e3c41b0e17870fd785e6c14b6173b0fed8d8cc15620cb104a89d0241952093f06e8833b419de2a1b06f18923c2e462266bddad2fc42d2e0b7f069785d7c2d6e1e7f0fc297ad4f36a08ed0676932d4842a08193a0493152f36b49b504519a6d619ca6cb4a4dac2ba413d223530ffb9e62450ae167eaf5ac5994136a4cb52e5a88d4c18961ff3135b8266c50ae22671aa990854f5520c6f32d285bbab96b26b7365ac2d74c3514cb58600823b419da4215225ad3154fec20d870bc39d0242f360a5b2532582d61be66214a05ac300415921fd30b5885ec43f620c710f338335c126e1f370fdb825dc3dae1eb70fc287bd4a5e20d8705c387e1c2f36085b0f2d8369c1b8e0b3b30f882274167a1f93065987eccd46a166504da835242eae7a3504518337417a57a358be9968d6444e0b1ab51ac20047aee09e904728228c19ba0bd3058d8226c193616f30bf987fcc15e61f4b06c58c8ec97114835845c83514afaa53d50600827f41632171904a79f0543f7157d5860082b243d2209910f4b85fb4a5e226210f9854f5618020ac9350a9d9541282) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f410bbc5bd0e783a1f1aa7a1c22e4ff6217e506a28a63413ba346318ac9c7a296875b09195b5cd0e2f3217b8a9a1c7bf43f060a4322c482c4aba877ea105e95b50e3dfa17d31d5b9bc543dd60deb0b7982fcc15361f1b1dcb878cc3dc62730a0a1c7dc42e7a678caf21c5e442f516e438be8837b4b67a7e7cab21c324c86da0e1b0fc8827cc12156a43b5c182e2487064243161f943b284875c6d0b588235c3c6e17370bdb831dc3cee0cb7060c95e0c13ae638304a282fb4c4526cb50b3283394684216d71d789e272af073dc133c1c286c2de60a9b05ae9a2c2d7074c6d3ec152e0e18c20b11393885b5ac7072c8f04db50e0e12ce7fecbec1c5fdc16ce0b570bab85ddc17ee50ed374e5160e2d620967046b878dc2e6e17b70b5b832dc16ae594904eb57a0e18a66b08b741c796418414e83869194a0cc3520ae5067282b9c2dae1f772a01904c4c95952838f7e89d842e5e0deb05f583394d0014c83a84482002e90758e906495520e10020cc904488324414615883866485f4c1c2a09150b1b94c0ac107094506d78798c59b95f038600823246b761e3b059d837d42f361e5b05cd87e1c1682088d046654c0e1b92083336ec830bafa070ce52ff85740e13ba7d7504648d6ec119a1e3b0bcd82e6c104e0c0104fe85fd417ea0b4105468260afc076c0311a95780e10020cc90be9878d42d2a34170f198254c1ba60b1b0b7982bcc17161e4b0fb597b42f80717850fc282f3ad8070b8b0b798286cbcf9540385769a742c80709fd0fe182f0c18c958038492935c419b5480386fa8b34c3cda174cb001c3004159253091468859fc104e0a270f1385e6c14b60d5b05ed822ec12b60cb105588274417a23d8cbefec2774faea08c9262a8a4c43c7555fdb712834bacbfb1e990f3182ae42e260c050fbc527f63c6609e30f3185c4ac3fb0cc90be98315415b2667d11a585bcc15e60dcb0fe5858ac1536607d05a29fef42e960bf30555878d42d2a16290f19859a413c61704b27ec7bac13d667bd06f5563f615920ca921de833543ec625deb07ec7f4c172a1fb50baa8235412f20cb30fb18a64acefb16ed06ae9cfd2f6fb3eef2dbec27f419b209850ff189322a6fb0bbb067d9ec9286fb177b0fbd85e6c14b60bdb062d8b53c7481657db9b887a143fc61738acbec22346975697d852a8ac3a92fb1e69349e5c5f62f0209710624585f63ca2356505585f9f61bda3f1caf3ec2bb44c216e7da33e9aaf29cfb0ced3ff68cbdc46a5667d856c931f28cfb0ac9067d90d242f360bd115c75c9f62c8a5c7d129a8bc7284fb16b9224e82412b8fb0ac90b9d8d43298fb0b8b0bc587e2c2de609f305f98352c3c560df3041582d14ff79607d8fe5858acce497fbd840085ae45abe0b25214082484d9d967bd8b79827cc17e60af3066587f2c13960a2b0ba5926f2877b0ac90fe985cec1b4e71a106545d6f61592080736308301a8b7b0ac90b9d8241cbe3a0ca8a4dec200415320ab9132f87ae42f0208c10fa09f6742ef21745056c859e28d7b0c610688934942c9d6abd86a887be2957b09e304aa878d41ae62f7704555f2f62fa27370ae5ec2a3c2fa2737104fd85e6c17b6419d0458831842f2270bca45ec59c42c5170bd854c832543d720d4b162982d2abe7b0ac906a89dec417b635650bcd878a44b517b3d86a2915b2b67b4d1d05b65acf6122670e4a59ecc8ecf0e1733db69282bbaa67b0c01056485cf419520bd10b98955c42ca21e2d05a085e841ad9793db3769d472b27b429d241e5a4f6b07a5885251e5c4f613fa1fd3054185a0c2f461fa304318318c18ae0a57053b82b3c3dbe1f03180d9af92947b16eb06f59a1c2a47b0801044582a2c11560b1b042487e243c6a08c106b882b141a460bd2ac1ec33ac3dd66870a41ec32a412a2173d0b98831a413a216f105a05bf76deba09e938ee85994bdba0cc90451858bc3dca169f0ba9830243f3a1f6b047585bcc13e60a8b0f7585e2c3f1216fd04d4858a2b3bb16f3040582784fb1171dd845182b942c5e78dd276e97b76d8e2270f2fae53b76e9ba0abd0b5e878fc6b8e3c270b79828fc10160c3104f083514a04a4f092ed89522481e2169eba6ec2bf43dd616f30fb59e4c2f1bb16fd0f7585bcc3ed60a9b0be9928c42fa67bd106ce57d763d7a7b9cb7aec37dc5c1e675d06a28d83acebb415d057485ba43dd20de90b1a88d4c6802178b0b79827cc1c16166b06b582774f312439d0f1f828fc74be0963050987e441b5a1e7d0fe6505761146162f060c85a7413ba4f9d292e878f4e4ba6531054d85bcc3dd6745cb92ed61742f5d525d8b7e87bac2de6096b054d9e624b73a1e3eba2ec2bf4491e16bd0f5e8f09c9161585dbcc48c564906a1e3f043c8843c474e3ab7066c8e99c11dd4f9d85c285e1411de310f0bd751e76131a5f44bdcec5fc417395b9d8be98dc3c3c660a1304de836b2c73b16550f1950e762fda385abecec2a642d895d9d852187bf2db3b4909060053676180252f10bf694472cb3b0c5515875167618020ac904a88594419520b410faa85b4419d1419d86f68dc72fd3b0d5d2f4ed3b446bcd6e9d84c699a748d3a7fed050759a76ffda09f6a34edffb41a1e0e0f2e3687fdc2fda649d34da87dda853b0c010564878a417a21fbd2ab89bfc42e61649da984920d2893b4be504005e276128a746cac4ec2544582d689d84a8922763ee2173d139f82324196a3c56bf8ec59145e395f1d848482e92de3b16b3067153c762e1a6aed05a655c7616da17431ad451c762fda7b1d8f7a94bc4113a28d137505cc76165a0d43067158c76128a209d06a885f6c466e172ca68ec94d4168d751d86009fd84597608cca28ec300475e228d106588789c13a22ebea88ecc6844e422cbaa08ec2c24121250a8af0ec3734bfd96e1d860087d244eb617a10fcd87a3410b61e86ad0ec594419e23540a50ec30043dea7d7505a6822344eb60b41049d833c410b60dc7044e5907613fa7d75067890784169a08c938c487c344a821f4312f65ffb6b8da5fed85ae904c4f799) (ReplayFast.packedGroup 6 0x6ff3b5d29b194e1c977f386078989c15ee45f30b8d87c6c13e60bf3051582bac1bd6091b0b7e82bf47a6e3d673af9c7bf41bfa08533699517ce2fa60dd306a9878cad3e717d30f7582c6c4ec20afd06e982f4c18e61e330f4d8266c17e61ff306f98312c824a0853057b52bce199217d3051483854122a0a170b1b82b7c3dbe0bdf06e4820cc1abe176f31b985f941bca1ee50f7b8207c193e6b733bb985bcc16365372bbb9c200415e6162b30449becce2f95b7384b885e02d6e70d8b0ff98326ca6e75b2305e958dce531a0ab5060c8d8cc3dee173b045d85e6c14b60a7b040385fecc0e60d250462989cc1516168b0f458262c2de609f305f985fcc15e60aeb06f5821aca5d216fd0fc6823d41a796273ba3985bcc16360bd30fc995ec4b6457473840082bcc2c5652e937d9831242f020a7104b890f84103d6073864f82f64e6867744afd9c26348f656fb3840087fc410920d21059259ece83da0b4ca3d9d870ca4660b1b0f8d8326c2de60bf30ff98252c2c560a9b06f58362c15fa79b320d985e3cf5a179b38630931c41a223d3f0588830bc15ce5664a0d9d7acc185e7ad0af59c33242fa6633339199eb441c2a0915048b824dc2cbe0adf0f6f82f7c1b5e176f2c118bbb4b0722d37178e894c2a9670ac90fe9858f411fe097f05f687bd4c63970b38fe9902cc3e667022a059c2b243fa678a524118c45c422e163d047f85fb43dea172d0be89dd043e6173338be994cce18e61e32b199c5f943dca7a3330999eb42da670cc90f7e834f44bce09a905898310c1b8959338400833243d6209b10fc482d5ac2670cc90f7e85f4c1c2a0c9f0f7b85c943e4a1ff12319c37f41bb17a338be9831cca18a1753064f5c8ce102a7ad0a919c2b243fa60dd305e98794c3f267fd30b8a87e3c12be09df0fef828bc175e0b1130198379480656033b369900ce10a60c1ebfe9c300413fa79d3058c85c643e320ce7056b8333c111e170f054782c44cba663d38bdc90f4e14f6167b0bcd8216cb8fa0afb05ca91d22cba70de5042985a3af3a70c01056490b4c12820871053b835dc3dae0dd710939db4c1bca56d2bb69d9b4cada70853041b59b4eaf62179904038301c2f36085b0413859ec51a23192a169c33242fa65993061782b9c2dae1e2f045782abc2dce1f2f05e785f3cb6a60c6126389c39410e61e33054d8266c2de61ff3054587bacfb1259e0ada9c27f42ea6082f0baa9164c10a61fcf06c19094c1a5e6d43059782fb42fa25e531b198bc7417b6179b04fd8209c13061e390ff182612bca709fd0f9d822ec1976085b052d8796c2e8e0a2705238260c3d9a1f0d0ff182db284a70c010f7a85fb41aa260531b1985cec1176179b052d85d6c17b60c5b0f9887b44872560538600827f4413a41ed05ed85f6c2f36085b05cd827ec120e08270fad8260c3c720c652ec990e4e168209f137415764e180209fd0f6885e84130a0dc30ba65164e10a616e50fe75664e91260857056f87cfc3dfe17ff0f37837bc1622769306f295a4aed2766932b49c214c2e3d66938bcc826549dc6175505ec85ee414f6167b0bcd8216c120e0c0706328249417e20a7105788283c3f120a8b306287a2a912709fd0fe99144c2f261e5706ab879dc17be0d6f0bf782c4410a6089f06f285e64132a082504038301c2f36085b0b9d85f6c6c662f1d104e82bfcda86177ea289d804c2e2e08970b9b8597c3f5e0cef12939784c10a60a1eaf09c37942f32099531099a04c6c66173b045d85e6c14b60a7b040385fec8825621385ed85f6c3fb6179b042d8296c17f60c070f3d9104e104a17b905ec82312d0272f1d104e824fcda86163eb009d988c86464723265182c44f38679e32d9196f8c10a60b6ebdf1c256cf1395be3a5f18214c3d5d4be3a5a194c8cd64655e321f1cbc74c7a23f810b5182a8c1b723d34aaf1c214c1a3e6d43048f5e78eb9c60a1706d785dbc2f32099525a18fe049dc66ea30b519620a9dc70c0104fe985c42f72210f0fe185f6451a22901041382d042f3609f104038ac02b9c70801066487bf4aec60891064885a441bce1ee70bcc92d0c7f021697178e8265c3f060a431327820b42de6166aabb1c7bf4d9460d830fc19f68c98c646630baa82f649cc66963062c8dd042f360bdb053d8bc748dd20a6f2d849b50c18dd69639fc085ee45e3a0a7b053785e6cde2a7e31057182c4a9cc7179904ca92d0c7f026ea2a331c2b242d5e179925a18fe042dde6d430f7782fb415620cb10f289302298c709fd27d185abc2f32099525a1985c47f0216ef0bdc8c64cda861fc30f778a40417da746ca7d1d2e8c135e179925a18fe041b3e2f1d36a182e7a974717d306a9878cc153616f33ae15f68e10020cc90be9826c41b6209d705eb85e64132a4b431fc09ba8cc2e20c370bdc8354c19b229f70f195ba8e2eaa0bd90bdc829ec2cf61e7b0bcd8216c14b60b9b04fd8209c15f60ca70643992643f696ca386fe87bf299470c0104fe87f4c2f460c6304b782fbc162267230bcc82654a81209f9067d82bec2f36085b05cd859ec6a616723842987c7a8e470de50f7292c8ab6470853040f5ac8e10a617e6a591c214c2ea61feea991c214c3fad6323949882f6a86470c01056487a4413220d91052b8279c17ce0b11059882f6c2fb6179b042d827ec104e0afb14688a1dc1a6a08b50642826e43df16623860082b242e6a0ab504da9e08c3d220d91052b8279c1622085332d887f9c51a2179904138b2fc3df17823b81194f0ab0470daf05889208ef14a3632b811c27f43fa61fa30631825bc17de0b111b1985cec3e7628370bcd8216c19f60dfb1f40836e4150953c385889e70c6c6543c38f19821cc18e60b1319c982bf2eb871eeb050d82c4c491e25e6bce1c5cec117678a50bcd8296cde4a16aeb0e1c33242fa60bdd0bee820f43f2e1fb7046785b7c2e7e16ff06ff859bc2e5e27610588827ac1bd609f305f9879ac3e360bd33c619e2946c6668c2bc61c3794b1870853058f5a30e3dfa4b430f3f87e0c148617cca061c20041982))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9f06b285d4c3c6a48bb85559c2ee17e61f1b2132582ee131a40bb86ae9fcee16465f3b840083324f6361665061a828d413aa17d53b1d822442d2208290614838042e0209c90572833948d36713b06f582fac98920bf30bf98302c3e16413ab89dc5bf415fa16bd3f1d504eea90616e0bf1dc5f4c1a7a1e3316ef833aaec77080106649c0ec13620bb10be487f243d925e9d321d8324c80d216fd057e834f42d7a0ceb0b799fc6ac8770e1b068d827cc2fe60aeb05f598102e07753db262489d842dfa0afd066487bf489a20dc925ed8324c6bce08430fc691c942f554bdb850d9bde4123553db8be983184f3b608150b6f904c4813635e710298e39c5bce23e6bcedc33242fa674db0f318324c14360d1b0b7985fcc15e60beb385289d8499b64ed1070a82454122e09370bc782b7c3dbe0bdf06e4820cc185e0d4529745336e2cbe4ed0ba6dde36c2cbe173f3f4e9026af1b7755b050d8346c2de617f3057982face14a27610b7e82bf4f6b60917049b85e3c15be5b5abdadcf59c81355b5b866485f4c1c2a09150f6f82f7c1b92083306d7830bc3c8a52e8baadc324c6bce0a632f2d9456c81360bdd0fdb8233cfcb5515b849b85e3c15be7e5b86729396abcb709170fcb9026a9cb70cc90be99d16c81360e15048a87b7c17be0dc90419830bc1a8a52e9057985bcc19d61eeb30205d16e2dfe0dff13b0859bc3cfe172f0f75879142de60af330448303c1aa20c19389687d94163d779b8600827f4163217190f8c8339c15ae0ccf044782a3c122263d2a1cdc300413fa0b190b8c87c64199e088f04a782a3c169e17d12f9e5a66e3fa61f3f065f826fc2c7e0cef049f9926c833a08133e9082f6aad371e332e3285bf28d371663047a99182b5371f71208e5aa6e15920aad05968354412a21e7906548335449be096d0f425d26e1a8a16450be75926e180209fd06ba82dd42c7e1faf0677824fc188a6e42a04dd31b49e357f1b8fb58206c15367b74a78dd92b4c0da0bf70bbb85d5c80d97b1b866487bf4c4d67c1b0414830a41392561b06e982c6c2e361f1b0b79827cc17e6081b054d82bac1bd6091b06498224c778e7aa90b31837f417c60d3d197f87df2ac3717d3350d8286c2de60a9b3de85a86e2fa60893043985f4c3c664881054d5f06e3dfa52eb05e99dbacf03661a911fb92bac2d55781b8400833243dfa0ae90f74827a41bd20bd5041a96fac13620bb10be498004143616f3054d9e0c2b7d70cc90be99bbac102a0e15048a8245c126e178f0b2f82b7c3dbe0bdf041987bdcbdd60c2f3f758286c123616f305f982bccfc497eebb00087bf2bdd70d4520b55bbae46a6488105c55dbae19921efd0be985f743fba1f7d05f592bae2fe60d1b300054bae199217d3058d87c6c113616f305f985fcc15e60b8b040d82a6c15560deb048d87d2c10d60893393582ba43dd209e906f482f54106a5b6b0bee87f743ef95b6b866485f4cdcd60815070a82454122e1637049b85e3c2cbe0adf0f6f82f7c10661ef730b5830bcff6217e53a418a632c2d742812bc4505ae11727fb10bf28a632dcd70801066487bf446a67aa91de3826c417620dfd341882f8ae4d723f713b0986a2c4d70d8505c285e143f0a08450b1a837543faa0c352fd99372cab5679ab0b588799c126e1fb7055b87b5c9616592b0b798374c15e60b8b0f8d8326c17e61ff306f58362c2dfa0afd20928f4dcb8163d670bab82444ce5955ab848b87e5c8e160a96bcd5d24acf5560b9705db8233c2e7e166f0b9789d842f7e65cb0f75824442de60c0f05799e2aaf557472b050b858dc2f1e165f06af830bc1b5e4af33fd883184de5616f305799e2aca1560afcbc55c37ac17e61fab0f8d9082c17a550abaf958262c2fe6086b2ff257cae133a0848b795c7bf417560b1b0fc68290c17a5472bac95824bc192e164f061f832dc10de4ccb32e582a6c13360c61171385bcc3fe60a8b0f758312cc249592ba6658b77c9615492b8600827f41ba60b1b0b8d87c6c11360c9b0b79827cc17e617f30ff982bcc17160aeb06f5821ac1b1627610b7e82bf4af9667cb058c85c643e321f67046b85e3c199e164f044782a3c7a6e3d67209282d3c129e17770be883064be7957cb8b2f9eb42cf970cc93d688285c2c6e0dc906af830bc1b5e4af33fd8834f418c2408936565372e102a16df238582d7acb974af32b659552c15161e8b06c585bcc17e61ff3054d837ac1936276106e99632c17a556cb866485f4c185209c9064b9b32c1ba60b1b0f8d85bcc17e60a9b06f59a8c2d9975f4b2665d632ccd160bd2aa65c7f4c2f6a173539188d8cab197690b05f585fcc1a361efd0be9878cc10e62730afa5c7bf42fa60a9b0b4d85bcc13e60bab067587bac14360b1b060d85bf415fa0bd30639834f41bfa534305f18cd9aaa970801066487bf487161eb104d8836c43f9217b7048087c04196e0bd72c9987e242fca0c192fc59c12c17a67c4b054d85bcc10160bab0b708290c3f197c4b8be99512c2de61eeb299982bf2a897162b042987f5c2f3224a5066c82f646a1d704b858d87c6c2de60bf3054d9642abf170dd3058d85c6c2de609f30b15828ac3e4a0c3705ec89294193217990b6287f5a87171efd0be995c2c2f7e1fbf05779ea2ce31616f3054d99a2c17a61f8321e15c62e3dfa1eeb050d82c6c15fa0bd3365187e0c16260abd12f359a2e3e360bf32c855ea2e1ba60b1b0b8d87c6c2de609f305f987f2c2c560a2b0575837ac123616fd057e8f4dc7ace0bbf06df95224ebe60b45070f837942f3217b9066c82f642e4a099eab85d702c9216470ba58585bcc1536790b328552c2e17561eeb050d82c6c15fa0bd30f7e9b28ca6861f8312f382c4aca170dd3206287c6af2177bd10be95642e1bd6690bb99982bf292170bdd04f789d843dd60deb0b7982fcc15e61fab0f8d8374c17a6420b0607830642ea6179f05ec892942f3258c2a105d8224bb3a1f8cae05c20042fca0de50f729a7cc2de60af305c582a6cefe66089062482124dfe6179f058f87fc4b6e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc192a44940944b220bdb0bed87f6c2f36085b052d85cec1376177b05a382b1c1b4e1f5b0f5d85eec1b8e16a7069d85c9c183a6e1705a09f85c1aa27e49065483824f25a0949070e9a6243ec60cb321de821f449bd7e178437879e4e02d6e17860082b2413fa0c130fc0833c4101a165104a483084ceda0c590f5185f0c1b865417360bc32a42ed27417847487db2a82f0ac90fe9878a42e7a0c9d2cc485acc2ca57017860082b2413fa0b4135f38252417420e090bdc832a43e86173d04a88fe4c11b16be784fe82bc43ee20e1f0fb291b9c15de59e70fa185ee41072099f062a85d4c91762b0eacf3c27f418261ea3046c87f0c2f7161e784058302c141616f305f985fcc1536091b3373c226cd8cd46e78bec971f2f5cf767b204d56b9ea1ce59fab573c7f4c2ea2173d1fc999db418d20a9d04d98594ad9cf0ac90f8483424133e0ca9055485d442e7a37a11fc99c39ed2fa0e1ea873c3004159208ed067682bb4177e0dbf1713835141832342112c882f6c3fb6179b052d85cec1a762adea1b3c5f0c10c17d678fcc87d44101a2ba4a6b3c2e6c18b6179b052d878ec11763c8f14ef5a59e2dda40baa4b3c2634a20e08ed067682bb4810e68673733c28d446a6177d2b33c2e2c189616f30ff98286c1636099b36335c99ec0065646a933c200413c639173f7287c8415a16c678f7e85f4c84ca0d2305e9878cc10e61f830b895a19ea34e28d1359c8289c14b608bb24d35fe9e3c6a0a050fbc5be9ea2f60c00a7d3c2004181272871ea78e77c114a0d2123435ae9e3dea0add33905ce9e2fa643a706a99a71a874f17d3245d8374c16361f1b0b7982fcc15361e330b2a878d4152a5146a4d3c35146c666002a8d3c35141622564732e39589ce48e4e270f779049c8a4e0879066c9c29c192a74a705cf98bc41872083936a3833348f8e4ca784ee8203ae94f17d3062a8ac3c115616f3054d878cc3ea64346b853c33242fa60d1f294382e7c18aa56c706a9878cc1536169b0f4d8266c2de609f305f987fcc11561e2b04158312c3c6a0b450b4a82c942c521e692c1e5149e14f61e7b0bcd8296c1736173b0fed99beac24f175325635049e3eca0d1f294383594173d4e2786009111c13f956278b3f9089cb44e1f65048f5689e944e0d6506cf5289e180251e923748d8ccb04d4227860096f1c1b3e51e91b199dd942dde4fc7048f91ba4b04f0a7b0f3d9961c2f360a5b05cd87f6c15620cb10be09e3229f8f0c95241a827743fee47c7b1a39ef1ed38e17d2ade3c5f4c906a09dd0ffb830242ea674c71ea796d1c8d8e16f3054d98e74dd8d65c784ae92fc42cfe6c6d27a45a71e3c6673470f4d5c71e13fa1f0d04468260cda8e219304135bb1e3f96162b05a287c92ad8f7ac70b7991b1e16364264bd63c7f2c2c560b450b9252b1e84ca17d3058d87c6c2de60bf3054d8246c1a4649fcba63c362c3fe60d23064d8374af18f17d30fe987e4c18a609d33aa3832cac18f08010bc082bcc2de6080b05458ad3aee8f0d8b0ff98326c1a4608533d3456d1e3ce26b479a0b928f4e68f0bf304299d61ac68f095321a3c5af495797d47856482da43d116d4786009551c13f975478fd9968d2aa8f0df504fa8fa928a8f0a8b0f459851c2de60bf30b4a9451e58764a3cb0a3c5f4c15161e8b0b7982fcc15360aab1e795591e180209fd05889291cc90e444706375291ea88e0a6eb923d6f446c66173b045d85e6c14b60a7b062d8289c709d5447969b8c4dc742d4447b0b294094a9126047043c837d413ea23ccb023c300413fa616528129522418f27b870ba687c34111a2926bdc3c5e1ce8120a5b040c87f6cb139538786c38211c2f360d5b05cd8209c1af64824bac3c7c6c1a467a68b2c3c79ecc30e0a5b0fed82ac419620c5105e88c45ac30f0c01053d835ec2f360d5b05cd8211c1682088d0ba651a1e10020cc9057982e2c917a1780b943c348c97615287a8f491ba46c660a7b0f3d85e6c14b60b9b0fed9b672c90f2d37189b8d19c90465086b443c29542c5148878fb2835943fdd5087855882f44422d40878400833243d6209b106d885adc136e5b0906a282c44a04a54892ae89859418f2087920788e13c904a09d7064c83364186e0bd70feb8325418aa1e650b628886416495107adbd9f3eccc0e0b5d069191f84d486540304ee82d5acc0f080106649bfec3d6209b120039e01c1a460b5d23f082d5cc3521f6506b293fec3fae0c3706a294292f00f1efd04ae8277416ae0ae5106782e0cc351400792079ffee15ca0cdd394a5bfee1a4679faa7fdc300413fa0bb51e4785cec3e7608bb28f4979b42f36085b052d829ec10f60c5b05138e13c10f21fa1071187ce28bf771ed204d5e7ee93f669faacfddffb4fb0569fb85ae9026a93f7678314305c7ee1b0e08470bcd8356c1736082706bd8e13a9df741e13b7dc361c95427d74b37dcd8ccdb3946fb8ffb90784101d5afb86c38211c2f360d5b05cd911b2c5f70c690f7882bdaf9f70ae90b7487ba413d20a3505888348cb1f544fb91e78284c4b4d58fb840083324aef609b105d882d5c1a8a777b0b5b82d74d06228f6bbbdc27748739577b8664858a4171616f338ba56dee124628d1359c8209c144e179b052d878ec11765cbb3cbd827a416ae7e032d8487fdaf2f7697b263682d5ad2f74c6d05ae9b9eae2f7343f0664545ee2f3209950bdc82f641072608cb73dda7449e36767b94ea85bcc153668b0a33dc7dc4e3117a7b866485f4c102a0c15050a83854122a09170b1b8363c2f1e0a5f0f6f8377c17be0dc904199a1eab0f732190f7e5a1ee2d3a69bb06a2996ec11da0ced057685bb4d47208df0baf8357cc2ca0b112a4494094b04a081f05ae87d94bb7617e528d294f52bb775883043c8327c19b20d23156e596eecc0a1ef7060c8348c9e8569bb86f487bb4ad764ebb330282d743dee17113f9d8357a9d7760bb235d8357aad7717e5335dd98143ded46bbba5d8a344104e0a27330285e6c14b61ef70f1d822ecb9773c8f04ee88ddce31174bb85ae83514b106) (ReplayFast.packedGroup 6 0x5b2f04498324c3dc623a7051f9aebc1bee0ae5197b878cc153616f3040585c2c15160ceb0f7585bf415fa6ea932f0826b4146209e0b5d7c5f9413ba1ef53b7d8333451a27189233d8209c3fd2312abad7c78ec119155afb8578348c8bf545afbe329eabaf35f5afb0ba687c34111a39a51153831e42ec6167b30c38216c3ea21f5b0f2382ab41c3a0c20bd57c33243dfa48af37fd8200ca15e0cdd057296cbce4ee752f0b7e82bf4e10209a90b7982a2c163653e10fc4522be16ba70af86919a742a15f0875045f85afc3c7e0df70bf282774edf64c5538c4919ec3fd27dfcad97c20043dfa0875063a829d42cea1e75045f85afc16020c812c975d4be17d67de50bf9929dc1a360892ac97c248cdfb9692f8476833b415da1eed3117821d4117e16bf051f878fcec5f530906a29ee1cc2ca502522939a8be9c4e22b70bf297d94a349622fb89e9c73ceb9e0d450b4e940bccf9e17e5040787fdc1a1e6165229394c24a34a649ca817c300413fa097506ba82fdc2c7e093f04ee9ee1c169967cf84fe87f4cd0ce099305c98343c2efe0aff329683064a04a4a1caee7c20042d7a095332585d73e109e1ecf05bb8793c1a9e53090bf2835149c4d71cf85c48337415ca52cf042787b3c3c9e0d4f2984835149c4e7b87229398594a04a22b7056e94692a59f0cc93efb9563cacce6f4f0b649833ca19d74cf840085c6c193609f30ff98322c1b161f893c1282122a19f4bf72e275833e177a614f251e8354ce1756f4f866487bf42c52454f30a7859541aa61e35054a85a548d8e56c70b798342c12960ccb06e59bb1c14f21ff12933918ca8a9f17d330a7878cc153616f3058d85d4c84c9614f869183324f31e1e352c2785b24b89e0bbd047e928f4b07a717b05f985bcc15d61f1b054d827cc1c366c66ae27c33242fa61e333f1d82a6c11fa16f30f34948f2b09f0cc90be99ae3c3c660a9b04cd85bcc3fe60a8b067591b1c1896717b0b14823f43d525b8f84ce87e22d71f17d32ec785bcc19d646c738bd831cc11f95d8f866482e2c2c520ba934fb5563e11560aab26fb85aaaf31f1efd0be9821543daa4bf72e47825cc14e608fd2b3482c6c3e360c9b0b7982fcc3fe609ab05b587dac947a0d8b040e991c41b3a0dfd26415723e199217d30f1982a6c2d361e9b04cd85bcc13e60bf30ff982a2c3d9608ab050d82c6c3e56758706258374c16aa1f930b148794c155208530f7e927dc3f0616430b8982b8cff4e0d453a07823f4197a099d0fc4829c4ac1e09bf0b1f824fc3f5e0a1f37fb826542f320925059e9d83ea99675bcab07c27f43fa668670bc985dfc15fe089f062f835bcaf62467d229394094100e315f37d35d03e199209fd0fe9878f413521f8905f89bfdcd0ce1793044f8317c1ade7ee12bd85bfde180209fd04ba82dd42c7e1faf06a898c746fb6172ca5fbc33242d920d5504b49f8ec11f97df78f75837ac17d64df78b7982fcc2fe60a9b0f8d8346cd8cd59f78f2d87b6ad3ef16bd047e527de1bca1ee50ff7547deacd20b1b064d85bcc3fe61fcb0b158362c168a4fa6b37bdbe24b4ee4677273b999dc16ba0d233e7b828d485ef566711a95f3deb2ee0a4f043f829fc187e083f2a01836fcf5ce08ed067682efc1a8a61652a44940948eee16650bf2837943dca43d70bfb59ddebfae0c20a3bbc5f4c9aee5d772078925dc133e08ab245d85bcc1aa625c6aebbd5edc17124196a6bbc2b941aca1f6520cb8267ca50e0e1eacbbdf194d2ef608134b3525de709e55d120789209415de086f04cf996741c3d4e778ba7834fcd2ce17beb33bc597cf4f54677840082604f0ed5a77840085a04c8ed4a77b6db85f4ae4ef17d32fba9df94112616fd06f59f79417e665b70f8d9cc22c8ef1e8134b38325af0ef080106c09a1ded2ce0cb6a43bde39417561fab0b7982fcc15360deb048d878cc8eea0afcabdbdf6dc14be0d3f041f837dc3eba16ed3c7282b94175654f10fd55f6de3dfa1ffd2cdb5b6decb6e167304398be4c15f965b79f7385f4a8b6f17d31e1395a6ab36f69670bdf8325c1abe087f053f830fc196e17f726368337415ca08ed067682bb43dda0bbf06df83514a04a54892e5b837943dca43d6ae5bc300493ae1f810ba0820342ca25fd72f1b93cdc2e6a17e91b1985cec3e76179b042d85d6c2c765dd6a79bc2b2413fa0c1312c882f6c2fb61fdb0bcd8216c14b60a3b0b9d82d1c3eb61ebb06e385a9c2e4e676d061087a8c18b217c306e19b05c15921e2935739505c18ba1e88af1bc27f41826783712c882f6c2fb61fdb0bcd8216c14b60bfb048387d6c2e4e676d061087a8c1b720c5905e18387c3e8a08653eeb5e0de2e6a36330b9d87cec2f36085b0bad8349c1a0e5bd6afebc200414e209f122eb9831c1c3e09213ba383122b7af0c1333b6830843d460c59320190f5e1c3e7dd7b9d38267abbaf0bf10b449175c18420db9062c900e28baf0a7104f887e24ee8e0e1ea4ebc300413fa0c1305a082744aaae1735055a8d8cc2e761f3b045d85e6c10b60a5b05ed8201c138e17c7069385b6c1bf617470bfd85b1c3e620d5104379cd5c3d461fc30be18370ca32e09850fb682db417e20aef0b16878b48eae0a7122a387e228eaf6b57052e859742e396b578b3e837747725735784fe87d0c168617b9041c82314133e082539d38387aaaaf0ac904fe8304c4b227cc905ed85f6c3fb6179b042d8296c15b6177b05a387aec2f760afb0f2385c9ca0ae086f0f3c9e15c195246e72acb82bbc3d461f430bdc820e4c24e099eaa2bc7f4c196643bd19af5e15e13fa173d04a898aa46fc659e6a82bc2b2413fa0c1306a89f65c3d461fc328cb9565c2f720bf1065485e642e7a0b95070f831a4ee8e4397853887e22fb2f09fd0fa18b0dc2f72229504bc5565e159209fd0be18370ce82e5196b4cbc27f416861743044e5465e13fa1fc321b35065e2fee4a972f4bc28d446a60b8b062585bcc3fe60a1b058d8266c16ba6c66a54bc300415921fd32d73825742dba540306df9eb9c11da0ced05df8b89c1a8a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e33054d87a6c3cc616f305f987b2c143675870b898590cff4dde818ba9947db3d0309231468986a4104e0c270513833b42f36085b052d836dc17b6080706fd8341c3ef60ba70f3cb0a043c6a0855564085f5c833a7cbd055a836e43f89c2818664822542d2a0c250b149433c12a678c6d640c215418aa0a370fd282e943ca60db93c638289349030cc5064a9dd1c3c6a085560408a3442d4608270bcd82eec14f608d90bdcb7c04146e0bd95f8070207be020a374f80afc068f8e17d6ef80e1c0419919f01977b82f6414f6325705d263c06199217e506f287b942eae0837051b9dd1d0e03697d3862858a376030d790f22a0c042cca17e506f287b942eae0837051b827a419ba77474b009cefb0603ed0105aeb18052c02d5010f5b7b40615ca1f650bab820dc13ba09953c70754061a46d6010476833b41b6e0d517f008a344104e179b05ed8201c413a1f31055a830642fa243e10bab85f5c106e0b857b007f807f402506d29ea820dc2fae09dd05c285d5dec0347c75b00c2a54d68dd601b1359026b2c030aed0691989acd3a1c601851a858d485edfa018bcc826543f8a3ef7063c7a806c73e0d8505c285e14108a1635061a9c8fc11da0ced057685bb41a26553f780077006f35e5afb20f07b006ee8e9400d600c27f43f321f510fdc87fe43fb25ea0ca00c20042ea60c0939438f53c1ba60971058d85bcc15e6162b0bc0834841949f001e000821bc12de0d6f063796fbc14ddc00184fe9a3fc149e0c97043f829fc196e083f0577836fc177e2e6706a89149cc2ca502521a487cc417b617db0fed85e6c10b60a5b056d85cec2ef60b470fad87aec2e4e3633217f85fdcc4be6aff2d7f834d4116a633f2f9682ee43fc65a20ad7fd4bfc50ed6aff8ba087e64101a6776a97fc3004a0ae0b40a17fc3004159217e530d29f59cfc920b411c089f65c195255973e725a3fe13fa1fd3239f985fc2fde16ef0f77950fce4ce600306a89ee1c8a4e616528128827486fa0db5069a822d42fca22b705ed85f6c12f2179b042d8369c10ce0afb0f7c82fe4a34a08590fb196db41305617f84fe87f4cbe7e53bf05498264c1b2617930f2b879dc17be0dff05ae85dfc15fe0d513dc3940942fa21f3105ed85f6c3fb6179b042d8296c2e7609070603834ec80fe0d0f0bf28b37a80ff47bf2bd88227cee8e73bf062f82f642eaa17a4a3dfc37943dca089f062f9dd1ce77f5b471ea754efec87e543f39339800c83da0d3506f287b94906a095d395f85f445e3a0bdb0bed87f6c2f36085b052d82e6c104e1f5b0f3d98cfca34a6c190ffb8367c123e0a713ba38f53ae57f0cc9040782e7c1a3e099704db87dfc2cfe08df3ba38f53c2ea61ef50f388374c2e9a0b1b050685bcc17161f6b2e5657cfeae7e177f057f9ee1cd74d573faa1f9800cf87d473f84fe87f4c2f461fa30431835fc4c660cfeb19fc300413fa0b412f9685f643fc6390f0fdc554fe180209fd0fe9825d416ea1faf0677824fc2c7e0c3f0be883544dfee1f3105ed85f6c2f36085b0b9d8791c6c661f2d06d99a66ae47f6f89361f821d4109e5c3ebe1fc2b7490695c3f85ae9417ad87f525f04c682d74e3bd543f84da9208ac87f17e5060c9d97cf3866fdf1468960e4129a1e2706dc8356c7f027be2b7efd8f44421e0a7b0b3d85e6c10b60b9b056d827ec3eb6746d0f2682934bbbe1f9913f05777e18020b410bec87b4410c23c0505988bedc4b520e09044289edae3bf08010f7e9c17c18ea0a750b3a879d414060b17059b8297c1a7e08bf0b5f82c04190217af0477964bcb9be5e5f06fb5737e1712535f04da87b942d3e475f051f96c242fda209d0f7a92fc48a4e0bdb056e85e6c104e175306049009469be0abd0f1f51d7e8f3e0dd322f98354c153659dd22db54d7e90464b4321f1828fc3c7e3ab7378a827ac1bd609f305f98242c3cd60c0b0f4582784e5ca0c490709952946e7d5e5f8bf28306413ba765f98ac8ebc4421e3b09157b5e97e15920d51104e82f6c487e17daa92fd39dcd8bd625f8fae833742fed7c5f841f87d74c8bd6c5f85ae9917ce0bd745f85679a59c10fd645f852f820fcbe8a605f3c725a17e1b1e696706af5c17ef8ca505f8691989aac0bf0bab0fd5821ac2de60bf30bf982a6c1136590b06e951e7e16361f1b0b7982fcc1bd616fd1eb382bf2c73f66f704c69be241002551f268f91a7cad3e419f0f408795cb53e08ed067682bb4132e762f0b4b5067e1002667731f7836043cee4b1f24b355a7e2ece1f5731f751a7e2e2e173731f756a7e1992471f04148795cae3e17e505ae9227c15d20bd506a282774de3e0997344f85a5c2cc621ceb44fc5fb4d75d489f86a28306413ba6f1f04cb8923c1a466d74b78fd35b417da467b3efe55c7e1ace09e93ffd51c7eccee63ef0f3b9441c963f16650bf28379416ae1fd704f483374ee8e5932a68fc315c18ee63eeaa8fc33242fa617dd0fee85cfc2dfe0dff2f0f9447e3cfe0aed05ae9f87e691e1f7caf0fd9fbcafde1f7f290f8303c13d20cdd069189d841bd60bf33b759d61aa43f17e505ae87df41bd60beb05f985fcc3e360d1b06918324c1126587b06f1835943eca09ef04ee8798c2f3e0b1f0522859bcb1ea395eabf7c27b4ec5d67ef8476833b4ec5e1f7eadf7d149ca612616528129ee1cd45d63efb33b97a5cbbdd7def869189842bbdf08010f7e9a4bcecde456f05c0824641a32084f056787b3c1a02088132b797bbc17da0d4eaf77c5f4c2d5a3a5f1cfb8258c3dd60deb05f587c3c2de60bf30bf98791417160dcb054d8366c18160d1b0f1987b8c137a7ee504498323c124660ef05bb83374e3c960ef866482b242fca78a510878f23c14f6179b04dd8241c3f8e39e10f6e8254c1ae6165506aa87a3c2c520bd90554832a412120dd11c11595be2fda1e4ea2b7d45bce2de596f85ae9a5bee15e0d233d735c5be17da1e3ea8b7de9bc2fda0a3f05ae9bc541a4648a911d35d9be8b5e7c652d37821d4f4df0b5d2ad7569be100217d305ae9bc54ab5e08bf0b5f82c041902) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c1126b6bc84413ca0d9f5b0882d041736179b05ed832c4fe3a0bd10b77902a5ec23e94106376d84613fa088d04e8832c417b61fdb0bcd8296c188e17870f6682d349fda0bf506e1897b3e4230c0104fe8d084168209d115108e58c2f360dc3062387b349fd99c11860082cd43d6a164504a29dbec2dde0c6f2ab6ba5041b3ef8110446bc503f0230c0104fe82d3417ea25ed0fe182f0d40220b4105cd9c1e42f360af13ad76804613a20b0915b16004613faf5e105da83064103217e91b1985fdc1a1e080f3a0485cec3e764f09281285e6c10b622b705ed8591c2e8ec3e12390827d41bea098328548370c13a20b6d0b1687cc387c30c0104fe87c34111a25ed05a08ef8c1a862cd30f3687cc3ebc30801060085f4d2ac20a7f0bfb82efdc1c28ee10f5a82794a04a099f05a0828842ea60dd3058d8226c2de617f30579826ac16d61f6b054d87d2c2f02081d16af827659b018ee1860082b2575c23a4128129f3243fb60b41052d834ecb341bae186008332415920cb50b228251415de086f74a08267d11c20b4104e882c2591821f490bcd834ec2e7609bb052d87f6c2e62095122ce832a4197a0a69047e858a509c30ba97c70c78d412aa35c70b798352c3d960a1b32fe623861736d0c10bcd904742d769940f070c2b242ca20cf10406a9d842e620ab105e887ad5ba8208c90f1d85e6c2e760ac70654830748285a76184fe87f4c17b617db0fed85e6c10b60a5b0b9d82b1c3eb61ebb06e385a9c1a760c2104648352417cacd61060e822742e3a0cc30f598594b9ac30ac906849b39c195251a104376558743429061057f87bd41802fe610fc0833c512c2b16105a6b8684cdd98961bf3a87ad4ba05b16184fe85f0c4bda1f4306a1968743d6a51ecff30c5a74e5420a6f673082d35c3422d3ae730c3005a8c2179b05cd85dec13f60ac7041382d043cf20c1d0bd0836843f42a26106a4824ec1676085b0f2d8371c3f0e1f273d8e6898614e20af10fb88347c15320c950f1a82154e6e2247b0f7787ecdd282f9c0ea30c300413fa0bdb0f1d8361ca5e217c3370e87ad413ca0cb12c4e82e7c1b4250a974a0837443ddd9061860083324159209fd0b4e87bd4e54291a105a6907843e1a088d5ad082d0417360c5b0b2d940942f360a5b0f2d87ad417b61e3b04e38e21c11761ec704648340c16860c1d053882bc43ee20b1d0654878f414d20bd10b1485cc42f2217a90b4a82a543d5db5a184fe8594419e2a9a112f687d0cceda5a1d0fad87ad410b617db1d206a68613fa0c13068188efc1346576d06e364686f70ee1a18f5a9dbeb43430d0f04078300415921ef56ce0b050590420b35065a85914128a0cf7047bba5042deeb9215d90829c52942179b05cd85cec13760ac706d382d04183a088d04e891c84170e1787042d8296c18760dc70fed85cc412a20df1065482224a8ae0b3d062982c7329430c01066482b2413fa0bdb06c38271c8df60b4d0f8682234710e0b4105a18316c2cb60a5b0f2d822ec3d8e0c1d058e878f42e7a08fd065487af417a216290b9885a54bc85d72185258592dce4316f304f982a6c1c36171b36336ec861802c3210bcd8361c138e46fb05a687c34111a388705a09a65cf3ca165ae190c30041736173b05a382b1c16820c1d044691c84170e1787042d8296c1b8e1fdb0b8e94cf43c7a0cbd047e6e486180209fd0fc085945b442179b0fdd82fec120e0ac70413a8884183ac6210fa2827c52c4209830f8691c84170e085b0fad8371c184217c5044e6588616b20a532c01830838c4309fd05d287e9414460b38ed10c27f417b60d870b2385cc48df60b4d0f3687c3459a6e22186a1897b344430cc9051d82b1c104e1e89060e829a417a216290b9885a542fb61fdb0f1a8216c14b6095506e385e1c2e4e7b1d6c10c29c413e20af75410c2a65f381c821860083324159209fd3dc393c24a04a3a413f3a82d3417b617db0f86822342f36085b04c182d041476173b04fd8369c10ce1f5b057d87d0c1a86165106109a6245fa60a710434827c43c7a0b3d0f36859b414da0ca9057b823f4877a5571053485af41b121629069282a55f3820a99047b8c9fc3ff209850b5a83694b159f9c18be999dc43c65d9c1860082b2413fa1fd30f5a836d41a6a08b53dc393c24a04a3a413f3a82d3417b617db0fed87c34111a179b042d8296c13060b4106d38219c3eb61fa70b8387d0c1a860b433ab8859441842698917e9832cc10d209f10f36859b414da08f30ff285a94aae1fcc18600827f5a1820b410446827459182179b056d8209d71821eb53c9e9ee1ca32e0b4d0ba18260b71831f49059d8796c3f0ec0c104667230617b61e3b1d2087ad43e91d0c185cd940942f361eb516de70306180209fd05a685d0c1bea098305a087f0c13a22b62c7a0c3004159209410bd887ec418e20d770bab82adc3d6e0c1906a4878ec12760b3b0bcd8216c3cb6082706e387e1c3e4e471cd1a0c2514fcf9c341857687e1411466a42dea0d168413f9dd41856482cd4196a1eb526b38a77c3c76093b069d85e6c10b60a5b0b9d87aec3fb6429d0654a650612a261a0f4a0cf21cc3f9a94192f682d043e865a1cf8a0c2d041736179b0f1d82324b5361f48e0a0c30041592672106c382e1c2f0e7b870bcd8216c14b60bb5059a832d41736173b0f5d87f6cb279864185aeb1803f4830c010564822e5d40209410b5885ec43f62087106388799c19ae09370f9b87edc14ee097706bb8210558826967055b6b106131abb0106eb85e1416bac60167c08599415ca0d650fb285d5c146e08374b00827743d6e3d770f7a878ec1276179b042d8241c104e0dc7146882274bd0676e1052982cd4b6921fa4e7c0df7dcab1e56674780a0e042eae960104ee87adc7aee1ef50f1d824ec1676179b042d8796c104e0dc70fc38a344c3e20ccd0f1e823b42df9838186a2a58043d6ea481041ba7a041a468d80e6c0d773c3c658d81ef40828ddf30216952c279433c2fe209533a6790993f3031e35042aa7c042faee98184aa87bf42fa6) (ReplayFast.packedGroup 6 0x1e34df78fd4c413f9def184fe8380dcde20cb50b22833dc12aad8210610a58851ca1e6f18fe9a2bc414e20e1d04f882ab415ee94d1054c832cc3f66f9c0c578c27f43fa60c2133b68330c11860b590ba6832745fa61f450b3682cf43d0a0cb30fca82ce43f6a0b730bd2753c61552c3b0ca78c2b243fa60855049a82cd43e6a1f690f1a90df474820bdb0bed820ec2f36085b0f2d828ec2e760da70f5d82bec150e0ca904a8b5dc411aa60fd0659823dc117a0c95317d75dc62d3a0988cbb8e15c41aa21651047bb6dc59ae2eb710b7b76dc617a209d11df17adc786e2179b05ed9fc7419eec3b10b4abe38326e3640328cb967dc160dc3718600827f417360adb041382d04111a36dd0430735c7d2820cf70b228bc74a04a0bdb0bcd85d4d40620dd2c2b8c200419921ef561d885b241552ec710b7b85d4c1ba60b1b044d85bcc2fe60d0b06658372c16d61f6b0fa582075e4e2ea71067b859145e3a17d1278482f6c2f3609fb2ab896df4197a16b9626882c841b39ea71f4a08315415b20a79213e7c9c610aa0935059a878d486fa3a41213085a5417b608f70bcd988a4b1f9ec718564a91c410aa0b350faa878d4195216953114823db48e3847104e8adec308e30ac904fe85cc417b617db0fed85e6c10b60a5b0b9d826ec120e082706d3955c43c8e178706549515c167a172d0556829b41ac6174d32018260b6f630ac90be882f44195250a90b9d87cec117617410bcd8216c14b60bdb043d8341c2ff6a3416310823dc3e8a09f168a870ec6199216290f5e823f4947a0bf33f1d87c6c85c9cdb1860087ad41b6a0d35045a8277417ee0d0f0ffb9ee1c86fa4f0928128e90417b617db0fed85e6c10b60a5b056d828ec2e7609bb0fdd827ec17f6090705a387f1c1b4e1f5b06038791c3f4e17074d9882d0413a2088d4e58a80c410c20bd30fc9a4ac412a209fd0f7a85cf42e9a0aad28cb8965325630ac904fe832a4a8ae75710f7a8260c3f86174cce58c300415920ba17c588354412a208f70f3c832a4e6e20889067bba5042dedf8b1866482b242cfa0add0f7a85d35be620889065482aa42e7a1629439887af43eda08fd053e87eccfc75df318564827f43fca08c504c4823a4ab2e1f6d04c1a1cc43e860b43070e838930e6309fd0ba682ab41b862594cd98c30043f02165106fab98c52c620d250b7285a94154a0af74c9883084159209fd056e87a2417a208e94a988260dea631f0d0ba68370c3ed9953184fe87d0c11860cc33ab885d343e5a166d3d50664c619920ac9053882b741c3a1e890556829a417a208e90b1482a543c6a8e31047b879e4153273717ce08255419ed8e3184fe87f4c3ec6176339f2658c615ba0d88f318e08c50c6209f10ff2618c62dca1f450564827f41a3a0e1d0b7885cb419520bd12a2b833a4eae20a6d04c1a60c42e9982318564827f41842a8310b7287d15f062174d0f868260c11860cc334c49200ceae2173d2a2b832a3f06309fd33b6897b530631fc305e182993506316f70ff28796411ee1e7974a0833dc2fa2657cd018c300416820a2104e88223589a20cd92cf27bf461592745f34b385fdc1b7e092f061f829fc18321f850451833949d067df72ac79599c11da0ced05dfa7545f3a21eb5045a8279417ca1e491d209f324133e0e1f0bed8216c3d7685d10654829a46f421753054a8374c3c6a0b1b0b2a8809b0ba3095120d07e74618020cc90564aa344a04a3a413e6482d0417b617db0fed820ec13a2179b042d8296c3cb609bb0bbd827ec1b4e1ebb0f23834ec150ecad104a482c241c12099f065482aa412a2173d3f2498aa42c5270e7043772b4615921649048e82bc41c3a1f71070f832a414d254571bd082a543c6a08554a689aa6cd3120aef06a88315556a2086eca68c7f4c17660ab30fda7134610020b1b044d85bcc2fe60af30fa589b7351a30b35065a85914128ae8510577821bc133e0cc90564aad454ea20951208e825243c76179b0b9d9748419520cbd0534823f509c237a0d3a8c300526a20949208e82c242e7a0b412b54831a356a30a7105788387c192a0a992bb2be70326a30c010f1d834ec2f360a5b05cd87f6ccada0b40cea8c300415921f810ba085945e0a216dd0406833c594a2164504a2ba14415de086f04cfbe9441552d151065482f4412125d2d0b98745462e76179b0bad83084193260ed19218997dbca30d4b0fa585bcc2fe60a9b33736394613fa17d312c987d141c060b390bd28794cb46a0dd2fd28c33242c521ebd0f2a960f45bbe5e02e528c2b2413fa1fd3060982ac417b617db0fed85e6c10b60a5b0b9d82b1c3eb61ebb06e38329c1a760c1d4028830841292099f0484832a4fc92173d2cc48327411866f1cf428c5914128a0aef74a0821bbe0a31eb504f282ac4133e17db042d87d6d00a3175306e982c6c113616f30bf982bcc3e9654ecc7c8f6e449d060d850fc29f00c3dae0d2f31358248c3e4678f1049776e46180209fd0476833b42dda1eed6948878bc115e0aaf0f6b824bc3eee0d2f05978306543221f8106fa85945c3221eb5069a99bb49e123a411c5087c3413060bdb0bed87d0c1a86179b042d8bf4c3eb61e6d05368308414920b712ab878646913a641cd0c8c3005f982f6910b32835943eca082f0fe7904741612177113077da4618021ef548d094a848e427c0305e782234ab1e0b412812832d43d6a749b4470957f4105e659d0fe774a4618020ac904fe87e1411460ce53efb9563cacce713d47a0b5c85be22097506ba85dd416060883049f858fc187e0bf72d5482d34710e0c190fc39ee1c2f361e5b0f5a859142e760b3b20a1833bc19521f4974a0824243d3ddf118600a00442cfe0dbf0bbf87fdc1832f1110fc0833c42fea89615688b0c443d6a76fb046482d343c76093b0b8687c342f36085b12f682b1c1b8e0c1d34cb70c461562e91106288367ce81209e5278e96fb35a230bdb0bed87f6c2f36085b052d82b1c1b8e0d3b0bc385c9ccfda0d4905a6879741839e911bf8e82ac42dde0a517b087c4461802)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d0be19fee3d8d30cc90be9a8aa4182a0a15070a82454142e1637049b8363c14be165f0f6f8377c17be0dc906179a17c3f0a08a3067282634e90a1ef771d4830656752175f0576827759f5208df0b318e97b9f5316ad05f69820dd7522a931c2d8f3743e1af21106d799ecc2e8216630fba9590bd75309e505f28327c103ec6a913086cea7c35217ed51d48237bc7531eed3d0268ea61832c9a90f5a834d413ca0be527848e904193e081f05ed85e6c13f6d9a9058d8226c2de617f30579858ac3e9699a8ecd4c2d74a6e599a9bfde82b652552176ee4d4c27f413ba4efb3b7d87bd487822a92f0d4c27f419da7a05060c85fb56d5209dd15499820c70b617c333768b4ec7cf5b6a984f282f94193e081f7954b1aa610020a1b070d8246c2de609f305f982bcc1456174b16f77caa619261e6336d0836bb255317d13dbe78aa62e4647e0d154dbe243dfa17fd6e547f2a6f46a0bd2de54de8d41ba5dca9840087bf5b1520e19048c82c3c3f0a08a306729f40c1a961f4b0b7985fcc11360b5d6d24762a610020cc9521482a0411220a910f3385c5c18ae1e57070085c0413920ae72d3b87e1411460ce504c6af4a416ba61e77d0493a0c15d209e906f4820d41ace1ee169e48324c1126b3290be9878cc153616f3058d961eb665317d30f71821cc132e0dd305f6a94a4de861696de94c23b419da0aed04cb85a5dfc520ae904f4820d42efa0d677d04a94a6180209fd0f7a82775234272a120f091c843dce17c3044685de56b420a9905a085f9ca04a0be5065a9b893fc530c0104fe82d74fbeed8c90f7aa30a544520d67060c82775234272a120f091c843dce17c30446ad68416825025065a87ad42c8a88e137128379c102e3c870bf3688a62fa61e333f1d9ef1c153608fd0b798222c8d8e0d712dc7630a612a616bd06e989e4c947994298f4c8798c11f1a429840083325439216b10f58826c417621737063b879dc12021f010b6b9e1dc3f0a08a306728263416ba61e76c64b872416aebdc906f487b85a792cbc92f3e85adc13ba17ed0f7a9160c93f60ced04be826dc173a91a1050691c8397931f6b047585bcc13e68cc8e9e4c7bf412360bf30ba587c6c3d72164305e96f7269d0608ed067682bb4136e16b7060c830043dea09dd22c1a4684aada0b4d044687c356b420b412812832d43d6a164544709b89417ae0c371e4387f5bc39309e90fc4687270c828289066e82b94186296c9656487b5c3f0a08a33efb9599ca806d6c9e524b0ec32d93696704978228c3f0aac492b33b632417e6091b0f4da09249679cac984c6b01249d067df72ac79879caccefa090476833b415da713d6c648348d6991ecc98b79827cc14368cc9858d85a6cd8cdb4c9e1d8833242d920aa96524878bc155e0b2f6864834bbb1930a8b0f458362c2de60bf30ff982a6c1236ec48e864c20043dfaa149054d85a6c3d3616f304f982fcc14360b1b0f95836ac11d60df30bb59d61c1ba6081d0fc98794c2ea6095305a9820bcb09e7bc706c18590c3f061e350fe785c4c10aa0b550b7282b8cff4e0bcf04a2b5124132a502512f6969c410020c012641b652413c21741046082d043f1209d105f8a4dc3b2930c0105108202416820b9d04f8950243cb20cbd0fb19d83c1249a1498be995f4413560b6b0fb5820743dfa35c706fe9773b9c930801462485a542cf21e3520618278410120b21341887e742ea60b54ed24d64c41ba59a49857985bcc14368248e524c200558920bf3048d87a6db892824966248c8ecd4e18249857985bcc16366c66ee24c362c3fe6ec49864d9b19b58930df33842731263cc23d32c624f0ec42d2ae9810f1a75126128a0d513c789ee1c9e1250253b628e9042fb6085b0fad8791c180209fd0f7a85d34111a1f0d05a0b47c41305c04986c282e143f0a0dd53e0185f3c3c5e08af0557ade241a265c3edbc4c3324159296013135834bc11da0ced0f7a83544165e17d13dc393c24a04a43490f9882f6c2fb6179b042d85cec137609fb06d387d6c3c8e36336944820bc2eaa91890fe79dd1d5d1208b54744a262419520a690b14879c43f120bf12a2b87d8c167a0aacc4c4c332415921e290554b1a2323130c0104fe826552512174d044687c341682098304f89b5b35d1377477b44a3a26e68e1f8afb44c33241592da890f1482aa4172ac6898b9e858a4f4be17f121cb76a2619920ac90654a11c414d20bf10b14879c43f11d289f600b7a03251309fd5ea08260c12b24b08c144c2d752c028f910618ad2243dae17570fc299df413ba0ab6da44fbf44131aa48906729e74349130cc96084bb82502124e83389e9f7dcaccefa090b9a82ad4136a0bb5060c820642fd236330476833b43eee0bf706878203c3fee74090b9d87cec11764f09281285e6c10b60a5b05ed858ec10f60dfb068385fec15ba1ef561d885b252a1216f70ba98374c1636089b0b7985fcc1a160ccb06e587d2dd4e20cf70be896df43e62c4d105108ef8b2a13f9090bc88354411ee169543047e426180209fd0f9885f4413a20b413ea3b18843e8a09f14b108260c3e1a64030ba670426114679d0c084fb8249d0608ed0676ab824994dee098fc29e7435c13713d3efb9563cacce79d166d88277417ee0d0f6d0487fdb0c131e991b557e8263d96e72104e5768272ee294f1480485e441aa2165104a8b6dc411ee0c010f7ab0ec42d2a1e35720482e8518120cf70b229c9f486fa1e78c604c25543d321e63057c8809c3d95e409860082b2413fa3be305a0823a417361f9b04ad85e6c10b60d5b06c385d1c3c4ecdf0c804c2b25dfe20bd104e882b743d12c3b10b1d82aa47a1deff1856485cc417b617db0fed820ec2f36085b052d8796c17360a3b0b9d87eec2ef609fb05fd8241c168e0ac704138369c3eb617bb0f838791c1b8e17870543a37c5aee208e904fe87bd59be3bef11264637c618020cc90564827f41a4ad4f10654829a411d20a890444858a4183a0b410f7aafbc41306a1f1047bb47c6dada1763070e82ab343e30d790b4a879e5bde2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b062d85e6c14b60bdb045d8d8cc2ebaa459067682bb4165e77b106977d4e618020b11129382f841822091110938d1dc192e17bf05af82a5c1abe1fbf065b821bc149e0b4105cd8316c2f360a5b05ed822ec6c669e39312fb21633c730ced05768b99c177e36bf06df7d8e613fa1fd3054185a0c2f461fa304318318c3e6608b3062b8295c18ee0a77056787b7c117e16ff0fff87c0d687208ed067682bb42dda301b067f835fc10fe0d850fc2898cc162208aeda1cd70fd3fb2a799043fb2264d2de0cdd06888383b707308dd4c2c760e62fca0cdd0bbb7a0e617e660b4d41cc843c416e0a7b64ac89cdb6073c039701ca7f6560b1e0398b76b8e64107dc039ffec833741bedffd9e44c87d742e22083ecfecc200415d216e90f74827a4146adbd90f8b82cdc3cbe0b010640837dd91320c611eb076f6615921fd3696ca9764162a1f150f1b88d4c17160c4b4d4c85bcc3fe60baf050d8266c128a17231de39f80c44ce5375066f87d7c15c61f6f0be899aa34bb30c010564b2b6446a60b8b0fc58312d353216f305f987fcc1a960a1b06f98266c2e463bc711338324ca6ea0ae30531945d418c24281644c87a4413220d91054b82f9c1b2e09e706228bc7417b617db0bcd8216c13f60afb121372b6612ce0b57644c83444f0edd2d9d66c85ac412ce1e370bdb831dc3cee16d705ab85f9492ce6876d66cc8d4c17160c4b0b7987fcc1436099b6fac8345c1a6e09df0fef828bc13ee17e506a2824458c02285706919f7bc12ba1f5d066f8d54c3ebe0b5f05d78ebc54681df59d3cca9d649262c89906ab82a5c2dce0d2306a294dd46aa64322d3acc2d9ce8e2c898c3acc21d4112e173704af965bc15d209e9051a88d4c17ee0b8b062585bcc3fe60d4b050d8266d3ab21e2f0488b22633ab39a990b919f80c11260c9329ba8ef1c15c6517506309926b4ab371fb317896beca70e1f6f054f82ebccb3a0c1ed4acc27b50531c9598ff187f642f3609fb0542745679132c8590b88a0565cf32e858c0acf9e6416cdfe598600827f416321719067382b5c3f1e0ccf562c93a0d4f32164f06a2b9e642eee17e5060c85ee414f61e7b04bd85e6c14b61e5b0b9d87f6c1676a25904ee8bf0344b317ed05f68253ce0c20b4f1cfbaa264b82a779ad62cc3185c8b2170f7154934942eee0d110b27791674f323476d22cea165d0b270e50489a61641622c858cc2cc2634be75e8598507a3e6350b31f2f502c721663f7eb058c42cc263419465f3ad82cc7bf51f3217fd502c78167f73217d2d02ce016580b3098d3f9d601669d0617850fc2824bdb152f39906309acf498e18f99ddcca75a58f32a7991713b9e661a464c6cd3ccc2634d2cdc799b49882634d2edfb99a3ce921db77331785061aa75a418c28b9959ccbce6317330b113e2f7ce672c02d600d9ccc7c8c122670e5171378e661622c898d1ccc22e43f0ab699067685bb41a9e0a4f644c831841a222d4f05bb87e6c18b608e5042d8296cceca0dbb045d8352c2e961f4b1b1985bcc17e617f305c5837ac1316084905f88332415920c090bf887a3c2c520aa93238832a411fa0bd10faa936236d330ce50451aea632d330a170b1b8297c185e1f85714c88fdb75334a49055c76a662e464c6ccd4cc5c8c6aa5ea998b91a50a43d9609cb0b79827cc15360e1b6e4c78a6615560bf30b91ab12305330ccd0466827d4e38ddc99a4fe85f4b393317d31e79833242fa60a950f19858a4177a4a3cca4cc5f4c192a0a991d07878d42ef21e3332f0825cc11f9e8998b91b45a3513309631d2f7226615921fd34eb482f74187a0a3d0b1e85e5c2f6e08770fa782b7c167e1f3f0f7f82ffc2ffe09290694824cd1432be190f97a046416bac601728c85f955a32dc1906b287d943f3e171f34b7823b419da0aed047f825fc1a8a0c191d78bc864156246e90b28914735a330d850bc2879bc18323af1104ea580412fde519850782b95b83217850f37a580412fe0d510bf687bd42e5a16470f2385e6c10b60b9b041382e1c51a222b6c08cc25758c02ee18df0cc7e1411460ce557747b86613ba0a0f0572b70641b0a0b850bc2837bc3cde960104bf85fb43dea5c3f318e833b42e6a0ab504da9c2cb143369670fdf7c86618020a7b0f3d85e6c14b60b9b0fed832c4156209d12104770661a46aee90f97a1fa416bac6012a019f7dcc3ce56677d04b6324ab1e91e930d4825fc11da0ced0b7687bb411fe1fbf06a287bd59fd21e6f4ff48283c2fca0c1926ce9147419e2678ccff4c3325876216c973f473fa61aa254b30b96826d42c8e29316e0079fa62d2a8c4972f4878d30fd30cc904aeb1804a8067df730f39599df412d8c92ac7986a412fe08ed067685bb43dda08ff0fdf8351555d21ef561d885b2543d21e6f0b4aa31243c6a91e972f4e17a416aadf016f40617a62fa616bd0539823f41ba66471058d85bcc19960b6b0fb5820759c9191e98b95bb3243e55a1e986a8952cc2e5a09b50b238a4c4f35d9ee98695b9c841655aee9845c82d758c0254033efb9599db192558f33be93a0c12fe1fbf0476833b595d2d6c95574c2774141dcae984fea13a558920bf30f4da692464760c490f7a829c42e3a09c706e382f1c2f36085b052d82e6c104e0b8704a382d34456e0b2d0be1b888309d309fd06098283c183254b30f7aa3da411fa16bd7e5487e4c163a09c706e382f1c2f36085b052d82e6c104e0b8704a382a9ce63a22b6c7b4c33243dea54b30f37b0ec4175209a90f1a8215536d217530b2aaf2a336d31f9f04f299e3419e20af10b8f82a64ba86f9c10fc982554163a0def04e3859142f363740ceb4c33242fa6fa41763485f743fba163305cb82edc3f6e174f069f85cfc2dfe09ff06ff85cbc9cee1f8504518339416baa16968b4c27a558923d93047e685a6181e0c19493487ad417ca0b1f05ae82775ecd21e7f05769f87becd30c0104fe837342fda7bb50f7a94a842cde0c95327e87df419da1f7f3dc3940948e4217c30446ad6841681926984ee9447c2fda09fd3b7d87bd4a5e2) (ReplayFast.packedGroup 6 0x1ee7754c8379c2fa26d255b4283213718b0d8f0f7b833752d31e8c585aeaa31610021efd0be9b5d14180616930f49859dc195e090f04e98228c1636089b064d85bcc2fe61ff3057987d2c1b164b88eba2fd8e5a68a93453a388228da792de510f5c83265668a094555a2c3544ef62cf8504ca93b83668b1e99047b74d17b1924b82c9a2f5514161ea8596c649563df412566730f3a47a4fbee0d235e42a7fa4179df54586f98cd4d3491d545840087bf5050a0e19048ca8e630a8be0b964a28297c157e083f0b7687d75c0b1c945c62293ec412220be137c482e6c3f360c5b312f919dcb4ee7c65342faee151f32179b042d8296cacced8c93efb9563c5c4e0bdb0b5d836ec11760c4904248d8cc14e20bf151228332414d20bd10b14aae14c8e29384d122c332415920ca91df182aa42e7a16290634b6e14112a1e34c622dbe248cee5a773e329a17d888a696704977111611464d256a4285fdc1832081106f0936c417360c5b0bcd8296c17b616bb05dd833ec11761f7b05aeb4f25bca21eb95e4287a6410ddcf85fb1c828445a9e17e105cd85e6c17b6537cd3c2c25142c8a1ee7754c8379b770b16ed46dc76e1614d21e551df19ccf3570b0ac9055485a541952086f05e8bf213270b1e35047e821549b11c3858b7487ba413d2ed850607a7617690ae0b8f6c2ed61414be0ddf0f7bad214d0bdb585c4c287bf42fa616930f498595c2cee306105c585bcc1636c8990f698228cdf6189858664b226418c2ae85068882444b4ee46770b1482e2c2de60d4b33b29b99d3fb1ae85fadc8359c16aef6858bbeb18036d0b0cd51df175a1610ea17170b9b8213c2cbe173f0f5fb2a1413d2163505fbad21576f1ca85fb7caede5a50ab48505fb74a1615cac899063082c443c5e82858451b5213f90b09451b5f6f2161592f63904a2835446d7e7b2505e8bede41951b4858688b2263a90b0801066eab125b192d3c96f2882fcc189208490b5c87ae43d3609c10650a09242f01b0858ba982b6418aa295f2b6368216180209fd050c82c642e321f19044c87d9c19ce08d7056b85e3c189e0ccf0b818320dfbf2170f4902a3be4131a08a30672830c5720a85050bbb830657a0a09dd61a08253c2fda5e1d0676a7414169dbd0584478251542099d05856487bd4710e179b0b9d9a274e4fa0ca90547ba504131e1f5522de6141698da0aed69fc6e41619920c61235e93aa42eee0aed066e9599db19208496524925f42c51a105c502b0d04129e17ed06a8bb815a7f21776f702c2b2417120c19273e8827487360b4f05ed8d59547f20b5d0bcd878a4112a09352ac7916f43c6a0c5504c76281612ba540369fc827742eed92058b3287ad4136a0d35045ab7be43dda08ed067682bb4169e094f7dfc831848d7a177740028223c87366e7d05548332411460cdd2b33a7ba5b192558f5624858a418920bf30f2a87a6c3c6a9c993fb46001611460cdd2b33be824fbee558f562482fcc159616eb0f4da31242cf294990b4785b95bd02098efdfce8fe4111e08a369fc85ddc13ca0be504c785a3dd2825cbce9fcc3374acce7df76b6468fe615926e7d0f14985f3fbf38ef904c6b17e42cca17e506f287b95b07217770b478263dfcb2d8c905769cefb8bf30ac91a3b835142f720a7b0f3d85e6c14b6173b0fed8d8cdbdf208ed067682bb419620b4f04a782f44b13a0ca8ef7cc2d75fcb19ef985f685fb4169ea89904a763be74f32164efb7cc300413fa0d8505c285e143f0a0c35527c82864163217190f8c87d9c19ce08d7056b85e3c189e0ccf0b8782a3c111e43d3767c8593c2ddaf9b90bf29de6bd9f3098d058885ee4136a17e56c1cac1e419da0aed21cd693e7b1f20917052f830bdc732685eec7cdf195e1f20b170f8b858bdc072a878f87cc30041592f63963bc859043d22099106ab85b9c17ce09e74bbca9de416225c3f047687cc417b62931143b65de6136a432353bcda59c152dc779e44ca1de618c286b8fdbcc5cf4c551bb79861f85bb50eb19b79b4b382d7bd6f30c01060c8c5c396f30ac9045cb4de41652c898e9bcc2b243fa6f639644c822a4102a0d15058a87c541c2e1e3705c78797c2dbe0d330b99a61e411da0ced057685bb43dda0cdf0faf82d7c1a8aa17905c285e143ede0baf3ce185f45507263231a33685e61826167d7b1ca19e552b2178729c398bc54ab20a5b24439563c190e1667066e833cc13ee0c190fda619e61826167d7b1c8248c51a208270f1385e6c1ab60bdb067d8221c1b0e0a6704ad833cc3f6a0c1904fb8337415ca566730f3be825b19291e92ac79f7dc18021ef505a6822353fd20b4105d787e64f811987985aeba1e6b87e696ed43cc7c5c189e1e5f601cadee360f390792e1fbf96320f3080157dc87a043e220c976fdc87e153f71dfb9f7dca7ee7c7320ae6f7dcc22e49d05afb9f3dc822e43f0a4e835bdcc7c5c166e0b3f582c79ee777721f17059b82cfd1f32162edddcd70fd0eb2adb965dc8259cd2ddcbb9840083325ec72edb968ac85ac43d6209b10bdb879dc16ae51070b32b6325c391edb98b6baa1635b730a97065bb21631b73098d7cdc7d6e613d2163506b382fdc16ee1ef7060785ddd3fb1f9b9d0dc83575637289b95f5c858bc161ec058c4dcc2864189ea798d8dcc7e15c3720a5f702c786e6f8ca8858d0dcc5d3c1a7e5fb15c1c8303b7d730d5d775c8297cd0bdeeb98400bdae42d021e8153cc7dae6f8caa799043a87c5c166e0b3f5dccac0e30d738f3904c685bb51572d2b9050c8313c139e5c3ec55cc2e3c3cbe17df2e1f74ae741720911465ca0ae417fe94b8c15ce52e417ba17970bdb87d3c15be0b3f6a5c8283b197308e70f8b8255cb87dd4b9846ea916329731efd0be99897dc17288b90b4987a4c146616570b3b8243cacca09d2c45cd69dc8cee645f342f9f1951f31e0b984ff939db4173162f058785b5c15ce172f0b73832bc3e5e0c2f06aea81631e736f457a9c878bc2c5e0b0f0b87828bc2dae0ae70b97824bc2f9e0bcf0b7387b5c3e5e0c2f2638834445a9e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5f04af85b7c2fbe1fdf40caaf654145e0b1152cab2de37b2be8e5040a8385c3c6e0b8f0f2f85b7c2fbe919504fb834458b2aa59584aeba1e38b2be8e5040a8385c1a2e1e37069b82e3c3f1e1e5f04af85b7c2fbe08a3374e64657d1ca08150b6f85f7db5318195f472820541c2e1e3705c78797c2dbe17df0476833b415da0cdf0fafb5054145eda9506308344544ca09f6ed4ae545412460ce5750aba39413ee0c1905ae827741802e8e5040a8385c1a2e1e37069b87e3c12be16df0bef87bd4ab1e7df72b33b0ec5312a0baf04a283544be22c2e52d76833c4b2f99895f472820541c2e1e3705c78797c2dbe17df0b4a878d5ae2a0b9b0bcd82f6c3c767f1d046487dbc14e20af174a08255550420c1eeb8ac300413faf63974728345c1a6e1f8f04af87f7d162a4721044687c3552818b15856487f4dd1ca0b150f8a8345c1a6e1f8f04af8361c3f0e77150bcd8796c13f60b3b3e5e87d241192ce150fb765457d1cada1505da825142c8a0baf0fb7a685413ee0ce504eebd8e5d1ca0d17069b87e3c12be1fdf414c97c0c1b0e1f870bcd8796c17360b3b0fa4b38561802e8e5068b834dc3f1e095f0578833c4183e0b411e4382c24153dda15c10aa685611caea158baeba394102a0e170f1b82e3c3cbe16df0bef8228dea8aeda4c10afa3941a2e0d370fc78257c13ee0c19617285e6c173609dd75bc75057d1ca0d170fc78257c2fbe1fdf045c835141622cb7904ae8348dec72e8e5040a8385c3c6e0b8f0fc78797c12be16df0bef87f7dc5caede5146882a8c104e0a270bcd8296c15ca558f7d049879d23d2d8c93efb9599c17b60cfb045da2f953fd20baec5f2c2b243fa6f6397472822a43e2a0d17069b87e3c12be1fdf3e049bf9468cdede5856487f4dec72e8e5068a87c541a2e0d370fc78257c3fbef6e505d78b4dc1aa25afb3b7287be43e6209d11cd287c344055d1e5860082b243fa6e8e5058a87c541a2e0d370fc78257c173609fb05a085f64e6e1f6e5f472820542dbe17df05729599cab1efa0930f3a47a5b1927df77472820541c2e1e3705c78797c2dbe17df4ff478b97d1ca09dd04fb70b9615921fd30609859f5d1ca0d15058a834cc2e6608870533833cc3f69d4e5f472820541c2e1e3705c787e3c3cbe095f0b6f85f7d98c9e8e58600827f53cca0d41050c82c643ece0ce7046b82b5c2f1e0c4f04678333c139e0dcf43e2a821415d216e90f74827a4106a0a3511a985ddc17161f8b04258312c2de60bf30bf987fcc1a961ecb06158286c1be6082b0b658266da2cabd650688a3be37acbf6854cb285c3c1a8ab565049182c8d2aca164edab2cd54ca6ea779acab2f6594f67a9ef905f69de6c169e44fb29ba7659612bac600ccb2c5c8d35327e0329ba8ef1c111e094521cd745962fca0be5069185c3c2d1ec60124de85df4ae92088ecf32c30041592e8a50b2087c443d22099105c887ca412ce08e7048b87c5c3f2e095706ab831050f8a9c650630b09941a220b1105b385b9c13d2a2658472a0a1384cb0a970b76a7f649a4a55cd7cdc6719798caa77904c6b519398cb0ae904f4828d5ed0adbd8ea32eb69417120ae5066ea41e4fbeef5450476833b415da0d970f4ba8e9560ca08a376d26c19613fa1fd37b1c85b9c1a8a1f3105ed85f6c3fb6179b042d8296c3f760b4704138369c3c8e1e7b0bc387bd42e9a172d0f9687c343c7a0b3d04c1823f4196608c3065e831e43f72176d0f728204c3e71a3a5fb1c8248ddb4a16e706a28a3445a8a1f30f6d2cc8eda909ada5fb1c82d9c1832cea50491ad29411da0ced057685cc41b2e1e9705ed85f6c3fb6179b042d8296c168e08270f2385e1c51a2c1a504eeafa93834b09fd7b1c82134ae39bea584febd8e4169a1f2d0f86b88839d4bf6397e5285b9c1a8a17e5366682f6c2fb61fdb1fc085e6c10b60a5b05a38209c3c8e1e7b043c965bc13faf6390476833b415da0d97525287a5bf94b08a30672a52942fda17310fed8296c2f0e59d129786d296d2de095d21c1652963d2e0aed365a69297714a09830f868308c16d9b8a584fe827d411861f2cf452f5a14df12c625505287e142c6a87c55dc2a2f142f7da0a5c092823b419da0aed0b7687bb50a4adb254892b5c952e4a17b763928283bae4b09375c9265c970e4a16b10babb1c9613d2cb24c392fa495964a09e9649276c963cce179704cbaef142d2dcb25e44c83185064a0877059f8283d2a4a0ae5414287cbb064bad250f9b837dc147e1e3f0572b17135a4bb5c55a92a0a142eaec924da92f9494424e95258588bc493ca4b0b2f069787b5d77898525866b87d3d6849b925856f8237d778a175ef492c5addf78a09b6e492c203d778a1ff6f892c7efc1b7ebbc505df6449617ba1fb70fbfaef143cfd8125fadcaee14f8cae62505cb82edc1a7e17bf13b08303dc7320deb741c85cbbcc4b66bb05aea41e38c4b0b89411285ac43cce0cd7049b87cdc3f6e87c5691285bb5690a0ab6e912e7f659132e879068887d74156d8225e44c83185e84a0d8505c285e143f0a1635061aa1ae3e84b7c6562126d09619da0aed0f768353df78a1e4ee212f8094162e0a5f069f82cfd604a0ced057687bb43c7efbc5051f6c0973fb2b7b90fae8d77bc04b0c314ec2834441222685f2d3b919dcd2ce8a190497ad7141146c7c50476833b415da0bbf62e2836fb8f8b9fd9287661f162c6af6f8fde2c37b5778b0dcd62e2bcf142e9e0d3f04ffad713178be3990b977cf17c78a0d8f052f8377d6b89e3c58f7ebb71414060b17059b82afd60720ce50b177b7179b8a7c655ae27371791320ce505729bec36b8b0ce50572b22654f32493153ac71717870ac8990630a1514131a0b110688828445a9e17e105cd87e6c18b6179b042d8296c17b616bb05dd833ec1bf608bb0fbd8d8cd718a96c506078359c1beee8c4cb62c33242fa60cdd656285f743fba0b9705db85d3c1a7ee8990b9772b16c102a8c50b2b820041992f63954628224415220ae753c28228da792de510f5c85ae419320cd955a2bd8e43cf2) (ReplayFast.packedGroup 3 0xc355f472820541c2e1e3705c787e3c3cbe095f0b6f85f7def2a16650f5a826d598cae8e5040a8385c3c6e0b8f0f2f85b7c2fbe9b7904c6be954145e17e50f728379413ee0a9f060f83374ee8e558f2b33ba1e415da0cc97472820541c2e1e370b6f85f7d6c023d4f0f1a879c4d10dfa558451ba855d1ca09f704f282f94153e0c1f04eeba394102a0e1705c78797c2dbe17df61a0bbe5419da0cdf068882d74ab1e7df72b3382b243fa6f639747282054162a0e170f1b82e3c3f1e095f0b6f85f7c3fbe175361d88374d610a089b0fb785fccfe3a1f4b05ed85e6c13f6082749547be57d1ca08150b6f85f7cd969f795f47282e3c3cbe17df6a72a6de4131a0c317472820541c2e0d170f1b82e3c3f1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd8505c285e143f0a1635061a87dbc175e0a2f43bc823b419da0aed0b768337c3ebe0b5f0be8835443e620bdb0bed87f6c2f36085b052d8209da3ca0afb0f3d8a3455801) (ReplayFast.packedGroup 0 0x747282e3c3cbe17df61aa970fc15921fd37b1cba3941a2a1f8f04af87f7d86aa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 5 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 101, 106, 113, 121, 124, 128, 145, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 101 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h101 : (2 ^ 101 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h101, h106, h113, h121, h124, h128, h145, h193, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 101/2=50 by decide, show 101%2=1 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b96 b106 b124
