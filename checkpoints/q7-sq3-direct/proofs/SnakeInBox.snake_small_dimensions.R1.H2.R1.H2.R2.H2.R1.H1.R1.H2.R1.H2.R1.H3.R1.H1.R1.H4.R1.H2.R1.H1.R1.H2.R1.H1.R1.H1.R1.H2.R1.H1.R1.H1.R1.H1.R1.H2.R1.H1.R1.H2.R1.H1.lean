import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 92919001325701) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95118293049477)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 31337759301653)) (.fork (leaf 48929945346069) (.fork (leaf 48932092846103) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 29139809902597)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 31338833174565) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 96218744414351)))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 132504104607919)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 64324987412501) (leaf 31339638464533)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460787)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 1499191)))) (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 125908377182341)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630151012359)) (.fork (leaf 127008023109831) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57730333745221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 122609573945543) (.fork (leaf 114912858267791) (leaf 131406606508239)))) (.fork (.fork (leaf 122609573945487) (leaf 131405666967695)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 44535523155985)))) (.fork (.fork (leaf 44535388905489) (.fork (leaf 132506252353743) (leaf 140243660158007591654981776))) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140848787191137255437123730) (leaf 134705007206611))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 134704470319253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804653068499) (leaf 122609976631447))))) (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364353055) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 123709622460577))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 130307766132963)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 57731273269289) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 140203773255855))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867061) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (leaf 70926621139033)) (.fork (leaf 66528440295513) (.fork (leaf 66528305946681) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8389615731) (leaf 8389615723)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243728991)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227393) (leaf 4325697)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4342095))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4211047) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4325761)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424097) (.fork (leaf 4424101) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4489661) (leaf 4407743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4456935)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473319) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (leaf 131955623329876)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5ee007ff03ffcbe0a5f1007fb81ff01cdc0e6f075703abc0f02078203e203e9c0fa807ec07ed03fb81fde0fe743b537bf90942050e053d83ff8be205f12454b5852af8297baac4fc3ff8be0a5afe44eb829ecbcba0e6e075701e041f4e07ecbd950ffe07ff83df91f0ede5d6f732275ed7f43ff81ffe5ee003fe03abc0f0407c403ea03f681fde0fe743b521284bdde05189b5f05182f7517b8d14fe04404a014c3f438a2357c4b9b0856bcba866004ebdb1187ff17b801fdd7b7e09e579761ffc0ff703fe01f101fb40fef07ff015f046b2866143310335c8f9c0f2642781627d09d80f3f6f4c97abd0bc37a1e1ffc0fff049d96bf913ae04ec04ed179741e7e8f2647fb81ff01cde0eaf03c101f100fa80fda07f703fbc1fcede992f57b7ab01eac8a2e042fcdaf87ff09a80bd483fea10be0ffe26d7a14540f68857c058f131c2a71c14649c50885b17ba2357c1b0c15f707ff0217c0ed485969adf0ffe02f0179fcb4ba8a7f053d97a1c1ff4851913bc338a10df8885f06af81da909420596264ea6e487ff175c80ed484a1028c02c9c98cc4c9d0fbd0ffe054701524152e26a0661fa38990e28871646ad0357c0d640d7b0362836681abc06c42f352216c4cc04c409b5f0ffe2f312287c0a2407b447ab225ec096013261ffc4daf442f81da9164f32221ffe5d182e96a24ecb5fc84ec04ed0276c0a700a7b2f1d01fc81fcc07f403fa81cc80ea40efa077d83df81f3e07d003f403ced0f20de405350215f010bf5c4a1ffe519303fb375f05fea8515603d08de43301789d08f00479071f039581cce0734039c01ce40e428e4668c9839dd0af8085f058f01786c9d416c90c5cde0b460b0305c0eb20f0703e301f580fdc07a16f0781ff9179e0519062b21c411abe0709109583efd15ee085f0b11556282be0217ca9d085901f9d04016efda1054088c0e7f074783a580ea007562efe01d710af8085f2a74216403a742f3ebc0d77b4bbe6877403be01e001e1c85190b1122e882d9377b90b82085f0b115531842fd4018200a237dbba88827020a010d810dc071c071f81ca01cae0731039a81cd80e7407224723a15f010be5d7255ce017801cb6d3d06a04a12b8200216c5bb08894604a381290094c073e03b903b980eea077a077b01df81dfc0f0603b723b69ba7a5db21713228b80a2a0edf43b83763411bc885f058f0a93411ec84590235252e4282c237929a48df646fba1bf11bf4857c042f82c781ab406ae06af81ac01b3406d2036d01b881bdc06b9036a836e81b0c0714036c974e41dbeaa4d03bc2164043861e5d460314d340ee0acf4422c823d90cea8676433c21988198e0ccf0344034581a9cb46abaf08e7e077381dd81dee0eff03c2175ed0bc175ca0af8085f1096d430aeb681e701e5e0e8603cf01e66eb8415f010bf34fe0af8085f2b89d4e882be175996ff48afa042f82c784c483eeebabc8a9a03a501ee00f9c085f2a74216403e64217cbaac26072ea736ae00b6285b5109bd713820022379111c088f0477023bc1d4e0758b17126072e9d22cb80f7c0f1e6e9e97518412b74fa29a48df6437e235681abe0e0f038a086404cbe3eda0a902f92634295f7aa0554e8846fa28b83a94541f42580293809ea0a671267a1409090885f4a31f0fff03b401d981d740761073d038e81dac0ecf476301980b0b884ec04ed0276c14fe0540029c029dc14f65c9eb9a3046404c383ffcba0e5d01471b83a990cc05b1142760276814fe0540029c029dc14f65c9eb97b0fff039c81fd50cc05b1142765cd987ff973d90a92066007f3039981df60f7f03e801fa44b9b5eeab9dc84ec04ed173c5b93b736a1ffe073207335cedad88d7ca87ff973681fcc0efb07bf81f400fd257ca479da146013b4267b43c834cf91abe14d246c30c8b44b9a8922b62289da053f815000a700a77053d972780af973161cf60ed703b483aec1d8e0e3b03b621d791d7c851905e78be496e6c1284b97a5cb4439b039d80e448e475f0c5bb88200a1054082c0756075b01d710e848e8745e7d7bd82d9218b9b9568b8605c383058182e07fe6c2f5870828c172850ee8077c03c003c391dbc8bcf02cb08256bd9d36d481ea586f9b930624b91d0867071b838f81c9e0e56039801cd00e720e3a4390a3919094257bd428c02c9d17757219128c0e3f073f83b981dec0f072d268ebaae3fa395c1d2c077603dc83e6c0fad6926b6245c7b2e3aa28dad8241cd40eaa0eff03e103f580ff1697eb8da079807438391c1e7407a1076f1693475f415f0b8c88446038e039f81d1c0e9f03ac9693473d571680e840794076d83c7c1e2c072203af21284ae29691a11bedc4a42a401284127c04a0073d83b5c0ed20ebb076383b380ec40e3b024231a1699f416c90c5cdb9c2b8a97065170c0b8703040305c0c1a0e76075b03b5daf6c851802f083f39b86207b66e1a09af03f291a3e080084020557dc2c84bd814c408c213bd5fa13f41addf29af011bc856252e8b07a919ae866c423801988198e4690138a01a541a6c0cde033d16ffc08a1064ab0de5bba073d83aec1d8e0ece03b1038ec1dac589a456d96df5b7e48a2e028a83afd0ec085e12ddf36f2cb80021991389819843f28412a155e0c5b52e8a335d19b486620332834e80d4442522a2d012f018dc8bef0bb32af442f005349180c0c0706fb237dd0df88dfa43b2a35680d5c0d5f0358036680da406da0371038b80d7206d506dd01c680e2806d929a681d8109ea5bd0426416f3d149c0a06461724cfabd003afdb7965bca535d86a28eab86a4862da18b9b64e8a86029514be118fe85a603260196518dc861a27571d4d4348233381a8cb61e0a305bb54200a237d104f6c66b7648740207ad7b38200a237db75255c5420b01208b0c8dba5056dd896857d16259b74a87baaf5b57bd4a69237d91bf68d5a0359035ec0d62381b4cc1085b11aca1985198c866443310331c0cca06a0034b01a98b6e837fa2b8a8100511bebe3d2dbb96e09082804360437021bc120c09071f0c5b13adbe039ec1d8e0ece03b1150783b2c237dab8ad896424102b6ec32439d81d6c55c51daf08df42d9218b915f45b5a45c302e1c182c0c170306031e818f60e76075b03b5d0a3025cd07e728af47d128d5f06c301211167c08a710b6934aadaaa1c800e800ebb52e6c301ad8f839ec0ed20ec7076701d881c760764476b01784ae2a5b4442a2828b80a2a0ebf66180760862dab5d54a6094d246030301c1abe0df646fba37e90d740da7036b0371c0e280d5a035701ac01b340dba036c95e80a69a0ebf43b02b61d157c061c126948f6862da933d0c80059e06372325d186e060e189f0401446fa14604b9a586f2c4b21050086c086e043782418120e56cea7a10b2eb61b04f22d83a2cb81cbe073103a803bdc0f7c07ee2d268766ad4da28d81c9c0728074783b9c1ef607c62d2687618232024ec10be0ffe07ff96ba01cdc0eae03c083e1c1f4e07ec07f3b6bb50a9226a0428a4dafad4da2a3c9b5e85140b3cce498200223791ffe5adc4205011e008f20732473381ce00cc004f2b4870c5b47ff96b550c6a063603f921982d6443ffcb59c07f403a903be81efc0f9f7b7906602d6382379b59288eeb591260702795a9b859701cc41d3c075003bd03bdc0f7c0f9a03e701fa81fb607ee0279157a8b56e85900fc35aa302be16a9c7bca0fb649f604f80b55807f060a9af2decbec111519ae8cda43310199588e4752c3e2c54014eb4044482be02c780fe0d3b643f0b501c1f6cb877088905b1462da3ff8b4ba85b605b7017a40bd40bd605eb8399c0e6a0ea703aa83bfc0f8407d207eb03fb90ff006322d2fa24ecb4fa858e042f815f0163c4a8d2d3b87faad3a81fe910be057c0b1112a341f74d4071f8f051402be0217c7e280fc742c804bb90cc40661254683ee915f413ec09f0011150cd88cda4663819940d28260a42f0159183b424b9ad26416c51ffc5a4a45b7816e00c100738039d01d600eb4078407c703f781feeda4b076b21284164f691a426d6276a815690eae2e0ec642509571581ea0af69863040042d8a3ff8b2f8894604a381290094a04a6038f038fc0e7c0e7f077301dd41dec0efe03c0a3c1c0808080e2ce522bd815f459d244c3968910b1c0b1e075d212868864237918b6da08428701460145c0515075d23b7d0ee0893b042f8a93459e88459047b219d50cec867843310331c199e0688068b035386a4a0c6e4523caebaceaa24ec0a28085f253a8111519ae866c466d2336d0cc40cc703328333819be06750352033781a0e0ce6035101a34299e08d64235367ad134c852202920451876d3677c11bc88f6445d212186fde8a5a028201db9603485e00c5108de42380124008a289be02a1213e80edcb01a42f00629875d21284164f2de60f0c8987028c94f7510be0eba69da812865bcd6718b382d9c0442fd5fb82c716709ae660b1e0f0d55c51d7559bf2b950eba849d815f010be0444466ba19b10cc40cc7034201a901a0e598a03bc366c0b3023bbab334076e4270226f9af780bee029612d5914b40eda46072a9340ee08e0f438523b7d0a2a0d5a0358029380d8206e4ab2f168c0afb818b90b201d7c6a0923568167c059e071301c64394e4dcd063fa2fec81f4196629a485e605e381bf12108077846af836180b2156620b2013ec09f015cb4f5ad5c8c607c100111bc8ffe2c6ba102010ce0434021a838dc1c7c0e4f072b01cc00e680e6e439c82018080c04710473964780af85951073bb657d0b1c05962c74a217c71d565004ba2866c466381a50b2a80e5a6c6c838e90942051a84a313ec09f00f2dcac8d65290b1c0b1e2c79038e91cb484a17e0b59312ca0097450cd89d680663839690d2813ec09f03e81842d8217c1c7484a11ef52146210a416c54ba28cd7466d219880cca06a4068f81a8931dd64804ba2d715466ba3369127655fb03310199419be06a4067301a880bc214cf02352b61c45d4217c164e38ea15ec3e87457d163641c7484a12b8a963a9b1e42624442d8146045dc22ce0831a357c0d744b0a0723364050a7c0a6f0443a335d0cc40684034a834d8af5026fa49bc09974808212a8496c0cd7035008cfc110e872142a0812c860f6072542f0ad8787ff963b04ba28abe02b015055250c335d498c19b283c039de4ba2cb7a29eea19b119b48cc70332833e819fc0d1f02f102b1d158cd8bb455381440afa424ec10beb322080088de47ff1627d088c088e044781c701cfc0e8e03a503a7c0ea80eae43ac96290b16c8af6057d0f789b174893b042f957ec08d08ce6433283368afc4cf5c563439e9094330c610be0b1eae3d571f4232024ec10be55fb02342339d199c0cff2c5283adda7ba9bcd02f1109450a2c3f2b0e8b0b1eae45058e02be0f77d10be571e567f585c6c4e015f2bd5416380af95ca6af6e0ec7076701d89445c12840a30588e26dd23e781e74a6734948a5308200a237d10fe0416022502258112e04810208011f81d0eb81b46bda35f91afe8d5a06af81ac00d7006dc06fb01c341b3c043e10a6853484bea099744bf0311d16441462116c16c90c5c85c2031f031f80e6c075603b4b5c6909420afa98630401446fa10580892044a0240d744876ba16583ff43ff8130e584d073783abc0f0407d403b5214600942584f03ef22c9e64ec2b6c164f3112080288df6c14a209c0828086e021c02418120e0736073b023e81c76be18025082c9cb05c5401439e2216c179e58362bdf8e5b82d922be82c5416671d2ba265d17ee0bbe2e81057c24b30396d15f4162a7c19582043a001e141d7684a105938f8f581ea0af6860358172c04a1da5ae3485180250815f015f40b279b8705b2431722e18182c0c17075b03b5d0a3004a1059395ed9845a0af724b307feac03815f2bfd41d200f740762428c0128420e886e246e3a35681abe0df60a6902c9c831c100511bed7e3420b012081cf68518025095f91afde858eae7d381b46bda35f91ab40d5f06fb038980e124966074d2fbf8a6ac9402a00d5f68afa48ec7428c01284afac07d942cb103d66dd43b390a3004a12bea22c9c92cd5ede0fe28596a297250029f9b096cae2a57b703b221d9515f55cc61ffe07f203fa01cc80ea40efa07bf03e7c0fd057be42be2533857ba5009a00b7ee84c3d716862da87e19d642a5c6f5ea1a70e2904a19bc10ed747dfa2beaae2c3ffc0e800efb475db571509430c061f3c0e9726e50ec7849d95e6ebcc416c51ffe05f902ec013850ae28a5e052f8b4782581507d149c04c944e309b782d8a2c780b695ca21ffc0fff135015e290c10073a03c201fe41fee87f447fda13c8130e085fa3b90ffe07ff95e18ae783f9eaf08085fa09d5780473b013cab93414666da4217c7e284b7a2bb304b5ca9dc5772456d82be8ae3456e843ba01f25aedd4716aed2576d077794f75abf656fe2bf0d52f29eeb57edc3bc3eed2bf0d749aa630444466ba19880cc20680034202668aeb487362ba9a2be89f243eeeae90877403be03c391db684f1028ca08caba835c6909e21e4aae90874003ba03b6d09e256e86b9da2899c3bc217c26e8540145133f0e874d35c3910b6046c46bda59946bf42c9cae5039ee10bf3926ab2c571a29db21dd00ef80f0e428c82f3dc01c1464179f415627c013ec2b460303917f40bf70a2794aa8250d7258b112145010bf367a10bf5c92164f093a7e29565a27ce303a0af8571e2b8a9571473d416c5127605141322846987ff03fbd0cc0585e164e3b1a0a314cfa164eb5aa164e1d7a426d536e9a7eb01e42f00145699f43ffcadd08937049d814f814fe56f8073303a981df607d003f481f711d9e8fff028c03f197d12a24806af81c240e2853569c30d6f566fb8ebbab7695bc51d2e56a61f2d3e632ae3303d41dacf86608028826020a01ce87c76396e080288df6b3ca1780ad16d6c044130209c082804360437021bc120e073a072db5b59aac455fbad4f0e3b425095b3509d809da0723a1c897c3028ea51973f142b64b5a950a1d57ca9b98873c5e5ba37d9273e8d5a0295017d00da426ea080285b26b5722538129e074003be01e10ad6a0ebb4250cdf7aab10fc50ad6085141dc90f0eaabd82f3c78755a851d2e0fae07cb35a99abd455621f8a56a5a82d0ec784c394fcdaaf63e417ca1569e4ae431a346f755a650a1c55fb2b472f9b6b4655a407e2856946b4621d6aaf443ef81d3455c66abda0a1aab115a341d35571a7cc613ec29a50fff03fa039981d4c0efb03e801fa4a09c89db053d94fcd29a486fc46af934fc1b0c0ecf5916c15487ff956c4acd20efb03e81413909d809da04ed829ec1e76879069f9b4cf90a2a051867fd08df42d9218b9ac96859a059b81df01f3c0fb74ae4237b91bde86f946ad01ab80d600df6037801c2842560c0e4607a3ce917ee0bde0276011110b8ab2f642e619538200b589909d809da04ed955887c7a563f420a0391d0e44be18a67d0401446fb58a4ac6084490225010340820047c023f039ed1d0e87424250814617f1d571938ae93e009f6030392af413c327b10e9707cb282543cd4fc50ac14872c074b83e5927c020950e2ba30390f348bde05f70111165ec8cd742aa019887e1a86800342025dc09c484e04537029bc1334954704cfbc078200a237dabe088260413810d810de0e5b6aff0261ca7e6d57b7c3d050e2afd957e471dc1450144d4f76094255f226e621cf12e12985a486c1394850f81449f3ac1005abc884152af4214387cda8514051353b69f31b55eca76c85e22b7355cb4777a4f8027d820950e2ba30391dbc8bde05f702fe80888b2f6466ba19880d08055403bcafc35289e09770a4d013891e1c8a6f2a5155be2ae215719130e557ba7e707644250c24e8287141540fc0851403b221286088c18b927c013ec060724f0c27b08bfa063fa4cc80e2c86b20362057dc98f43ffc0e74075a03c203eb81fbc07f447df2825438ae93e009f601e8117bc0c0e4276011117e180bf705fd0335d2954866202ce01a448d7457dcf2ec57dc2a6416c90c5c8b86030403058182e060c0306831e818f60eb603fc02ddc0b7c557c4287014500a224b7a03ff23d5d0f288bcf062b2293809605a66aaf48b1e98db07fe428c82f3c18ae8e1e470fa1c410e228d5a03570357c0d6006c106e781bc81b9c06f0037c036782bee556307dfa2be898f42b6ea9d416c90c5c84ec04ed0276c14f654e82a77154c5182c0c170306031e818f60e76075b02ddc0b7c07fe43d0a1464179e0c575446838791c3e87104388a35680d5c0d5f035801b041b9e06f206e701bc00df00d9e0afb954d40b608b5f446fa76587e7469341f9c8b0645ab9957aa95950050ee8077c0787214651744237d0b64862e45ed02f6c0bdc063e063f01cd80eac0b7605bd83fd92c2e8f3e43c921464179e0afa115c2383d0e1087094385235680d5c0d5f035801f910d8206d406e781bc81b4c0dce037801b380e2006f90afb869340c588c5a6a7b02d79167c0aff02422299c339e04ea455b8125858b4237d0b4c0b57058701211160e8529024509ba82d9217100e5807ba07d303ebe6d8416c518b6d4da45eb8ae72a6e4100108d488d6422d01164113c2146102d54a702f0cd3f82d8a316da95a85e902f502f580e6a0755077f81f080fa40fd603fc0317c0f22879e6a640a2087dd553010bc00b1e2a13a9af00aa80ac64557d4af846f2c0690a2a0f66458f152d02cecabb26a57a19b108e005543bdb0aaf022d02b7d08d493980d2b1676552aabb2aa1422a98a93a85e015ce134fd0c10073a03ad01e101f1c0fae07ef01fe41f7ca8820f415493439603a5c0f740f9e07d303ebc0f34a09515ce0f968200a237da9048827021b021b80e6c0e760723a1c89a7a08b1e131202a1c0a8a0e5b5444a12b8200a237da8de84150240812080eac0eb60743b36d10a902b9c074d2fbf80bfc212b4805a4e510b3c1d3a0b64862e6a18151750c100c16030601e85163c2624263803f391f7e88d65095a11300e10943a0b0b544e457d0ae72a2bc316d186e062684b50fbb07df12101163c2b9766380145408d4845a1ebf08df43172dfe8a884859a079d336e1163c262402a403edd0bfc402e5738543d03cc03c3da3d83cdaa8668f8e078b2c069163c2b9766380145408d4845a1eb7209503c6b505c3ed41dd00ef8078003c283b79412a0b1e13120eefaa12d40c858f09af0563d3f4c08008b1e15cbb31c0084811aa145c59eea82e8bc702f305349210806fc5bfa9e5d97faa152284bc19881a4e069948ef168c0afb8402d0b608bfb02fe1d4f858f09af02b0c16d42d8c2a1c0a8aa22615f43d6c49f004fb017f43cb7181d05b147ff94fcd153405b903dc83e6c1f3e87d8427901464179e4859059350e587ff813c8a7ba07f20399039980ea40ea6077d03df81efe07d003f401fa40fec851905e79415109d809da079db4cf83c84100511bed3cc420a02418120e0e3f039a81cf10a320bcf29e802c9a868c13b013b40e47699f0722820034ed908120e370727839580e600e77428c82f3ca78026af1c750464049d86f34a76e50e54276027681c8caa810e4305950e5d1622a767078642cb0ebaa8ee01d700f9207f103ec81e180fe00ffb075b81fe80f904e1802be14ce9133e534442f005349752e8df646fba1bf11bf48adb06ad01ab81abe06b006cd01b881bdc06b9036a836e80e340d86038a01b642bee533f03d134e180ed8c206428c4a8f823214d181f9ea5d143172335d0cd88cda43310331c0cca0675068701a280d48067a068f879753a9a8c0629a683db9a6da0c7f429a5363846fa316d0c80059e063722d790a5c05a102d30892696fc237918b6862e463fb4be10c9805a5048f831b916bc8659447b216700c3433d468548119813cc07ac4507a28b812dc59d60a2a2c7404bd814c4099284e8426b054c8287029ee7d4547b00fc0d33d299f01e8909d941d609bcc06a0a900518299c51e1a09e227683cac18b9133e51ec03f03481d0a1c0a8702a281454145c0f6e43d6347c80f448fcf693aa14e014ee529c297614be0a61e531c46ad0389818fe85a529438b5e846fa18b91bdc0b5e42d08169418fe8716435901b1009088485107652df8200a237d10fe0b3e09af2121117f606c1436121b111ab406ae03590383c0d7206d506ff81c5860448605421f221580854bb4a11be862e46fb21bf11ab40d5f06f7036180e280484463fa2cf94074237d0b3c05f4294e82d790b4252de437e2357c1b0c0484424289c4c2c04237a080285b242b3021fca56e06054707a1c210e128d5a03570357c0d7006d406ff037380de00e2f03670325d0c1c061602e2a75d112fc043e44270205c3194899642ab02c38095425d14583a19b108980cc7034484fe8200a237911be85b242fe0171509640616064ba38b90e308d5a06af81ab00d8206fe024222e7d090a05550417a211843322714047b2116564b54a542d9416c9123e05a62944a16780be80b5e46f7237bd0df28d5a035701ac01bec0e2f03850325d0c0a86165ed708de693ea71582d9218b91bdc86f946ad01ac01bec0e26038c81c2946ec11389882862e46f7235681c4c0c7f4326461b8222319b819ae866c466da1988198e0cce0330819d419ec06a4033d01a34a45a521902002237911be887f291c9492416bc859c059f04d79a15251fd424222fec11ec889e03612361914b6081643570357ca1480846035c81b540df8043e604508de446fa37b90df28d5a035801b041bec0e26038c81c2809088485047b2296c08b2a39211bc88df4317216840b4a0c7f438b21ac80d8804844242942ac47b4237911be8c5b4320016780be80c6e429714864a42c8df6437e235681abe0dee06c302d79090885a102429600846f2247ca14e23da11bc88df42d9342900c0a85fc02e2a1858192e8aae0717305641ab408f64360a249a8ff213b00888ca75066ba19880cc2068004cd51ea96ba87a2846f2335d0cd88cda43310331c0cca0675033d03398a152705609d80444653a8335d0cc40680627d0afa09f651e3a8f422bea8f24e0051abe06fc28f193e483f044f803d987ad60ed885182088b03d415ed1a0ea38a51be449b824ec14fe51d243a501dd40f7007ce9c31514405e7947311d3e0ef607bdce18a871a39fc1d7485191e5c9044515ed44321dcc07ba028c82f3ca20484ec04ed423da8da212845cd01bcd283983b1c1d740bcf2872a276a7d2c15f0a29e514a4276027680a700a77053d94654a340519868cf3466408c8051a28c8a1d400f38c0f526189efe878fb464c79d54661a332519143a802f3e8cb5464c3b743b681e3d46460a333e3a0e828e86428c82f3d7face014179f463a091426ee0a324db4208aaf2e4a2a284642420345ad54bc2713033a946051abf3c8a11bc88df46c301b841b8e06f8038a01c60a2e208f642428121192948a4e03cb2169a620c237d123e0484429483cdd9f5b3ce20f220f0f47938a6454e248662067b01a90a2b0062c4310030f80f12845904932168451868d5f12e9878e870f21c411ab40d5f0360838981b8f3f9a95b24db60ebd0e971d96014641d8ec0f59b93514405e794518a21543960e7c0772a2850b2e03bd510b8200223790b62d10a2885a251c094804a5073f81df81e0c3cb9028c82f3c1ddcc115653a9443108c85117076d2111519ae866c43310331c0cea0d0704d3287e00a420a6e0292023d9892a89be0457811640edc877044bd814c40c404b7ea21a84e044df217e814b44b5643b83186d9dec044e1dbf2a5e0edd4c311d750bcfa1cb2673428c82f3c0df08d5f0388018b1187cebae11be862e47ff828d80a3c0a3e02900393c0e520e8e03dc81ef81efe87c207c7023ec11fe4e18027912de80a320f165462841d11b8c8dc743570357c512268720b6285b502d8a316d1ffe50d142f502f5817ae0635031b0399c0e6a0ea703aa818c80fe4bcb907dd22bde546c100511be8fff0279142b110ce04360437021bc0e3807280398839990e744dcc670c12de80a3250b3285d8396d15f5378e15ee15f8653a8335d0cc4066103400266a858c1284379a38ee1cbca80646af8a32c9f24391e0a33424208b20a5b124d044e0523048882270291867a8e37211bc88df4707a1c291ab406b0036081be409088485059f023d959682d7a42689e5d46af81be50df806b003852fe68200a237d1ffe50714223038dc1d1e0750075321d68081a0410023e1386096f44db46839941d81d34befe1e582e95d702607095c0d8357cc4342bdc2bf0ca759f2f04a10de68e7b8200223791ffe5063421a811e40e648738047392de89f4a4115457b0a5adf43c3ffca05838b42817141651efca60747bb21190094303d6a0a8ce18282922bd8703d04561ffe07f4a011504e682632de979723efa1ffe07f46fdd4fa5208aa2be80f1ad02f42222335d0cc40661034001a101334503d452d0e2e84df43d7d0c40062c470f2387d0e208d5a03570357c0d820e2607178371c9f5a1f6a60343cda1ffe3cba0ea50400446f23ffc15b60af72806a2238111e08ee03a921d60844acb7a27d28fd0c1cf4893b280c8c068743416c508888cd7466d219880cca0680034203398133404684537941287ff9401c0fe80f7e03f412de9a2cd3f4882204ffd270c13ff909421bcd27d2a3b5a5bd53ff208ac3f6e0a9d29d42bf08cd743310198419ec0680035213f4c96f4099a27f79300c3af411909f50078e54032357c1b0c0dc7038a13e4811be8c5b431723c3d5186a96f42d0816940b4c0c7f42422190014ac0c6e42a6214c00a620926422c878982da05b1862da3ff81ffe099f27d2904559f448c67031a031780c624e180afc2336d199c068d06ab832dc9f4c846427d401f99540e280643d02357c1b0c06e106e381be00e28071827d681ed59e708a5a02908542831733bd80c404d2667b50e1e82888287a7765300c76b424dc127c28bf703d411567cf2981d08c936ea9f224c0326db21d9894ea4e1802222335d0cc406610340026687174c14e08c8093b27c6cf8896ba879c82222335d0cc40695055738d78afc329d419ae86620330819d40d0006a404cd13cc909ec4f5227acb3dd99eb6cb56452f8113a30dc18b95aea0f3743100a0190c588d5f070f236181b8e0714038c035681b5e06dc027a13d800a98853205331036453fc31fe11be8a8602948285d08c412120b629411623308de446fa316d0c5ccf50426f13d283d84281c607008de446fa316d0c5cad75079baa0191abe0d8603708371c0df00714279c214840a540529063fa12110c98091f0637223d91674730a11be854c58f802d79167c494a09094f21450393cb01e9caa07181c07968258029383cce8614030a8309841d28d5f12678c0e079bca01879bd3c150a584f18452713bd80a988dc746af8a0183d84237d1e8c8f4e4310079cc500c862c43cb2357c1c3ccb5646c303568090a0daf036e0121109e80462142f4f0107a3279cc9d561e5a09604ef6104901ec11e5c8615188ca316912dc0711516d11598aea238791c3e871146ad01ab80d600d9f06d30367a774429bc14ec05b142da4ee2825807528149c4eaa4266226789d7c316d0c5ccb7a02791397915ee4a752337057e17e280cd7433621988198e06610335019d419ec0680069b01a900cf4099a275a904f11edc87ac563501e89623284e144b7017e82cea8c6e45330190018fe8e26438a235681abe0d9a037e0534972e410019d080816420c02f3c9d40ceab16ba83cb99d541e5a7174c466080295d4470f21c451ab406b0035603678105e897f5cb9040142d921e210f1295d4470f21c451ab406b0031001ab00db80df606ff038981b3c082f44bf8231822b289974286a259c0852053102e2a2efd64563c3e08028846273881e210f128bcf0aea238790e228d5a035801ab01b3c082f44b30132912dc097b188c8f0f85e782abc9cd488ce02328116083241586155e042667302233c9cc4891f1b928b5d5459c16c58324cec20b628ba73a9b062e43d323d7d0fc0878d50508293809601d4a0af12575114cc0e1e470fa35680d5c0d9f071303698133c10af18ff0ffe07fb81ff01cde0eaf03c101f100fa80fda07f703fbc1ff4ccbf44cf934b80ed4ce282714a3ff80a88054802a5057dd9b5e8d864288828781abe0f5643da21bf04ef0578a0af9389e14f7389a9c4a05199b5f05b147ff0143814de04f0265483cfd08888cd7433101a000d08099a28250ffe049b824ec0a7c0a7f0b10219d50cc40cd72705936bd1ff4851a0ed54dce02be137f40ed00ed703b101da41d8e0e3b076703aec1cf60764457d21cea6e9137dc9be88e76075b103d47dfc1c800e8040f51ddf0401446fb37709bc08414021b021bc120c0907039b01cf11cb6cdcc428d02be809e20bcf1e58261690a544e5281ea424e47db83dde618c100511be84490225012040904075603ae2fbf8179ee90a0e6a075503e9103547dd42bdd2e8c1696129c1ce896f41c8a9863089e9b748f9e03f8a99cd179e158b0df105b24317217000b84063e063f01cd80eac4c022c2f424e6122cb79879d2c06878fcb6e875f4165933141005082c074257fa8e879d9607d987ff03ffc1fee07fc073783abc0f040f8703e203e9c0fa807ec07ed03fb81fde0fe766cecd9b9f8a4c6d87ff016403f2c3ff89a6acd85454b02a5c987e871446af9363d09d809da053fcd8782be0fc501ffc05e11a0221f95163c3e890ed50f3f664d8f2687ff135549afe8937049d935e83b5535e462460ffe03b52128481eb31121ffc09d70276027681e7e8f2642be135b80ed484a1207ac11b87ff01190163c2b9755ce131c0108c07de423527521115e045a025881ed10b48097b0eaaa1329188c0d9a4367235681abe06c10afba21187ff017809a9c8937025081da90af934fe1ffc057c26a4a24ec14ff34e21ffc4d3c44eb813b013b40f3f4793331980fbccc9d458f0ae5d4d767af61ffc3f141a0222c780ed4c25b203407de87ff09a801ff4ccbf44cf934b00ed484a1027841e387ff024ec99920f3f4276013c2692c9dc4317415f04f84844444230335d0cc40680034201a90133427b907ff133d49972040142b3021fc0da00da7037701be00e28425044cf015f90b480b5e667c238790e228d5a035801ab01b3c082f4258813290998896e020e026f909c084dc65ab22f79b7cc18b918b4c4040c590401446fa18b91ffc0566043f89de11bec8df7437e237ed1ab406ae06af81ac80fca8d9a03690376c1bdc0702038d036180da00714212821ac4133c057e4417a169009620b5e5ff2a1678167c041c063fa121109928c3b029a825b893d4196609dc4cc153bc21bf11abe0d860afb932e1372532f14e0b32e21ffc3f4b44ed0f2687ff09c144dc88d5f4e1305a4138729de1179c0df646fba1bf11ab406ae06af81b880e3407141108a14d138ec3ff80a280511050f03fe91eac87b44527014c42bc4854c496d277887ff103d43b543ff8151c26a0661fa38990e28871646ad0357c0d640d7b0362836680da40d5e0362131fc0ed4a66010a5a11b9080288df445f011800908882f448bc7c4828a0217c0af8040147ff02c78572e88460417b31c008d4845a03da212c412f731b219ce8cce034801785a02410050b6484ca4264a107027484b5615b60af7262ba9a81987e8e26438a235681abe0d7b06af1316510beae721ffc4c330ed5040147ff09b911abe0d5e037e01c409888885f15ce03fe94ea088460417a3ff84ef004b1062d29c19094c3ff80ed4cc3c849d2912398505140ed5062e465d0197863fc159810fe057e46eda1bb91ab40d5f0356035f81ffc3e850fcb0518980705b142d92316d0c5c8ffe11aca1985198c866443310331c0cca0d27069d81a800d5406a602f08174016cc061c16c3a313d0ac0060e060f031b90be4064c05f782b69194e859c02d082d791bdc8def46ad01ab81bec0e2607178171518fe8be7192f04f202d9218b996f285c102f482f6817b605ee03aa03bf80f8207d103f501fe41f76bbf042f012df109d809da04ed829fc0a800538053b829ec1e7c879245e783fd9976c07e45f44a357c1ade0d8606d381b5850b205b16347a2abc16cc25d1466ba19b119b486620663819940cea068a034a81a9019bc067a067d01a241a3e06a20257015899728c1c702428122131c684504543013a112dc097b07b3ab4690c3804f8189f05b142170217846b286614663219910cc40cc70332819b80cf806880338034580d2c0cee035301f917d128b6605570357c095c0d6f06c30369c0dac4b94424292e1931c6896e054304e8846f2237d18b688f6444f8247c82b204844637214a4136e84b003d52307827f4237908e00485045b8638d150c04e844bd83d9d0c381422179e49661fed099f7bbd040042d8b2b65128e04a40252812980e7c077203ba81de80efc0f06077732d1045dc106346af81ae81b0c06c906e381c2496ba84ec04ed01db947043b6a94ea4b5a1fa18786a5a992d240edc89be446f214e414bca45211be8485049d01211088a8cd7433101a1096924b470edd2382119d8eda826f026f90a5925ae18b6885b1fa181e1945dc106351670357c0d740dc7038492c280edc84ec258b224e884b208874a678335d0cd88cdb43310331c199c0684068381aa00d1a04e044df22fb80bf4052c0537029bc0c0a8c6e42a62269829be0bde076d21919149c0c1e1dbf106351670357c0d740dc7258501db99602853e0537826f945021a1211be887f24a58121192448916024610c0953f8a2ba11bc8c5b6575214b014dc0539052f0297c0a9888f6433aa19e10cc40ccf066b81a201a9c47ce063723b69149c0edf460f04fc846f2237d137c86844342a1988198e068c033b01a942c4008f64a678247c0a8484844290c922846f2316d951e847a051b814701476074607b781ee00f8007c50239011d01eeccaaf442d810b810bc043011aca3319198e0685255f01f21179e9ab60bc24ab742760276814fe0a7b12e50f2f917708b3895620f2f51c1094a83c5426f912dd2536700a8a7f117712a719528caa603c528e0870f63cbe4ba2866c466d2331c0cca0d07068f8178409a88acf3e894a94524d01e2947040f2f654a82aba549c17e4797cfd0c3e44138515be868646678d2f82d8a2d9e539c10018cdc4a7f4331019840cea16200afc219b1198e0694056fa2abc94f0205a19ae0444424e058810cec8cc7069bca7782aa0ad787ff82d1c2b841a118cd81a16080288df42d931a0d0c4847f924a4928811534055002a901d280f9c0fae040f010480b780f96651081e6994a0048445339294484b68a7b10b1a22f80b4c0de746af90ff517f605e18d7b08be8d75087f0360a1b091b0e86c446ad01ab80d6006b2035b035ec1b2c0d9a036901b881c1e06b9036a837980da207162518a299c0a68043e250c01e31945289da02170910d144c21fc0a98ca27442d928a58d18a5da50b1843e83c62276a12dc11b920208500025b31a3117f6c62609d9259a080088de64f4a223c089008ef03ac1282a50bd25311af4237d20c68d5f035d036180d920dbe037b01be00e28048464ea89c4e4fbc237d10b6106351670357c090886ba036481be00e28494b24b5a237d0c5c8535024d031fd16bc859e1d370c5b431721a280d48496b4296014d40a640c7f43a2a1900143e22f0141d0bee09c10400446fb27311f340405040781f29130e1063642c8357c1b0c0484448f9275c110e893a232e9620866bb274033648e0892968a67133032681a9541988198e0695034a2352846f2316d93288b2f02cc0166411cc047507db326e8935c079c4276097458cd08cd74eb421570960410b810bc23594803233190cc40cc70831a349c0d2c0d5f0384c836846fa418d47040d5f06c3036f81b8e06f6037c0121114ce494b42a6299810d588d5a06bd818b90acc08be02d30236916bc8c96052ba11542d05259492fc0fbe24c5326384705235611be885b11671252c2424940011be9063646aa357c0d740d8603648371c0908c96b4543494aa4b42137892cc88df43172418d1abe06ba06c301b240df007140242325ad0a6a049a063fa2d790b3c1f9a10fe08be02d34951924201e804a01096e09d809da24b003cd947041e3611be887f244b2418d47040d5f035d036180d920dc70242222f8929485a60543024d910fc8431219b893784cbc1395186422f929f519502a64237d11ee048502f08237d9246874a249f2123814ac48fa0c5d492402a62418d9244843206af899811ade0d8e037081be08f8a06ac46ad035ec11b4c92951c103a6d167c48d616bd0566043f821d8123c8b3e1d37158b1b8f481791eb08df42d9218b90acc106351670357c0d7406d006d381b580dc20dc7037c0381c0e0c0709038a0153190de490105af312d9167e09170657811b90c0a8d7f42fb21ac017360d9e2021062e432c031fd449024de22b1aff6e2ad4418d1abe06f8038a483989d58c6ea4498261c20c68d5f06c301b401b4e06e106e381be00e0c0709038a1234c1f6c07ca07df122540a98c8d551c1121bd4cc086ac46ad035ec0fb48b3e045382d7911b4846163e1078d44ed3efba4652974519ae866c4eb421988198e0695034a3ac18200216c5912a054c4296123011536054e242c8fc502b1423790b628c5b4317322908378860903050892048fc07e6497a22cf8114e066205af219d419ec05a1032c023d918fec55a449321ab1115e0d5a06bd88da827602768912ca3822437a3cdd4cc08b3e045381ab116bc8d5a18f8235ecafec9210787c237d907418ba10b60430046fa16c90c5c85660831a357c0da00da703708371c0df00e07038481c5090aa8f9a03ea81f2990e2852902470245814ac0b5e4237231fd1afe8cae0358018151b3c37ff0bed054c51a6a237d5622099e183b92195091a048a05af30c0960f6c7c211be862e44dd226d90be80c7f432c02d79122e4302423729c5a40cc13b013b40799580d0f17846f28d650cc28cc6433221988198e0665066b8349c19ee0685034b033b80d02483e07db023d92b1484ec04ed03cd960341e3611be862e641b120e1091c86be212c2d7a0a98852c905908de462da2cbc0b3005991c6ba15c115760bee1acb856a846f223d92c4022d763e7035ed1afe899a06ad01ac00d580df606cf094b42020899744b7120643b703c3e60ee04b1635b0401446f216c915340a9f02a901f381f5c0f9663c5222bc8ffaa359466321991198e0665067b833b811ec962023cba296c124c87cc42d0c790a0de213b013b40a7f8f630401446fa16c90bc00c06060391e0911ee048523e411f5115340a9f02a901d280f9c0fae07cb31e29115e47dc20de227680f18852903e6215318252943a1b8d08de51acb1e950cc886650677023d914b71e5e29a48df646fda35680d643f4c8f9b09da110f08df46bd81b8808dc89160a99052c23e121d291774229c74dc11480872247a8f7e478b4457c7be854d22eea3c611e948f34840142d931e6c837884ec04ed029fc45dc8a9f02a901e318f2e879a43e6304a50de28d5f083621900449445da42aa1fcf846f28d65198c866446638199419ee0cee0b1011e6447b43eb917743e59177424990b431e5a08c23d7a080285b2517722a7c0aa407cc6094a2cf80de0936d16bd07ce45dd46844200a16c9153e055203e62229c8252a16c11b50401446fa16c945dc8a9a054f815400aa4074a03e703eb8103c041205bf03e598e268a8623af11ae8837884ec03cd2299c0f9884844360a1b091b0c8d5a03570357c1af60dba06f301c380db085aa11be8c5b43172159810fe092e024221b050d888d5a035901ad81af606d206ef838b80e2c043a2396906f109d809da02a0029dc14f6079a43c6214d00a6209bb43e624d7818fe8f5e4255012c0192e8b07432001e950c1c044c027f21a210d128662066381a900d431c5218b6862e442d88d6508dc86614332219880cca06a003530533c08c20f5e450f81f3108aa420703cd214d026ac0c7f464ba19000c1c13ac18dd08df462db1b29115e46f3442d88d65085c06614332219880cca06a0067701a987d0c14cf0230822f81ebc8484450f81b051ab407cc46bd811b908aa07a55144b1a310c99096a11be8c5b443f906f109d809da02a0014e014f6079a43c621184117c0f5e424221b050d84c68c46ad01ab80c9805a5037101ae40daa0de602a6210f80b148a4e04eb218680f4a896e028421a291a2c8662066381a800d4b096a11bec6ba20de2276814f6078c635e91a300908a16342d30379d1abf0ff60c5c864c0637c6b3846fa216c11b68d7b46ad01b040de49d7e11bc8c5b60de213b013b40a7f02a001e690f1885a5058b21bc91bce8d5a06af835ec1c6c24cf4836223690cb28a4e048f81130188c07a5630d83d7911ec8675433c21988199e06a006a7425a938986a482002892840b43569efa418b90d8286c446ad01ac80dc40716419b28ea1b0d219629a5468043a50fd0c75bc237d0c5cc657454d03e680faa07ca43ec22f3c8cce459162cca24bc0b50049a21f9823694bff19220d2a869643310331c19ae06767e0d12f3110d08df447b818b9888e8b5722cf218b9150c0658228a234d8803219d90cc40cc7069381a591a95192d0f9c3f430fe105350317235bc0da00da7038a0267818fe85f431c7464247d70fd0c7fdc418d88900d5f062d21c5087f631fe8b4284ec04ed0276c14fe0540029c029dc14f643ff0200a16c98b488a9f02a8015480b780f9643eca1e310f34c61023132299c0a6844235108a357e264c237d8c4488f7223b448383173108d8c268c6f0e4ca1c411abea3ca18b6a5d1466ba19b10cc40cc70352019e99f0488451abe0de742c705a123068169a211c237d0c5c88f702949181518de06550e02062c846fa18b98bc243f3228f015310c588c5a4371237190dc886e5430d018381ab406ae035801ac81c4c0da6038501be8431c0c7f446d219000be80c260226012280c0a87a544dda2fb80954125c701145b04320017d08bb08e1f435701bc22644100183d4205a0c588c5a430d01838184c07a562e42357c1b0c0dc7038488b9d0c0a885b05f709c4dc044237d1afc06ce02c48236d11b4885b0226012288b6c0605438421ab81b4c09bb4255013f941641a2617dc04e61c04245650cc404aa24b724cf4e020357c0c588c5a46bf01bc40e180589209482369114c18667e8607a2580d0795a2c683e587e861f828b3886558b1d43f3228f114983164418d1abe0dbe06e381bd80df0071421f40b5e846fa12112b16361a889018b288044423424290ffc11be862e6263a2d5c8a8207d90831a357c0d740d8603680369c0dac06e106e38381c0e0c0709038a1154418fe8a561124015318ab486ac46ad035ec1b344563442d904f1564405f418f82267808c244e0137505b2446da4041132e846118f828ad109cc0b9b0c0b05b25330093784a5a099758f830d78098013bf0c0b08df42d9218b90acc0c6f032c032b80a988605448b014a40becc13c45cd8216c46de40420b64862e42b3114b918de06550657018b11c3e87104e0221ab81abe0529070301c240c0a85f642de4448a28b10fcc8a3c062c42c49149911b488a70f9908df42c482369122c054c4371235681bece5720c5c8e1e4388235681abe0e2606e3894fc63fc2a1889befd0e0b64862e627f831fd38080e264713a1c510c588c5a46ad01ab81abe06d2070781b8041d2862005f381738424cc7c20be844f946af81c4018b4861141d306e1038301c240e300605464ba30980c2244e603162387940d80d5a18f830d781b5e06dc0230813d02864237d187c0589030029a0840ec848a11b5040142d9218b9153e05522264a357c0e280718063fb1335085c2359442f019910cca0cee0b10229e8dfb8325d0be83dde0f1906f1209487cc8200a16c9889c8a9f02a8015480b780b7e03ecb11d88906852c0543112d91abe071022598c5a831721be00e28862a11bc862e46bf01b380db00db703788379c0e184129224682d791bdc86f946ad01ac00e080e260385031fd0c800c8e0302a180109cc0997442d82c59115e1529462da12702cecc259066ba31b90cc405a22c8d08df448b82cfc11b4846e430ca422c0a04898f025843078317297a487fa8c7f46af838990de2070c03880356882520c5a437144658317231bc88a8446305af237bd0df086fa43570357c0d6406f0070b81c400dca4129062d21531149e186611be89170247015310dc48dc74372a35681abe06b20713035f80e2006fa10c708da8317219580c588e1e46ad01bc82c55111c20c68d5f037c02d79167c3f3e845410060802862e622011095885c86562115062c82d9218b9167e0b5e46f721be10df28d5a06af81ac01bec07100385018b118b48c8e030885a68302d10a816bc8dee5cb006f8846fa12380a9886e25cb00dc783172538863fc237d090886c146c321b111ab40d5f0359035d81af60dee070f01bf00e2c44030831a10050c5c881e03eca18b118b4c406432a831fd0b1206120613022b846d418b916bc8c8f31f141df29a508df447b90f35179e07d945dd06f808448b5e8317219200c240c2602a6222b91b8c86ae1aef062e46bda35f90d808d5a06af81ac81c4c0dc703890975463fc16c90c5c856621ee086584344062c462d2323c18fe85a0461d15e3846fa18b90acc08bb0497086240a989089431623169192c0c3a02d02fd500c2a295e86da8d5a035b035ec0da406de037101bd01bdc0e1e21bc90e4020c68d5f035d01b240da0071404cf094000b64862e42b310e6416bcc3aa431623169191e25fe463fa168111760c3a1fae15e383d1304f1133e43a4422f10dec7b7418b90acc087f105e897fc10fc043a049b22a180a6a1305137508df4317216a00934092f063fa15310a5425f1827907d943cd231690b4c08df43172159816bc8c8f12ff2168108bc092e030a816081ebc854c452ba11b9133e085b097b05880d15418b914ce054c42d302d79192c437043eca22f92ff49ab447042500827906ac035c01b041b1e0d970379037d80e08435f61b08998049bc94b60802c3250b6505a686bb434c0b6505b2431730ca5866043340831a357c0dec06f8070381c2416bcc34b4e53a14d40c92060545dd06008200a16c90c5c8566043f8422518de05a0619b821f8105e8936422a0117808dc89865fb6016e817ec05f60c0b0401445d810a849b410050b64887f0209432c82d9221fc08622660443f02df8283c261a080285b26191a99810aa0055242c70401446fa18b90acc099761812366d0d9c8d9e43570357c0d6006f506e381be01afe071105af2236d1176092e02a6232580b40845402c1020bd18b41f660d9c106344cba1e3110b6f77a46de265e080285b247ff02518129c094f0254039f81dce077403bb03bdc0ef80eff03c001e090f08040e020882de81dde8518216e2216c09e4161d46cd236791ab406b00360835fc11b6846e446fa22f824ba1212853089d70276027681dbc8edb615210af514ce42c708aca3018180e04e8436a216981ab40b5e435b01b482820137211be8d9a4367235681abe06d407130371c2512299d422508df6157045651b348d9b4367235680d5c0d5f03608369840ec906c42422123086cc21fc180c0c0710b0a14a4136e86d246ad01ae00da857fa1bdc8def437c235680d5c0d5f036a036980d9c115946030301d168418b984b60f0e45e7813c822b28d9a46cda1b391b3c8d5a03570357c0d6006d40713036981c0c0dc7037c01c240e220c5a43162183884ee0b5e432a831fd191c064804db8f77876dc316d0c5c856602ce0323c18fe864c030f019500cac07714274018150a988ede45ef017d90a42099f0d15215042c408675433c21988199e0d4f06a7419382f0c1bca1290c6e8352235390cc40ccf066b819e11b2c169a06cc307954a5053208ac237d824418ba1ffc4245211da1df01f3c0fd707ed23f7c0a30f7f61ffc077403dd03e180f888f8f028c013c9f80c1e6160343c5a0b64c22745c302e1c0a300fce5f44b08c51abe05a6213308df5f44a357c1b0c4d9208028bcf062ba86894312884f7ec741402112413e9eef0741846fa18b91ffc3e3d210401f500a30421546af836180df0071405afa16c10b4c42621ffcfc6211be8df6437e286591ab40d5f06bd837b81b0c046e45afa45682d8507ee0aa413b11bd5077913ae04ec07ff107ec82a80f3f43f2a14604dc88d5f7d130401446fa16c9153e055002a901f313cba8dee46f7a35680d5c06c1037901bc042c64129090908de52e8a12f019ae8662033a8b7b559d43ff80fa80ffa428c3f4385e787d987ff107691f5c41541fef0ffe20ea83e580fbcbe3e45dd0ffe20e8a1f4882a83fba82ae41c020e18fc503a9a95bb0afc233690cca069883890c5b456702ce9e9443ffc58fc3ff80f7041521f0f0ffe20de21ee082a83e1e08008c5b5f8a0753525e886620330819a80cea0695069b01a902c4014cf0afc219b119b48cdb466381994199c0cde033d034fc0d5006a203469063914ec051206271053908040aaf0228015898324a48960ac82b38159e064618dd08de447b286f9159c122211bcc16f20bc023d982b088de462da2abc82b20c6e60be8313d190e05424248012483afcacea11bc85b142ea02ebc7a8e15c608008c5b4fca0205908a022ed19ea0184069c231ba080088de60b1023d9148c414d4557886f90ac48ace05678e371183c191a18b6c15845578158949128ace056790564262631ba17de87e6155caa4a1ffc07ce03f6214611774f77878f41f218220851a0278c14c820027e5040b4237d0c5c85e505e30f2dd210806fc45afa16c11abe0d86038a411d87ff0dfd87f7c14602bed04ee7bbc1e56080285b247ff1049d153e055002a901f5109e4380146af81bc41bce07cc60948237d42c614b63af90b3e04538b0787ff104440fca9e5d4948be8986c301be00e280b5f42d827c2d09347c321ffc09d702760418d1e7e8d5f4dc9380146af81bf00e21043a09e47c460f8a3dde0f1505b2462d218b181f4410305afa16c16fe68e2646ad0383cb4ec18b91bdc86f946ad01ac01c4c070a063fa3238607c18b90caa065405afa4020607410050b648ffe056d903550aa0055102a901ee81f3c0fa603ea23ebc08240afa0279021fc0f9894b542d2089a01bdc8d5a035c0375c0de40aef50b1887b846fa18b90d820e26202f05b2431723ff880d08b87030403058182e063c063d031ec0eb20f0703e301f580fdc07f8031c01ff115f4057c203da13b00f42907009948146011bec08b605281211263c8dee46ad01ab04cc0040142b3037b90df08d5a06af81ba41bae0d7e02b2811b908a5023a080288df42b301b050d848d8646c3a35680d5c0d5f0358035ec1bdc06ec06af037580b60a66002b2811b9122e136c422a020bd0878042c0af108df6041012110d828d8646ad0357c1af60d5e429708df60388852d11b486ac448b835689b0d01ac0ffc85182036a216c268e8d5a0360901c011b693201afd0fce5f44a4a45feccf96d143efa020a340c574990071087ff0fc581fee0eae03c081e081f0e07c407d381fb01fb40fee07f78fcb515ec3f4a202a83fe90a34feaa0c480518200f03ff88092c01c0831a357c1b0c06f807ff0ff643f2c237d0b64862e47ff086584a003ea5079321f9509e005a41f44a357c1b0c06c9037c01c501c6c0b5e459f0167809088c7f429a824d90aea0877043d01965188c062102e2a12c8803ea66043562356d1ab406ae06cd01b30130c132a7ed8236e1ffc401b42783fdda0030ff7d11be8ffe03f2a169008c03e89446da357c1af68d86036481be01ab40b5e459f0167809089ca7043b893687ff0216c4cc08432026401ab11ab68d5e46ad01ab81abe06b606bd81b481bdc07020364036180da03ea5079321f957fdc3fd911b508df42d202d79122e141002422ff95133c887a436505b2431721598136c84dc464b13a387ff0ff681e4ca5007d4b236a1af73fd67fa108df42d2022f9450c237d1ffc07e542d2022f85148fa26080285b243172236d1af686be46bfa35680d5c06b003560365c1b3e0daf036e038981b4c0d9e0380820bd096204c945db017a1172e3fac426f02678130c89b74543029380a5404f4063fa311850bc3ff87e7a3cfe1ffc0ffa446fa16c91ffc3f5e442d88d650cc2866443310199419ae06790677058807eba0f264ac50403d090a052402e80fde04ef005c543f2a309c4ba6bf81462d2357c1c3c871246c3035680d640484435601b001176852e08028c27062d238790e248d5a035901ab00d80fa0a11be8df6437e235681abe0d7b06f70361808dc8484422602d3d1f0c10051af68d7f46ad01ac00d580d9e0417a12c4808410050e22a1a243580215d3444fd2d09e0fd0e08028df646fda35680d640d7b035889981f41416c943120c5a4613817151bf6b06d435901ac533043ff9f8bc3ff813ae04ec04ed03cfd1e4c85187e7b3a854d5b1ee41ab73e854230835ed25b814360c5c8ffe02b301f950b483e8946af81b240dd40dda1108a15944d508c6f0573086c8836440900a30fcaa0972131a1ffc266003f2a100511be94b546f721be11ab40d5f0360835f811b6846e422a0229c105e88bb09093e890fcb3dde1e4d0afa1f1ebf0583472347d0cc40665033a833693b0417889454a1582004349d0d2886620663819d40cd816200889051802790585c7cec907443712f7dc6e3c3ff81d5e8afa1d3505b247ff0fa940fb48fbb07df83bbc1f2c0fb7072d83ddc0fbcbe3e11240fa2545dc04f206af835bc1b0c0d8e037c01c507da48512050f81e991ebe84550230823691af68d7f46ad01ac00ba006ac06cf017154cc0096709993ebb46bda35fd1ab406b00356036784cc026031296811151e6c8cd7466da55090cc40cce0292019840cea0684035201a35c63c237911bea6030222a335d0cd886620663819d40cf43ea702422247c0b4c08be047b22d7911b4852402ce14ce90be8229c46d4316d0c5c8ffe057d01ff01cde078203e201f501fb40fef03f2a16900a303e8946af81be00e280b5e42ce0167818fe864c0443246d519ae85f103312ebe86af035f9f42c3ff9ef3c1d29c0ec10054296a660491d134808dd14d22b2305b243172305c0c1807b642d20118416be8b1750368dee8b0bbe6f872f21c990e4885a4023081155f32cf7f427d8f7aa080288df4224811281d348e7b42d20128411b493a216bf0e9a473da169009420b5f428c01be12742e06e09e43e5003b223eec1f7e0f9607db8396c1eee04a111771f118200a16c97c76be0302a8015440e580f9e07d303ebc1d8e93e002508551c44d01e6a7c7cbe3b428c0ec7828c07648afb2146075dc16c90c5cbe1e460b0183018f40c7b073b02ddc1f9c8ed742d2012840a300b5f46f7237bd0df08d5a03570357c0d5806c106e701bc01afc214b4db9a2cf8a70cdfd87c2ebe18028c01d881d9cf7ce0a3038ee080288df5f018f81110dc04380483838ed2c5404a102790169015de8b5f42bca156817f4108442f313329efebdf383b1213c8094205a4083a248b05afc57211d9c8dee437c213c809420d5a06af8418d1bec534a27c013ec0abfa551c0a9404a10afba3af929a45a3209e405180a691f11873722be872d43ff80fd88afa1f6d0ffe075722be83a642c9c73d4237918b6a6a01e76a28dc14ec053c053d029b80a4805220292815f0088a8cd74336233690cc40cc70332819840cd40675067b01a540d4806a90334833780d28069a06730347c0d30f6ee0fd0dfba1ffc0fff1e978f685165c073103a803bdc0f7c07ce03f421fa80fd887ee03f823ed91e9eb98d5e7502be8145e0bde09f604f80796e381e796d0c5b47ff03ffc18dc864c1ec6a11180e380e7e074701d281d3e075243aa03ab90eb20eb743a622be87ad83a6e080088de42d8af5ac7afc08f65ebfa1550102c8558056321744174e05d27a913d6e0b630ffe07ff8219c1c6e0e3e0727839580e600732439a039b90e720e77472d22be87ad81cba0ac28ba6158f05957aab0ffe07ff816387a968554055f815707aa68867071b838f81c9e0e56039801cc90e680e6e439c839dd1cb4872e457d04fb0289ef4c6080088de447b220597a9a14302be305b142eb359587ff8f51816764df2194e8491084d0400446f23ff81ffe0867021a838dc1c7c0e4f072b01cc00e648734073721ce41cee8e5a456b22be827d8059c09f00f2dca4d4100111bc8c5b5e938f441086a04791db40c6e8200223791ffc0fff022302238111e071c073f03a380e940e9f03a921d501d5c8759075ba1d1108d00a2f073d216580942f18611bc85b1462daf4150b3005991d608f3e53a9a8aba02e8856e846f2316d11ec8c6e42d10249979f01d4d5e7ca16c5157405d143f30aae0ac30fff058fa10011ffe0458023302cec102c8554041ba134856d415f079a2858e79d33cd30fe10fff106323ffc79a63cdd1e7122c9839943ffc164c0f7e1bf7224ed0614100111bc8fff04470223c0ea48596073d224ec279011a61ffe1b900fd10400446f23ff81ffe3c60422302238111e04760477023bc0e380e7e074701d281d3e075243aa03ab90eb20807075baf2b40e988afa09f03cb08ac085b2831725269298a86044647818509ec41464179e04f22e133c690222a335d0cd88cda466da1988198e0665066701a000d080695069d01a9019f40d070673033f81a3e068d1e3f01464179e04f21e432f20108d08a6f02888f2240b628b6602fc825786e6e13560b62a7fc05d384e284cd88394134c895e5e4021444234439e90942a40e18b685e205570158978d8099b10fc01351134c8c6e456782fbc0adc8c9f064f032980bb284c40a853c65425c029bc263424dc12760e7a428d3c6192e8a335d0cc406846ffd0bcf70dd05b2431723ff81ffe3c0745c302e1c182c0c170306818f018f40c7b039c839d81d6c07c603f702ddc0c7007fc43faa1ff97828937412218237918b68445466ba19b119b48cdb43310331c0cca0cce0330819d40d000684034a81a900cf40cfa068381a500d500d1f034c01a3473fc099b03d0a839443f009a644ef82ab874b40c6e425502fbc0a320bcf10fc8315d4d38b8dc447b21c410a220d5f04af23d5d2964a7ee0acc0fbf457d01464179e04f2062ba387d0e2086ae06af838180e1243920b64862e47ff03ffc778a85c102e102f6817b6063e063f01cd00e6c075603e081fa81fde8fe647fb2efc41f768afa6fed244377df22ef0c0b0445466ba19b119b686620663833380cc20675034001a100d2a06a4033d033e81a0e0694035401a3473fc099b079f287e0134c89df025501464179e06055c6e2383d0e128d5a06af81b040d9c15f702652418c12f60769450f0f678200a16c918b68ffe07ff8ee3d129c094f071f01c800e800ee703ba03bdc0ef80efb43c123c397724a4430222a335d0cd88cdb43310331c199c0661033a81a000d0806950352019e819f40d07034a01aa00d1a39fe04cd83b7943f009df0557031b90a320bcf09fe0456552e01b3a0a320bcf09fe20908200223790b648c5b47ff03ffc76cc8867021a010d408f00479071b8393c1cac07300399239b91ceea5d1466ba19b10cc40cc7034a81a901a0e21f8026a231b917bc05d01db40396915f4173b02e2a179409e4715e17de0aae15bf040142d92316d1ffc0fff1d8fa15400aa2072c074b81ee00f7407ce07cf01f410fa885bc03ecaeca926e824430222a335d0cd88cda466da1988198e06650667019840cea0680034201a540d48067a067d0341c0d2806a8068f81a600d1a39fe03cd2266c13be21f8026a2e968155c0c6e45f78e3717658373750ffb774823206f34e9ec3e5915f4062e42b301464414204f21c0f0715d3a3613403a270ffe07ff8eba9165c0f7b03f4a3f690fe2bb1107dba2be82b908519027917088add816c9088a8cd743362336d0cc40cc70667019840cea0680034201a540d48067a067d0341c0d2806a803468e7f813360f3a50fc0174013be2e681339a37b90df0b8dc46ad0357c0a1c0df602e2a17944ba61f8a18b6ba8442f00ea50700a0445466ba19b119b48cdb43310331c0cca0cce0330819a80cea0680034201a540d48067a067d0341c0d2806a8067f0347c0d30068d1d5da7535758239fe04cd887e009a88aae06372158917de920611bc8c5b45978166415ac855c71af05b247ff03ffc7562873103a801ef80fd087ec5d4787f082002316d1ffc37ee5d2c8ea5d179e0e6f075781f10510087de4201014644ef086fc46af836182bee383d04cd83cfd43f009de063721931354c3ff80f9220a11ff50937049d8ea300fe007c848870fb642f282f1904bc3ff8179e0e6f075781f100ed4851a11242778846fa3ff81ffe3a54448301ca00e620e664737a23e80e78a4430222a335d0cd88cda466da1988198e06650667019840cea0680034201a540d48067a067d0341c0d2806a8068f81a600d1a3a5d5cff0266c744a391e1cb68afa02e83a5782f105fc074aadb7e09e40519748739bc080108df47ff03ffc74348481074781d401d4c8eaf423e01d7174800e9a457d017400a3213c50b84171b849b824edc0b456ec088a8cd743362336919b68662066381994199c0661033a81a000d0806950352019e819f40d07034a01aa01a3e069803468e7f813360e8750fc0269909a88aae04ef812a871b8850e053f029bc7094e5ee1ffc0fff1cdd01fd90fe007c803e483fe97394b9fb52e8a8de819ae866c466da1988198e0cce033a81a100d48067a067d0341c0d2806a803468588072b68a6f0bd0b8a7846f2316d0f4489df1221811153a960cd743362336919b68aae03310331c0cca0cce033a81a000d2a06a4033d033e81a0e069803468266c43f009a6426a231b909540bef10fc823d971b8850e1c250e5cd1ffe055402b0a2c7d143c0f6e44bd8456527f806ce46afa9fb83f022be827c013ec1ce2224dcac4c111519ae866c43310331c0d22069402b2159282f105fc1cc8c100170d2b88d1c028111519ae866c466d2336d0cc40cc70332833380cc20675067b01a000d080d0e034501a440d2a0d360352019e819f40d07034481a501a7e06a80673033f81a3e069803468e6250bc413b545130db7d097004c544ab0dbc840b4237918b68b2f02cc856c9c91a143814fc0a6f1cacae56c09e4099b10fc0269909a88aae02550e35c11bc8c5b5bf7231b917de21f9047b2e5c86ee8dcde08008fff02aa0106412b427de02b0a12212892380842ce01684163e84640de682d7953f68dee46af835680df80710071321a082fc8e2e8271410010b628c5b5c5a015906fdc85d005b30e511717438bc0271231b90baa05d102f88804c09aa881644af21445b794237909e4099b10fc0269909a884aa05ef0e4b108e0393704af21445c69c3ffc0aa8095a13ef0512438ae0b4603ed2e0212d4c0bee0c0b08de447b2247c51d0392542888d4b04af4e33170da1d8a080088de462dae32409e420e504cd887e0134c84d442e8012a817bc38dc1c5a015906fdc8c6e5c77015090c9a0c9e1c80823d9124c88af1a960205908b008b61c6623d6d0f308516702f08de42d8a11c071ee895a1c72227983d1a050642ec201382002205912bc8c1f1c69a113813f48468422d09e7846f214c00a5c08f644f38e39012bc8c1f1c69a11384fd42568287814491c69a715c08c81bcd14c88f36862da2ab871ae0c6e45f7b7fd846f2316d0b30059915bd38cc43b121e611eee8f7a428d05a99095c715c70d684a10ec938ad1c5a0237918b6b8ba1c5e031b90be211b5459d0190811ec8a5e0a8505f8052f84e28200216c512ee05d805d38804c40b43ffc0f7c07e847db22be80a3204f23dd308de462dae29d0b30059905570ade8200223790b628c5b5c4e020596e4a853a052f0297c705423da11bc85b1462da1550155c05f91009a2e9c09c49376029d0297c11ec8c6e4a6fa512846f2316d1ffe0937049d814e470e68a36051d83df94c0e851a1c3783cbd09e41f11457d03dd94ba28cd7433101a10d11c33690cca0d1f02f11fad9221a1ef80ecc851a70dd09df4d5b04f24d5b10634aeb907483b221465356c10011ffc0fff07c381f100fd80fe75440210082b760445466ba19b119b48cdb43310331c0cca0cce0335019d40d0806a4033d033e81a0e069403540347c0d30068d709117f002f136df9c2125fc02f4285e205378e089b6fc3ff80a32383d079fa2779387c16c5706237251c11225dc0ab004e24213217446c660ac64467054282d8a316d14de053a052f0297c201e8c6e4a6f817c467a88646456d21355172cd84e0b628977027121745b7941521c0141ee00f9c5882080288df42248112846d41880eaac39ed0a3408da46bda35f90d808d5a06af81ac81c4c06f80389016c16fe62d7e18b686a40354a0b6846f211e902f44ab90a945ff611be86f83e070b9b202104b82839057159ed032982a1416c90b800f3e44ef96178279161786af83618afbc18b90c588c5a432aa0ea828a310187ff03ffc1fcc0fe743fa839981d4c0efb07bf81f400fd2367a4287029f814de0a761b5eadb2c6de204f21bd1a287c0a28051203d923b3d0f52b7ae1bd7815f0088a8cd7433621988198e0661034001a100d480cfa06838dee50bc237bd080aa16c516cc097704af372f82d8a804d6e4805d809c50fff079da266c0a62267b426a22f786a548d5f02a320fb9a49862e871321c511ab40d5f06cd035784cc0101044cba259812cec7ae1ffe26a003fb2dd610af805b14222a335d0cd88cda43310331c0cca0675034001a100d2a06a4033d033e81a0e0d1f05d382e980ba20fff027103ced133604d444d322f780954377603ee217f80c0a870946af81b384cf611594767a25ec143c1eca15b6376902d8a316d41ca099b02e8887e009a889a646372257909f2dcf60b628c5b47ff81550174e0ba602e88158509c4058e079da266c5514a1f8026a2233c6e7a31ba18b68fff1b8f83ced0af804454ea58335d0cd885d003310331c0cc20680034a81a901a0e099b10fc01351134c8c6e45ef012a86e6c07dc45f7b737846f22b7d0ae2856802d10122047b42ab924143ffc6b6c05fe0302a2b190b1c16a61f8d0441466ba19b10cc40cc7034201a901a0e04e25b7a84d584bb941c82002dbd40bf204d5441b32f682d8a316d1ffe057c0222a335d0cd88cda43310331c0cca0661034201a441a6c06a4035481a501a3e06981b80a15500ac485d505d702ab80bb0137602b202d19069c1001102c897702712dbd40ab036f90a1b15f1862da17e00bf2361518dd0c5b42f8817e063741560af8c10011ffe0a260513815f0088a85e2066ba33696dbe8662033284dd00cc20d1f034c012e06d9c131608008fff02be011153a960cd74336233690cc40cc70332819840d000d07034c0266c134c8956040b21560af843ffc179e14d243fb21bf1143e051406af81ec91d9e8d8602308c8b44b96865a1ffe079042788da801ffe0f3b5b598d00160348a274ced0fff05e7853490fec8df646fda287c0a28051206ad01ac80f648ecf43d4a36680d62097b025809980264c13786be8368742be0111119ae8cda4331019940d000684068f8266866240ac747ff82f3c29a487f6437e214501abe0ecf46c30c8b5a01418b91ffe3400533b2197019760514063fa3b3d0e28b1e646af83579330416c56be284de1b082d971174e057c02222178819ae866c466da1988198e0cce033a81a100d2206a4066f019e819f40d07034a01aa00d1a08de53fe0d8b826ec23da6c24365142d8a25dc0bb00441466ba19880cc2101542be2013846f215f008888cd743362336d0cc40cc70667019d40d0806910352033780cf40cfa068381a500d3406a803468d8b811ec8a5e09bb226f90bf2363302a121344a73c316d0c9c0c6e42f8819088dac100118b685241b0ead87829be054242442297c18dc85f1026aa74240c8c841904fb0450829d141c82b20d8510a740c5b42712193818dc85f1059d11b58aa30c5b84fb095e825c050e426343ffc0f2084f11afa018b91ffe057c1a5a211114cec865c065d8335d19b48c7f4331019940e288661068f8357c1abc06fc0a690c7994cc00ecf458f260a82f00d0010bc299da1ffe0f3b44ef815f01ffe1d4b1a9589a800fecb57b1a5a216c518b68fff0222a335d0cd88cdb45e7814640cc40cc70667019840cea0680034881a541a7406a403548341c0d34068d04cd887e018dcb5a7453d019380c9a04d444d322f78095435ba44b70176022b2b3da036721f711abe05fe0384860587ff817656b6c0aae0fb90401443f817f80c0a870942ac0357c202a86b40367099ec4a6084180265210a043343ffc6b1207dc42b2017f80ba0353d07ff815090a4835960563216381f8c94e74b5302f78302c1561a96c23790b628fff02ec02ebc0ac48ac64653a15500922045102340b1f862dad6100a84865205573543846f216c514dc0524047b2168817de0ca745d7057182d8a316d0bc034594222a335d0cd88cdb43310331c199c06610335019d40d000691034a81a900d520d0703468266c43f00c6e432602e9c174c05d102e9018b91ffe05191aa3a29e809a889a645ef012a867b407dc42ff018151c1e870946ad0357c1c4c07101094a31fd0c2220c018b508de5aa12d50c46da150a67b6316e1ffe07dc42b2017f86a688a6e029701351134c87b245ef012a812f616230c0b08de42a12329d0a4808f6424881098202a85543acb05e16a47267b46af836181b8e322d0a990c3702970506862da3ffc694c34b11a5a2111519ae866c466d2336d0cc40cc70332833380cc20675067b01a001a1c068a0348834e80d480d07034a01a681a7e06a203468266c299e21f8063721930699634d103d9214c469f207dc42b2017f9a62418b91ffe34db03d4ad3b01d9ea67b46af836181b8e071419168976c63fc237969c005424292023d90b440926422c0405543480610061b0c4f862da29b80ca020e503080c4f82002316d0a44054244d3219480ca0095a02eca156440b430dc0a5c05064627a150913de279a1ffe0518028a828b81d9e87b259fe87a987ff8d0110b1c0b1e0767a99ed1abe0d8603848c8b445dc060545ef013510ad8852416770fff03c82d15da2cc18b91ffe0549032e032ec18fe87145a022357c163c267b1d9f0fff04b70d0110b1c0b1e0767acf480c5c8518133da357c1b0c06d0036b01c240e28322d1a010d2450cb80cbb18ff0c5b47ff88e0868b284ce0222a335d0cd88cdb43310331c199c0675067d81a000d2a06a403548341c0d34068d04cd8533c43f00c6e5a3781f710bfc04e84302a14b017bc0542429214e78200223790b628c5b5a31025e9084a05d602b8a1688194c08f642920542846f216c5186e052e02a12149011ec85a202eb0ca787ff8d0003c843ffc179e05e60a6921fd91bec8df7437e237ed1ab406ae06af81ac81af606d2038d036180e2806b11a06a111119ae866c466d21988198e0665033a81a000d0806a4033d0347c0d44099a0a678d091685633120563a2c781d9eb22d028c3402846f2316d14bc0a5f047b231b96766cf5211bc88df462da18b91ffe311942960297814be08f64637212140c800484463fac14c0fb8b31049ec02d58190c0659430d0c4f87ff83ced3a96340442c702c781d9eb22d028c215885632156132ec1639177440c8b1043ffc6068cf7e603c3b3e11bc8cd743362336919b68662066381994199c0675034501a900cf40ce603468533c67ca845a02342113811ec8a5b02a1227b8282c316d6212b02d42970113867a831ba1ffe33d1079da261d80d432982b8c316d0c9c0c9e0ae305b145d30176026342ce80a4c12224ebc56f21ffe04de19d481f7115ee15bb062da111119ae866c466d21988198e0665033a81a000d0806a4033d0347c133433ac446f2504d14dc0a5e047b22ce80910b05342d8acebc0bb00ba70ac50400420d025dd975431b914be05fa09c30fff056d8cd590a4205460527014a80f52857c07ff856ec08888cd743362336d0cc40cc7066701a000d080d0e034881a900d28068d04cd0159067008a6f02888144866240ecf43fb2cbd917bc321b0302a1c251abe20c220c7040143172cc4117bc336546ad036680da40e0f0302a303d17f413d842ba831fd0e28871542590ca751abe06b008aca35780da2042804cf0a820417c316d0c5c8e26063fa193018dc8c8605ef8190440c29d2c02a12155014b409e74015057c09ba0cba42b7608de42d8a316d08888cd74336233690cc40cc70332819a80cea06800342034380d2206a4066f019e80d28069a068f826680ac8332042aa02a9c6624b2ea4537029bc14bc0a5a052f825dc0ab03310447b2279c18dc84264270215a4190c05d119778122140140ac64233045087ff8cbd917bc06054707a1c211ab406ae06cf835b81b4c099e0c71a121523bc15503e4acbaa11bc8444466ba19b119b6b2f643310331c199c0554033a81a000d080691035201a500d1a32ea44cd0159012ee09be429d0297811ec94df0ad90cd7433621988198e0691034a0159056bc25bc4ba284c6466ba29bc86849d9880ac2fe817ee13e70200210050b64b2c302e2ac4311bec86fc46fda15d41ab40d5f035901b480da006b104cf026dd137484aa041f020bd108c2766040b215501ffe329d5330012c01d9e87a9449d8227841721116657e8d5a02590cac983bc36680da4040142590c1dd22b293c944dba10a00838099e4417a416c368410050c5c8fff03560367c1c4c099e063fa26dd1b4c8da743570357c1b3606fe08aca10a0105e841e05cfa18587e3418b91ffe0987181b83ced09d831e6190d0c9cd09640be704cb236691b3686ce46ad01ab81abe0d9f06d781b701bec0e2606d301c24133c23640302a26dd17dc05450543029380a5404f4063fa1950142c07b2452d025d82258221a080288df42d9218b91ffe322418f383b3d0a30099746cd2366d0d9c8d9e46ad01ab81abe06b0035601b041b3e0dbf06fb037f81c4c071906b7036981b8e06ee0384835fc133c05c559168c90517ec0c7f4295017d0215e854c44dd2638d0962048a047b820bd11ae88bf0a6d08df42d9218b90c0a8c0e42fa031fd645eb23202a6214a409088b56032ca2eed3aa418b90cac055a177f0566043f8afb846fa12798f64316d0c5c8bee05fb0138518fe8a5f4af705b247ff824ec1d9e851804cba36691ab40df64c530bee09c3096e1908214e42c4086764677a331c199c0685034110cd846fa18b91ffe31e70767a146063e684b205f38c1dd202085460543014a40a540d9a43672c6191ab40d5f03608363c1c4c07090242231fd0c0a845e0657093687ff8c1ec634ec62e11be862e424d0196029b424fc242410050b648d5e037e31a9823231d28200a16c90c5c8a8e02a48197019763077063fa38990e288d5a06af836681abc06fc04cba13310b8a84c154d905b258d0214b0150c0a87183b8c69c635c099746cd21b391ab40d5f06fb038980ddc070902e2ac6d40acc087f02222335d0cc4068003420266809c28bee4249062e45fb818150be80c7f432c015693aa425b988cc10050b6486ac06fb020bd098217161ffe0af6057b81f712cce310c188b899787ff8c4f50a8a05290527014a80f52851118c7a2bd815ee07dc4b338265d099884b21886311787ff8c55512dc317303d92296988cc36681c1e20fc0999040142d92159810fe05ba025902f9c09988d9a46cda35680d5c0d9706cf835b81b4c098644cf0205d0acc237d0c5c8fff183da12c817ce04cc46cd21b391ab40d5f0360836bc0db80e2603848121109e80c7f4302a247c17f4065403ee2285d088a88af066baa6710cc4acea0c5c8fff04cba36690d9c8d5a06af836bc0db80df6071301c2409e80c7f589fa2f9c0c0a8bfa032a01f71142c1a2a0f6526290b65099a607108df47ff8c4a10a1c0a1e02888c1dc0f6487a9583d812c02cea89975829212241b348d9b46ad01ab81b3e0da621150fff183301f71620007f642be0111119ae8cda433101994163c05e103308347d3054111121a0335e0b6485660b15030391c1e8d5a0374837d80aca05c545df057882d922fdc3dce4f6219ae8cdb5816a1988199c0a46035201a34299e150a11be85b247ff8146460ee3090583d81ec9615c8d5a035b01b281b3406d203710383c1c2c0e1e026621531096204b003d4ac345090a0489186e8171517ee05de0302a18b118ac85f402c88619837e2c1b51abe084603680c0b4133c044444dd22bd80be813d8181d0401446fa16c90acc087f025121254617405c546fba1bf160da86ae06af821680dd806d00375026780aca18e342bd21808577c100517ee04c10b7ca1815105e8d5b46af21ab81abe071a038a18cf8200a237d0b648566035601b041b3e06e906eb837d8133c056502e2a2fdc177c04c102bd220bd096204cc46cda1b390d5c0d5f06d30371c136c854c424481254242416c90c5c899746cd21b392cce8d5a06af837d81bfc0e26038c81c240b8a8bf70302a17d0319e8c7f42b9019545dfc16c90980097f183685c5825902f9c09988d9a46cda35680d5c0d9f06d3026784dbc10051bec8dfb46ad01ac81b3406b12c950af702222335d0cc40675034001a10133408de47ff8c0e00f6485151829a25b860a48485047b22978d11c17e42704237d0b64862e44cba36691b3686ce46ad01ab81abe06c106cf81b701bec0e2606e381211133c054c4d0e2249c0be80be70286a31fd0c44171614b4688e1ffe04de180d214380a320515028c01fd91d9e893b603d08de466ba33690cc406650330819d419cc1015447b22278e0a416c913ac860544bf28d882be02c7810be2e9c572f062e47ff8bfd54cec8660032e032ec0fe407f40399039980ea40ea6077d03df81efe0f9f03f401fa418fe8e26438a235681abe0d9a109e894c11d9e885b049d814500af80b1e15cba21185d3896783a910401446fa3ffc5f242e2642248112809000481024103a99081a0410023e011f97f1c16c9181caf6c181f087f17d522a180a542fce442d8217c5ee88e7b46af8235d0d740da706e381c240e280d7b518a884ac1ab4043e3ae9062e443f8bef81cf6af9557860357c0eb886ba036801b581b8e0709038a02c984196bebe0c5c887f17d6884ac164e08da46bda35f91ab40d5f035c0367c0da80e2606e3810f84bb431fe0e128d5f06bf2fa697d2a357c1afc2f95459388da83172159810fe0d6f035d0371c0e120714021d0153142560534021f031fd519685f4424b087f035a021997ba4100511be8fff049b815100a8c2f81421b021b81ccca8890250884ac1c768e5b457b8217d71ac3ffc5ed4885b17bc03a981efe07e9174c8217c767c12845eda2f72442f8e7b836701bf0b27c94c11abe0d860afba217c3b14217c76742f9c0bf8171608028fff17a422cb80e600e9f03a883bd81ef60f9b03f4a3f581fbc2e68425083b390a28057c058f0ae70572e8fb74423084ad15f416604ea421c210e1284b1020e01ab81abe0da65c750fff17a1a1d400f7c2f1a0fd108df431723ffc5e448a3602900393c1d1c0748077301ee41efe87c207c7023ec11fe04a103b1215f05e468514058f0ae70572e8f774423084ad15f416604ea421c2125b64ebe373c1f261ffe2f1d178c239fc5e343bea1ffe044603a92ba645df0bb1a080288df47ff8bbf91d4c840d0208011f008fc04a1073dabbfd10fe057c15ce03a6942568afa0707a1c252cce0d5a06af837d80d6874fa373c1d721ffe2e9917652bbe01efc0f9f5de715f7574d036191abe2e5b4a6105b2431723ffc0fe407f4039903b3d0af82ed3456d817f808782e984ea421450163c04b115cbaba7112f6115946cd21b392cce8d5a06af815d01bec0e26038c81c242bd018161ffebaca0b64862e42fa02f9c2d020c7f42e2a18845dfc3ffc5d8c073207bf2ebd8afba1b051b0c8d5a06af836680df82e474a6106a418dd0fff02be0bac05c9e8d5f036701bf04a60ae470afb83b3d0fb8ab9c5cc70fff056d8ba680fe407f407cf83b3d5d308514058f0ae5d108c1d4842588ba71140e097b08aca571127fc366a1ffe2d910f6528ee412b049e5121062e47ff8ba251abe0d86038481c505c9e95f702ff01fd90c0a85f4063fa16a5479410050d9c06fc12982b9e1109c2e5b4ea4217f80962041c0265284a512fc09c705f386124302c3ffc5c8e15f703ee217f85ce084b1025923058200a1329425284be05f3875210c0a841c51130fff03f4a1fc509421bcd1d9d2e4f46af81b380df82530509e8b96d724c12c08acc100511be887f024a02138087c9d48435c212c408380d5a03692e3a82b3021fc1b0c06ee109a257dc57dcb91c2beeb8e20d8286c246ad01ab80daa2e3d0265284a5097c0be7351d05b242590263caeb484a517ce26ee1ffe07f6506caa6b8200a237d1ffe043604370399911f408fe14448128442560e3b472daae70373c1cf2080288df47ff821fc5bb88867021b021b810de043804830241c0e3807280398839990818081f1465a357c0d6806ce037e01bf80e20164f442d821990af82df4072dab7ec0e7885960316230f80b6485c5425902f9c09b886d249d021a096f8258810cea8662034703979155cb7b20bfc0afa0b15016902bcc3979155c212c5bd908b611ed05b24317217840ac48aa602e80171509640be7026e22e7d0da4861606ad01b501c4c92321ffe2dcd533da357c1b8e06f8083a0b7490fd28b274ce72b11558d0ac894cc0aaf61bf708df43172b6e90a3c0a3e0290041d10dc48dc646e3a35680d5c0d5f036a036980d9c253049d78673cea44237d0c5c8fff16baa2cb80b340b36039803a7c1dec0f7b07cd81fa51fac0fde031c83b391276057c042f8b6710d9c8d5f037c01c244ce6a12b02c703edd4c4858ae55fcad86428a02c78572e88460ea4212c40994897b03d8a116808d48671433a21988199e06a406a381784299e061c0c5107f1459302d791bdc8def437c21be51ab406ae06af81ac00da80e06035a01c400e14261b0fc50fff1588a216c5634057c16b4a24ec1d9ead6543120abd50b201d961ffe2d5b0767ab58c0ed88b26551d0624157aa16385aba8d5f15db2d5c9659898903b2410010b628fff1676a251c094804a6038f01cf80ee4077a077d21df81e0c2d4703b8228785a902b9d0f0d0b1e5a65040142d9225ec0a6211594258812c83a90884e0eba235680dc40e0f02a62136409ac04da1465a18151abe05fc272b08de45038b3d108b22d0c46af81b601b6e04f516868b4501dbeaa4d047b219d50cec867843310331c199e0688068b0353808888c5b429c029dc0a0c84fc461bacf58200a2938096005024265220e8097c75225a04237a11bcab2246fb237e91ab406b0036d01b6409ea25d1466ba33690cc40665033a8339811ec88d65526811301dbe8a4e02580502860f0c6e8235219c519cc8662033281a2819b4835e080088de42b3021fc58528df646fba1bf11bf48dfb46ad01ab81abe06b0035901b881bb60dee070781ae40d9006d506dd036180e282134436c81ac459660afb563a0b31c59768435023c8239c1cb4a4b708850400446f22238111e074c43a2a287808d0acbd458f2b9a8b110aa3875bc981c596a8fb6532f8acf8551c1fc25860b2ca08b2acee0bfca9d242562c6e42c702c7857dcaa8e16350b1d01edcac8c10cc8b259115e0459138981001080288de446fa19840cea0816447b21060090a1d4842422213930e4110908008cd754ce2198814b606610345020590aa8a32a080288de442302abc08b4082f4258810700994a07644b70247c14ce05a602132153116bc8cd64290829380b380cc703d62730906c4100510fe28d7500da1188109e10fa58ba2b9d03f02b1a1143c0511567b0401562822118155e082f42588132912dc097b1311a11687b7410050a28262415dc22118105e84b10265225b812f60f5f422d01561311cb1393aaeb0f2080084014eab219880cc2081642212106019b49d484332812f8109e0ce6105a8a35c11ac889e1e8d0400446f219840cea08164221233690cca0ce602352235908b284e2080088de42d8a3ffc1536054e054f2c148200223790b628fff15912357c1abc06b4036c036ec0dfc070003880aff91536054e054f01ca80e920f6f07cd03e7d57fe8514058f015850d1c8d1e434821988198e0cce033a81a5019ce046a446b222bc51ae07ae422c8a75c47b4ae743ec43ffc57362beb15f70afd857e687e855db0fb687ff81cc9576c396a57d08514050f01444578483160b1c0b1e154720bc87ff81d49576c1d320802a05e15e222118105e84b1020f013294252897b05f382e7d0c1c2bc855eb2aed81f740fbe4c9f0fff03f901fd00f64845a0235219c50ce88662066781a901a8e05e10a67862987ff8af080fec8c271f8d2bbd15e02aed8573a1f821ffe07f6506caa8187ff8aee1576c07f203fa2b9787dd03ef95cbc10050acc05fe057d2b38820022379574a86620330819d4102c88f642aa0113415ae88d64a5b8694846f23ffc0ce20d27034c823590ad8890e16770b2655030b1e4c49265f572d0ce7466701a40ea749af132f43ffc41b60401554701fc01cee07c8075b8ad081edc8a1e15c1a211808b4082f42588132912dc271356750fcf55bfa11644c74974608008401446f216c956be897e025f0263c0b8a882f42e302f9c0830041e05cfa20590c1c0c2f0330a19910f58866203328335c0cf80688067701111095c08f6453b8113827f41001080288de446fa16c922b284b10259012c03a9085c5508721eb1085205fc05dfa188414ce230c02422121411ec86754677219880cca066803320a96840b425ec0a622a5b22b30b261d6f0b260fe107ac4ea50f6e82d08926833501564213484ad2c540e0f4384235680d5c06e906d30159456561d484427010a42bc410050962041c0265284a512fc0be70b1fa271c26e41c24556485fc04bf0181522b285f4026d24cf8317236690d9c8d5a06af81b501bec0e260384ab078317294c11abe06d6038481c5055fc8d9a46ad037d8556485fc04bf018150be8106c5267a31fd14ce98020802899742662593d097c04b106fda20bd0d641ac6550e0fff02b3021fc0af82aec0767a99ed1abe973e53522382075d0a88910b6076103b3039e81c740ec6076b01da00ec8876c55112aab84c060aae1549a10050c5c88460ea4212c4083804ca44bf0aad51bec86fc46ad0357c0dc40dee070781c5040ec8a6702a6229380a540ebf463fa2fec0b50060545af216704ba28cd7433621988198e06a40354131b95592357c0dfcaaaa1b4e0dc7038481c5129b4287c0a2407604ea50ebf82212335d19b48662033281a901a3e06a20a67816c90bc205624553017400b8a84b205f381329173e897b030701d810c38313e41d804004330820590bc2804e55022a87154529ab552f43ffc1d9eaa824cf30fff104a817f854e88ecf46afa67b82320a97854d685fe153a2357c0df807101074a868117ce0e2649278605831721c240e28060542fa031fd20d8887a4beb04b1105f0566043f899e51abe06fc0388083a543408e2646ad0376c1c1e0afb2b95212315112216d525c12c9087410600aa8089e041ba12a90584100119ae8cda4331019940cc20ce60af788168523011390a4410053fe629a915038a8751abe0dc71461aa3d10b4205a6020e041b14160852a0258015310a580765449d8a8900ef02911046f21f84545a8478046f2a7c911ce260714f921f690f609676422c8249919ae866219ed0a1e02888f4694d48265d099884be02589d488200a16c90df807101298283a518b4862c50d02173817ce0611071324565513a0d5a025f018150da41d4842720107026e4a0191abe0718106a2a30d0b4c0b570836214a80be80612192f04be087d040044ed0269909a8841905ef012210b380568435b0400446f2119010be299142be0a7a5086a296b1cb5062e54eb23e5d500c8d5f06d38371c0e120714071b0a30d464085a506fb231fd1ab40612070f0c5a84870ad694e08100111bca9a912e8a335d0cd886620663819840cea0669040b223d908300554022687521106e84be025504ca8200a21183a9084b114d48133122b2841c147a2357c0df807101094a31690c58a1a045f3818441c4ca89d06ad018150da404e409b90d9a46cda1b391ab406ae06af837d81c4c071906d30371c0e128c8209328846080088de466ba33690cc406650330819d419cc0816505108f682d8a15f00b6a2972046f2237d18b6a97407dd03ef80f1a89da0222a502519ae85f10331019d40d4805d0047b231b9090a064c03ed2974d1abe0d8608b0a21182d8a16d14b7c1ce052de396a1abe934a080088de54b5210d4496e9746080088de462daa4e0528289da02222752c19ae866c466d21988198e066503308337c0cea0d0e034501a900cd2067a06730205911ec855402268149008d08837507a012211174895a0a04a191013cc0aae0637215890a5c7a3611bc88df544fa357c1b0c28c342d301211090a9c56080088de446fa16c518b6840205578974519ae866c43310331c0cea06801250a19e819f40d07047b22f5c090a099b148e81e39500c8d5f06c3291382d8a27682812852404d3217280ad0095e42270488898084449479848482ce0b5e820022379111c088f022401d3115ee2903442f8a40808d0874146732276897549ab473d416c547041ff3073d21d1508d086714673219880cca068a066d011150a70807640ec85a65187062e438a038d8518031fe16b615f746c325a311abe06fc29a504a10de68a35515f41d920b648c5b4317224990b440c6e4320031fd17f6065943108181517ce17163a9404f4429b054402a30128009421b9e146283b381c760e7b0c018ebe908c862e82d8a2ab84fbc056245d38508825086e783b1438d844228534061d95ce82a2015180a9004a0025086e780b58075e473d857dd179e18dd36c908df4493216841e6ea8a4500d08df4317236181b1c0714144f297d409088b57109a8c7f86af836180df00484459f0b5e9403078e92faa21183172383d0e10870a46ad01ab80d600e26037a81b900df2275d18ff0be741d308df449f8425109ec84ad41aa18aa0ec8a8821d7d0e0f4384235680d5c1d7446d302f9c9e4c2be80bfc7ad61ffc0fff07fb81ff01cdc0e6f075703abc0f040f8703e203e9c0fa807ec07ed03fb81fde0fe747fd2146408008ffe13e12275c0a94285853b3020592cf22855427803c994ff6a5d1466ba19880cea162002f002ab9009c3ff813bc3cfe4ecc205a08008ffe04ef013c01e7e8f2653b3020594ff6a5d1466ba19b10cc40cc7033a81a100d2a06a4033d0341c0d2816201415a1068106c07e542e8017e44ba68d5f06c301be05062100f42920505426ac237d0b62891f09bb212110bb08b6611bc85b1462daa03411ec8a5e140f831b90bf405a20271217602b8c18b91ffc064002f88149415b484d542ce025680fca8f56540321740285e0d5f063fa1be00b4a2d7a18b68ffe03f2aa0191abe2803432627fe82d9283a50b74974e0c5c8d86037c01c50440e31fe18dc8b3a4a2505d10b630c5b47ff815502710a7db09a2811150a8205390b10219d50cec8cef433c21988198e0cce066781a381a4e0d370355034981a9c16191030831b90bf0276742d8a2eb80ba4158a11bc85b1462da335d0cd88cda53d701988198e0665033a81a100d2206a4033481a501a3e161902b12818415ae8c6e452f817540bb09e5a08008ffe13a803cfd09d82766040b259e44f2495f74360a36190d888d5a06af81ac81c3c06fc038b09de10d0423790b628c5b47ff0335d0cd886620663819d40d0806910352019a40d28069e0b0c8818415ae8c6e45c70297c0be48ba702e8826fd26ec04d013bc900f93c222b6c1ffc0566043f89e1d4ef08df646ad0376c1bdc9da61ffc0566043fa76d87ff01f790aa8138842ce09dd44ef0270a42d20357c0df02d7a121c20de0b648bce02f205c586fb235681bdc05a416bd0c5a4316218480c3c31fe4e148d5f037701be00afc1e5d0fcb0b46194f06614332219880cca0cd7067705880222c858c24247eb4222418b90acc0534032a830e80a988b5e52e9814a42d0415980dd20dd702b2857a82d929c5d179c05e402e2a37d91bee86fc46fda35680d5c0d5f035901b881bdc06d5038d036180da007140358857dc2cf204004200a3ff84d44a6e4530189c7c1e4c84ce04ed0111519ae866c43310331c0cc206a4034a02059083005540417a9461097c043c057384e9938ea14d1354c18b90a98852a063fa4fac169c843e4c069c461ab435ee11ec867543310335d2e8c9bed0b1c270513852357c1c6c26b34dc90ffe0388083a518b48c270fcb15f74360a36190d888d5a06af81ac81c3c06fc038b21a087ff09abc0ed4a6bc1375a57dd0d828d864362235681abe06b2070f01bf00e2c1679434105b1535fa2b6c3a9a9679136e82e982b0c159810fe0d86037701be00e28057e4d45040042d8a3ff80aa807e5440b21985198c866643310331c199c0cd70338819c01a2c0d0f0222227680a700a7b02e801748174e0f2642352974d4c3e8d5f048fa54887ff01f792cf29ae61a3e8665066d25d187ff01f950ba025d346af838d80b48221145ff814d1087c12840b2c106346af81c50449089360b4888460c5c8c6f05ff82d3820d8887a0af508df5343862e87ff03ffc283626761fcf040142d9218b91ffe0c16060b839d81d6c07f5476ba1ff918ac84a102cb01c454344a18943580213c097c0d9e132f05b045afa7c2d14ce0534202f0d7b4360235680d640df6071301c490d0435784cc094c20ddc0709038a266f87ff81980197c1fda11be862e42cd02cd85af418b91ffe0566043f83dfc0fd20afb109a03039181e85fc05fd84e24c3243ffc164e1fda20a61006163c75a60bc2040042d8a2b1d158c8554040b22eb80cc286644331019940d4006a60a6786288200a16c5108c082f441d8456512f60f5f422d011a90ce28ce7433a21988199c0ccf035201a401a8e05e10a679eb88200216c910fe0cd7466d219880cca066106730205908d08418044f02199097c04ca5314017402e2c16c90b9c0967062d07ac8eb425d18235210990ce286620cd52146045d227982834299d0d8431690c58840142d92159810fe25d34613817f00bbc21294302a20ec0bec89ae043322138274c1001158e9ebd3fa708de423d01d851276817a4ba29620495e8cd784d7928991b0040182b3035ec0de80dee070f0236916bc8c5a42c105a0836801b581b8e07094bb5062e46bd81b781c3c08da462d214040c90295e4bc2054c46e321b950d5c06b20a5d81be85af4237d0c5c8c96052b02d7920ec12120a50153217f605341245a1815255e153218b486480a9905b2437e16a08443229fc22141bb815f684d2164e0fff02c90fc687ff03ffc0acc087f12de83f9d0fa0079052982357c0ddc0afb1177213487ff093fc4b6e87b807c3a95d03c54100511bc85b142d92316d4abaa57a42a8015481cac078c51aca1985198c8664433322d98155c0662066381994199c067c0344033dc1a2c0696067701a981a1e04ae047b2247c4afa8d5f06bf01b381bce08db4237222bc08c2044c049323d790b4205a202c5231b90c3405084507225b813cc8997427f22f3c183c1f6618b6a55f20d9064018dd253046af836180df025724390a892029a48e0a11bc88df51aca33190cc88cc70332833dc19dc08f6448f8121145ae8d7b46bfa35680d6006ac06fb25378320093486374100511bc8ffe073701f501e4c906143322199419dc08f6448f895211abe0d5e06bf0236d08dc84600417a11503f2c237d0acc087f06c301bb80df0106c4242215f89b8429582a64236d432c0d7b46bfa35680d6006ac06cf252d82d925348462a17161ffe073203a9250086af01b380df8040142d925348b2ac237918b68ffe1288a28ec1c9c074603dc03e1d08e81006433108cfd095421a706c308bb849bc133218b6a21145af219300b380c6e42f88ada87ff093fc4a008e5607372892045dc24ce0831a8b381cee8d5f126f01c50132ea1a0425f218991bd2359846fa16c90c5c8ffe07ff81d280ea48eae512408bb820c6a2ce06af81ae80d9206d0036b0371c0e120714115a293780998899745cd8181517f604e604e7031fd0a98a1b2052b04848200a237d1b348d9e46ad01ac00d580d7f10a5a11b9117c0460263b064c05f785051108c371d0044100111bc8434021a8399c0e7004710473a4c083310331c4942869402ae08184eb2c418d47040d5f0390a1c2413b4249a52598221d19ae8662034a834d90dfc316d0a82053e0557092850cc40d06035008d59493ea1f802b007c810c508696461b0331c0d4a31ba0d2a0d36437d0fff06830349c0d3221f83ac50886466ba19b13ad08662066381a541a6c0d0710df287e00ab8759608dc846026910c7f45fd814d0275423790b628ade456fa1244fb7c8de147ca92020ac48acf15bf05b142da247a82a0814f82c409606189f23f612220910d23b48184eb14100120c6a38206af81ae81b0c06d0036b036f81b8e06f8038a08a08099c235902222335d0cd886620663819d419bc067a122ea10091324100111bc88df4317221fc102c884605578912c0a98852111ca023d9123e0484421f02958355013aa11be8531053381e25090884bc024295ee84cfa43b8b10219d519dc866203328335c0cc82359110d0c5b4831a357c1b0c0709120d215040a72053c0b10219d50cec8cef433c21988198e0cce0667834180d54068206a70266c43f004d4463722f780c9806055108a2fb8186c05a1194f228202002237911be8c5b4443a335d0cd886620663819d419ec0680034a81a901a0e099b10fc031b90c98221142d08169809088485047b214c0124ca3fc11fc881682002109017de15c608008402042f227f82d8a316d0bd40bd605eb817b04704079151bd08d5946b20662033a81a542c400adf4557a27f84ed029fc0a700a7747bf0b5e42ce0488846f2237d0acc087f11c30174047780442466ba19b10cc40cc7033a833d819bc067a0831a357c1ade0d8606c7036f81b8e06f8038a08e084728078e51d8223d90864091f043b01211167c86e610b623594330a33190cc886620663819940cdc0679067b833b8080288de446fa16c94490106351c108b380b8a8d5f06df0371c0df02394047b2247c0908a2d746bda35fd1ab406b003560367809988997425a012f8417c237d0c5c848502422299c0b4c054c5108a2d7918de059c052ba122109ec114208008402042f089fd4490106346af8369c1b8e0709038a038d91904198546d219920acc087f11240418d1abe06ee038481c5015f65a0e1b3c909a08dd05240653a168847b43568356419880cca0cd7067705880443c3ffc15ec0af70a6a87dc846da20e846d48449150c05340c71a180918641001085c085e102d0cd706830221d0a781352080085b1454d81538153c8a5e080085b1454d81538153c0f1744ed08a4d09381620433b2331c0d2c0d37437d0cd706830221d0a78269a11bc8c5b4443240c819ae866c43310331c0d4806a906838533c134ca1f804d3a148414dc0524063722f780a9888f64302a14c40b440bee0857077082d9218b9462a05c542fe018150be80c7f4836214d00b548ba60c5c8be702590181517f60c7f42950153109ca43660c5c86c14362235680d640e0f038b22f18200a16c90c5c8d5e037e01c00105e85c5426102ad80bf809d645dfa1b510daa862106ad01ab81c1e0e270a718605861b8c6e89801063912414d2821702abc154e05e1402506210cb3208c1db708df503b241b10908848c02fa012280a9886054237213981afe899743580d9e859f08b442b8c237d11b6846e44578245c124c85a116bd04e8454309b78360a36191ab40d5f06cd05874831c236d1af68d7f46ad01ac01b9e06f206cf01631132e84be156f08be02d30236d162ea06d1af705b2431722f6817b618160b6485c542fe08aa90c0a84ce44d7813600a988a6740ed087f02fe025f809d084e944cba299c087c8d9e423001ac01afe82f6080085b15141020591536054e054f2293856b22b5d0b380bde435b0887466ba19b10cc40cc7034a834d80d4806940823a1be820022a681cac078c44ed02178102c866143310335c443c1001080285b247ff089911534055002a8839580fa8878c44ed011153a960cd7466d219880cca0661034c0205943fe0f9642d2017f815f41311417f05b147ff02d9c0b6805b5111d81c841e4c8edb10e181e35155c040051240534820c68d5f038a08928102ca01342f081e554340a189423021a29076066182428484846fa37d90df8a1965101235681abe08be0219035ec1b0c04844229046e82002100518b68ffe04ed0111519ae866c466d21988198e0665033081a000d220695069b01a900cd20d07034a0347c0d3021cc102f020591336041810fc031b90c9821ff10fb01e080fbc85a41108a357c1abc0d7e0417a11810a5c237d0c5c8d86037c01c5016bc8c7f459f8422514ce121211be8ffe02428121144021f9643a610060b4c059e16bd0fff02aa02ab80ac4856142f08b1f82d105718292817c426a482402c3221d5104a8237d18b6862e42b3021fc20c68d5f06b7836181b1c06f8038a0155010ec0ad650308167018dc8b5e43260169818fe8484452b02479089808a6041ba25683d34100529a48dfb50cb21ac808c006b1105f13e00965959f8200223791ffc0435071f039b911ce21bf072d22be80b4813e0096594cd85570316d1ffe0ade456fa19445a3c18b916bc85a5063fa2958123c88a70f1d0a67045f0169849b42d7914ac425a0df0070905af218150b420bee0add0d5f037e05348831c17c012b6269e0e24a02d431305b24317218b118b48c3e061d86bf02e2c347d0cca0cda2ced0df646fda35680d640d7b0358a14b857d04b2ca6ac18b90c588589061d84cd05af410051c3c87114389235680d6006b20356036780d80082f421910518200a18b90acc087f059f0229c16bc85a50587831fd14ac091e443b220fc08640b07423721bc10d5c1afa11b48b1642c6211540b4a04f410a68c47845f0169858b4237d0acc087f024221b051ab406b60369010e826e4100511bea14b445f011800908906c4417a14a4087205f4425d097b0298850a8200a82f420a4236e11ac949b13ef08de4330a19910cc406650338833b811ac844e11ed040146af01b380df810532c9f044d11ed05901f8f05900fcd0a56123d062e438481c50181c8c0f45fd94e3825889bb82c807798ec00d1f82ff02be8607416c90d9c06fc40c709b742728605857d8c0e8317217f815f4170802d8230390e12939446af8323ca0c4369c0dac0dc7038a08449150c05342cd3062e4275280582a6430ec32cc10050b6486ce037e0418c0b8a964f42fe025f8099484b10ea4221383ae88d5a03710383c0a9884da0c0b062e46e381c240e28054c4302a14a0d54416c518b685ea02f601e4513b404d44a4e844483310335cb3b4323c63fc16c90df807100b5c05c584ed017c0088a8cd7433621988198e068006838266c26a48319164c0fff4181067611ed0444429c050589800710837c20d186538818463742d7d0b60904045339f0b82a6214a863fc17f815f4100b4b84a4acc9ca458883fb43ffc0f649d4a0f530fff02ca0ecf82c88fc682ff02be8577410c446dc3ffc0feca0950fc1083743362331c334c329c637412c02cea8a6741610cc7033616768ea4212f809948d9b436721ab81abe0da606e381c2420d885f40295081bc857c1134234416c91ffe0bcf02f302f1c0fec875c039e01f640fc085c5457d13ec857d017f827c0303a3a941e6b0f610fff077da4ab915f43bbe080285b2431722538129e04a8078722f3c09948d9a46cda36791ab406ae0358038981b4c07110316230ec18fe852a215f0da706e381c2420d885f40295026e90c0a84e50a990d5a0de505b2470f21c411ab40d5f06fb01c240b8a85fc0c0b05c544bf04ca862da2b5d0c882b5a11bc8c5b47ff03ffc146c0a37028e028e814760728074781dc81dce0f6f03dc03dec1efc87c003e083e1d0f8a07c60239011d00c600c66033007bd00ec284a10f8aa2bd815f40f764fd8a275c09d809da04ed8150014f60f2f43c5214603fe407c842cb02f3c402080aa0d640431036008db82d8a2ab83fe60f5a4ffd880550aa8056243472198819be068a045b81415175e283a0c5c897b02988153113ac852a355110064331200682aa0110920dc158a08008402055788000400c86623fc50cfa03449dd482a62299c836419b80cf806880347034f83ea0158a1ffe1d56433101a541a6c7cbe0b628fff02e887a351a2e8665069701a70b71c7528f39c10013fa484020557817843fc00562455387f890cc4066e033e01a201a7c06a0044f9fb882d8a3ffcfee416c51ffe068e4331019a819be068a034a834d8168e05714ebf01750fcc4155040b47f0d0aa805e102d8a3ff81ffe0b660557015891a3c8cc7034a01a680d3c0b3b3a9905b14803219880cdc067c0344034f80d40089f02f082d98095c09f707a3a18403a940c4f430e0f5a8ea587e4c3cae9fac3f2d1f9425ff05b147ff82abc08888cd7466da75a10cc40cce03350337c0d140695069b01a34168e054242b8a18940bac04264283045c82f084bc10aa87d120a1c04f20fb721448143e0f4747ad27df03a9c858e03de2118408aa08da46bda35fd1ab406b00356037d81b3c14d20f0792f082d8a3ffc155e0444466ba19880cd40cdf034a834d8168e045c02b8a1758213410010f9085960f8e02f3c20c68d5f038487d443eaa840205578158508888cd7433621988198e0684034a8337819f40d070344834fcf96c2ab80ac28554097690068fa11f4c855381ef1113e0c1f3e490444466ba19880d2a0d360803215503e860aae0ac5055e3e610400420102abc08888cd7433621988198e0684034a834d819bc0cfa068381a241a7e1f2d02b123ffc168e1e100b630aa703de2227c183e1f20026a07c901e5e8977137d078a4257079ac13f63d1e17bc0acf0302a2fb856fc7c591ffe0444466d219940d302c7e0bc4753609e40b27028c07c403e12237e178e05e60842079743de4196080bc42250b504b0e20c6905d46af81be00b609f0016bf05b045afa4101093405a82113062e45e78418d20ba8d5f053381be00e1205b0495a8b5f823207acc1eec8afa0f74214380a2807c8427902f3c2c4413e02e13057c3dc705f402e2a4b64607c1ab86dd413c83db207c84de68588827c016f90817217940a325c263d8084ec058f07b28279008d64eb081e293d6c13ec09f007ad529a413c309f30c0f82002111119ae8cda4331019940d080ce604df2211c23543cbd0bfc1eb63d6b040046730347c08d48424158d062845d70ac682c807bc89f604f80abdc2b6c15ee1e3142c7013c83cbe84ec04ed0276c14f60f2f43c527a790a8805480afba36191abe06fc0dc602c783e442c780f7887c845e7814643cd60f474f3983d693d0685540f452331c1a2c0d1e0557015890b628ba702e9050687ff81a240d28069a034f075b816762b6a1ffe1e784331019a80d2a0d36080322d1c08b40aaf0ebf042682d8a19f00d100d3e05b31dd58298825ec0c40062c470f235681b5e06dc2b990a4e0258018543a940c5a470f2387d1ab406ae06d7836d809ea281a3cb2850e3cb10b5f42d8216980b4a4d7a3c9e0b1e07ff03ffc08888cdb466701a341aae0cb70a8504004200a28780a22051407ad23d1d0f908bcf0aea211111c3c8711466ba35680d6006620356036780cc206840f0782059108c082f44b30132912dc097b04df0f2f83de2780d0a1c0a7b050f014440a281d4b07ad23d1d0f90966b027902f3c2ba88e1e4388a35680d6006ac06cf0783c08888cd74331016c51ffe0695069b04019155e0ac645a3817442b8c10050830082f4222a25fc0cd884ca4663812a809600d0704d3078a8279075a40f90966b0de6877b10aa805b147ff03ffc155c0561468f2752d198e09da034a01a680d3c0b3b056d22d982f94331ceb2c16c50a321d824457876a53ba686620337019c40cf806880347034f82c8888d644ed0276c08a29dd5455382b1d0b900b8f09f90c1f025704fc8200210050d081006442301168108e0f5a431002f3c0c588e1e470fa1c411ab406ae06af81ab01b5e06dc06e781bc81bec06f006e3820bd3b6e84ec137d05b24797a14c4277a85d002a6213d113fe09fe02e2a2adc0aaa058d45ab85868200276803a9616444331040193b20842402f00ac6846fa13b013b40f2f43c525a48179e1d9505afa16c1167c45860df297ec084221ac00e14603608008fff034a834d8200c845a021203d69168e062002b8a18b117dc16480e21046a46732199419b4110a0b6285d60ae3062e46f70383c16be85b04607232b80b4c4d7a0b6486d406fb017150bf8097e13ad05b147ff017c90b9205ca09f90442466d219941a3e753a1ffe0694034d02cec56b4100113b40445466ba19b10cc40cc708032341c0832269a0cc40cd70885053104bd81435099486dc46ad0d9a8999108482f082ab8563417c856d4527068fc25ec0a6259d60802887f0417a1ab10d628d5a0359035981b340dfb0433164f8200a16c9153e055002a9039580e940e9703dc01f381f3c081e0209016f016fc167a028c9d258222a335d19b485e20331019940cc24a2239f80bcf0e8826fdc18b48e1f435701bc00f98859e160d062e457d0715d191c0649062d216c125221c4218fe85f649cb0e2683172740d1ab406f20713031fd0b4a73ba16740ada424421550154e044e12bd087f06b3036581b340e1e043306e8462d42f3c0af81c550e35072f50a420529052701e950a221cec4e76a35680de40c3b0b150e1e393308de446fa18b910fe0c7f47132389d0e2c8d5a035701ac81acc0d9a06f7038781bcc06c4043302d790c58848442ce01868123e1cc2047b219d50cec866206638335c1a2c04444276014e00f34899744bd825b81ebc850844578b168227012210cf48cc703360442846fa18b90acc1c7e4e4c072840a989ca746ad01bd01bdc0e1e05af218b10b408656063fa4d791c4e892e03570379858b4237d0c5c86c10713012110a6a31fe0c5c86e246e3a35681abe0e260388031fd187618b210fe1c8946ad072080a988dc646e3a1b950d5c0d5f03590385c0d6806ce037d1c84843f835981b340dee070b0219838782d7a0c5c86f207130428863fc18b910fe0c5a470f21c410e228d5a06af81ac01b2e0e2606e381ad41b3c0c7f42a6221980a680a6604c309978317231bc0a5405f40dfb86ff518b48b3f070f2387d0e208d5a03570357c1b3e14bb4d0e2422514ce267a15f413e0181f08df4317221fc37c01bf6447b812143876104046af81ad00d9c070c03880219818b4862c432a86fdc0c5c8c7f4713235681bdc05b0459f1c06846f218b910fe0b570dfe8701018b4862c4307018680caa0c7f4713235681acc0d9a03710377c1c2c086602a6214b00c400f5e450f07019160e8615022601e9538260444466ba33690cc40665033a8339811ec845908d108de453b8265d0998896e0255013f90d108662033a81a2811ec84590a110619425804cc8317238790e208d5a06af838981b8e42420be81bf7062d2325d1c3e86ae1c5f06120f9908df48b0a18b910fe06c146c3a1b111ab406b00359035980d6c0d9a036901b881c1e06d1038b021980a9886580a719ba5846fa14a40a540a4e0de7a2d5c0b4c04844360a35681aec0ddf070b0387808ac0c5a45838619846fa438c8b0c10050b64854402a301520127c04a00dcf21cb01d2e07ba07cf02078082405bc0afba1b051b0e86c446ad01ac00d640d66035b036581b3406d20707838780da207160b3d021fc10cc0bcf0317231690c589ba14da20638d0c0a899e427209978266212d90c2a1f3211bc8c5b4dbd22cb8165e0599039881d400f7c15f746c32357c0df81b8f42ca87e18dc603c790af86e1637108bc60bfea16b0c6ec16c90b8a85e536c905b244ed011150cd88cc7034a015b117bc05d002e2a1794d84c631915ec0afa05ad816b016b40bcf36df040142b30161129ac2c1a0ba01a1a44cf86d8436c61b660db22393c1dcc692210ce0e3f36b31b5f0b650730077b1b59871b839fcdacc57dd1b0c8d5f037e0171517ce6c22080288df42d9218b934901b39421b021bc120e18490da1817151bec86fc46ad0357c0da40e1e038a026e90c5885f431f1062e45f381815137486d246d3235680d5c0e26070f9aff82d926ca91b348d9b46ad01ab81b3e0df606b7036980b8a8be70c71a267909bc6b9e080288df42d9218b9361405c546fb237dd0df88d5a03570357c1aec06e606ef838780dd00de606c303169361815f7459b869340fc486150583a115910740420099904014d2888df85f39afb8afba18b90d8286c446ad01ac81c1e0e1e038b0181518b4862c432a0184463fc10050c5c84b202652133108501a8e46ad0367c0e081ae7426f02678343886ae03840387c0c0a862c432a06008200a237d0b64862e42b3021fc34fa8be70d5fa36691b3686ce46cf235680d5c0d5f035801af00d820dcf0379038981adc0da6038481c440c0a8c5a4316217380c22065404dda31fd086c043a43a88205c156e062035270401446fa6aac18b48e1e470fa1c411ab406ae06af8367c1b4c07090302a6abd086c4f263438899e4272012c8265416c90b9c1a88354f0bfb18ff040142662132908501a8e46ad01af00d820dcf037902adc3530897b079d03a1cafbc100511be9a9342250225c58b4237d0c5c95f7446382cdc58b4100510fe0d6603690219908384f26080288df443f810d80818081f04dda13311b4c886643570d678200a237d0b6485c546fb237dd0df88d5a03570357c1aec0d9a036901b981bbe0e1e036a81ba01bcc0d86062d26985086c086e04378391d09d4860213750401446fa18b934a88b3703a8869340fc486150583a11590962083a09990401446fa57dd08940897020802adc58b410050acc05564211010782664237d0b64862e451b014800e52074803e103ddd344405c546fb237dd1bf68d5a035701ac81b3406d2070f01b540d62062c4d17213b02ee01e620c400f5b4bb801e6114b40444466ba19880d00068404cd017e4270c2f9c343886ae070f83169184e3dea1adc0da631c704004200a237d0c5c99a6451b028fc0a400e4f039483a380e900ee603dc81f0818ee0f77478b22768088a8cd74336233690cc40cc70332819840cd4068003420341c19cc0d1f0ce2a2ab81ef48c27062d238791c3e871146ad01ab80d6006ac036a01b700de00d9e0cef03d6d0c400a16450ba25b812fe08af0417a1060084c205a0800840142d8a28783398056242e882e9c334e0816420c020bd339e0798452d04e28200a12f82ed8273e08008aa602aa01619102c844c022d04688200216c90b8a986406fb237dd1ab406ae06cd0383c1c3c07050302a31690c0084de04cd83de90c2a07a44291026990954095a02652205912dc097b02ac03d6d08b4109a11be85b2431726545166e073003a883bd81ef60fd6063b03c7d13b40445466ba19b10cc40cc703400341c32b8997102e2a61901bec8df746ad01ab81b340e0f070f035e80dd00de603828181518b48600426f0266c32f607a8430a87e28200a1488134c84aa0266213290850097b055b8231c58b418800fc48c27062d238791c3e8d5a0357036bc1aee0db60378013d4080285b2461381611160c8b9e02108281822b418b11c3c8d5a06e781bc80802858a458ba10b055bc2a98160c1f8a080288df42d92647c0c588e1e470fa1c451ab406ae035801b040de40df60713038bc0d6a0d9e02e2a6399080285b2462da18b910fe0728039a81ce80818081f0391263fc10cc09da0222a335d0cd884cc43310331c095405ce04b381a901a0e0c970392231fd0a44064c282f05b24317264340b8a986406fb21bf11ab40d5f0707838781b0c07140302a31690ca80c7f430918e98317263dd1ab40e260c7d031691c3e871043570357c1c5e07090c7e22f98c7c410050818081f30dd062e464b98e7831721844187631fe0b64862e47078387818b485cc0613818440c0a8654063fa1c590d6406c403a703978afbc6128302c57dd08940897162f040142b3021fc137489b7441f043a82d921b050d8486c446ad01ab80d640e0f070f01c680e2c062c4c6782edc302c18b90c0405f4063fa30e832cc1005098409d6442b0bbf8200a237d0b64857c059305d1c2fa0189d443782f3c2fde85ba0c02262c12b908dee437ca35680d600d9f0385059f04cf410050b64887f0bfea603508200e0f4384a35681abe06b806cf81b500e20043e04cf218b10bf805de13ad0401446fa60c5086c090702060207c179e05b2443f8616830fc988646af81c24181c8bba05db818b10e2286b0035a83678ba0c16c910fe06b4036701c4010cc099742ef062c82d9221fc30dc0c0f4707a1c251ab40d5f06fb01ad00d9c071002e2a219818b485ce099905b2443f86191173605cc062d21c450d6006b506cf16e482d9218b90acc05c546fb235680e040e1e02fb2323862d416c90c5c983f0c2485728181c8c0f42e2a17d01bec86fc46ad0357c1c3c071403162195063fc16c91c1e870846ad01ab81bec0da602e2a26d9173626ea0c5c980d4707a1c210e128d5a03570357c1c4c0da60388026e90c5885f4301d05b24bf8a16e8178c18044c12257210df086f946af81ac00e20070a2ec3040143172159810fe17fd4206860351c1e87084384a35680d5c0d5f0713035b81b4c0710021d031690c5889ba4647030e863fc16c90c5c8c0e4607a2fd8176e05f4031625aa063fc6008bff45a48afbc18b90acc0639087515c88bfc057dd0d828d5a070783878b4bc100511be844a044b85fc82d76303a2d8216ca179e5fbe144c5e862fba97ec0ae417e582d921be10df28d5f035801c400e145bee080288df4b7b857dd089208970b7125a983a74100511be85b242e2a42101bec95c806ad05bdc1c1e15f742248225cb714237d0c5c8a36051f814801c9e0729074701d201dcc07b903e1018e818ee0f7745e785d9c2f780c0e4b530f7a8200a16c917dc178446ad01ab00d7006d406e781bc81bec070402e2a18012f4609cf49f822138132e86ce46cf2357c0d600709038896fb84b7012f8bd0417889dac10010802882f455b810602f120f1644ed0111519ae86620557019840cd40695040b210990ae288af022d016841eb686200b1b15ca45f3812d40e1092db136f05b242b3036680da40702070783878181e8c5a42e6017150bec8df746fda1ab80d6406d5038281ac40c0084014bb58273d2818884e132f04be0200a20bd275e59260b6485ba0bafa35681c1e0e1e060722edc316416c90acc06dc061f018b11c3e871043570357c1c0c070906072303d17dc05fc05dd017d90f308a1604cf813b01eb68444452d13f5856d85c202b90173c45e305aecb7cc21984cbc100511be886e021c057885e797398433838dc9f6418b92e368e4f03dc81f080c74172206072303d0bfc0bde03cc213b0088a8cd7433621988198e0691034a015900ad8859c2e390566038425a980d5c06f502d0016902d7416c90c5c85660b84a383d0e1087094b53035680d5c0d5f06fb038980dea071002e2a31690c224f422d6e18ba0b648dee437c21be51ab40d5f0358037d80e20070a0b7c817150bca0c5a42e60c0f85e302fdc607416c90c5c86c14361236192d180d5a03570357c1c1e0e1e038281bf0181c8c0f4300217150b98065418ad086609990b470ae305b2431723039181e96d8062d218b10b980c8e032a13d482d9218b90acc0e1e470fa1c411ab406ae06af837d80e080e26037801bd40df005c54b4082f980b980b9a030021614195c5a620bb80bb70316238791ab406f20b19070946af81c40187c18b2181e96b149e1a32381bec96a718b505b2431723039181e8bfa09ec2173018fe8c5a47132356870f416c91c1e870946ad0357c1bec071002e2a309c62d43039181e85cc05db85c58a1f0a0682d005ae83172303918b4862c432a148e82d9236192d188d5f02f282f189cac1b051b0c86c446ad0357c0d640e0f037e01c58181c8c0f42d9218b917f605fc09df8c7f82fe0c0e8527054c859307d987ff16458258825ec26542bdc221429380960054c43712371d1ab40d5f06fb01b3829a4132a0f9085950f790c7f42fa09ba86cd21b391ab40d5f06fb038980e125356080285b242ff030391c1e870946ad0357c0d580df603670265d0998897e025f01715096820be0b6489974266225f809641716105e84b109990d5f03848c0e867b092685930ffa87ff03ffc0d180d56065b92e3846fa16c90c5c85660707a1c211ab406ae036081ba41bec0e2606d3015940b8a857945f382d3c169c161f27930b260fe30dd74376235680d5c0e0f06fb8389ca6ac4adc8acc2c980b203f3e2b7c237a09088a5618ff040142d922538129e13260b6294b818b705b24317217040b84063e063f01cd80eac0b7605bd841f121080e0f46ad01b042bee16052c0913440ceb05900fc905b04afe0b5f833a833d811ec8459124d043e09d3046111b508df42d301211167c1f9215ee11122bb0237e1d7684a1255d05b144af81760262c3ffc163e2b1a08b011aa11bc95cd0222223d919ae88b6278f0be702fa0171518fe86220cb30c270b8b08df4527057511c3c871046ad0357c0d820dc702a6224f8ae5c357c6e3c17150bf8275a0c5c862c462d21878187e142f283f0bfb0cb312ef0ceb04f4142d04a009090be702f28c0f846fa18b90b340b360b5d0fff079da1ec90bfc053113ad05e22b79049c049d08f68adca1270127456c6088a8cd7433621988198e0691034a01590ad8454a446f416c5088a93b5066ba19b119b486620663819940cc20cfa034f033f8131c909209d502d984afc10012b12842e042f020590cc286644331019941a4e069202b20534809e40c0e4607a2fe817ee0bde09ec94aa86af9063824e08878abfa13c829a40c0e45fd02fdc2954944f0fcd0bc602f285c582790552117bc155c2aeb14d2181d05b245cb82f9c181c85fe1e1f08de4ab4a198819ae0d270222a127011ec8cef4667034980ac8557e11bc86750348823d90ac8049c0222a19b1198e069402b62167029b216c20b648c5b449d0111519ae866c43310331c0d2206a4034a015900ad8859c059d031b90c9805d00a5522e5c2e2c5348607c13c8a96c150929be0a5f0a0b056c846f216c525ec08f6424e04d1514bc0cd743362336d0cc40cc7066701a100d48069a03468533c0a8494e742689412846f254a10938093a097b08f682002237929fe84700222a335d0cd88cda466da1988198e06650667019840cd40cdf0348834e80d480694068f81a340ac814cf0a6f815b127108bde02aa01819181e881645f7017800ab00977056321765084c8b1e030e045c846f2111119ae866c466da1988198e0cce033a81a000d0806a4034d01a3411ec94cf052f0150929ce8bde030322fb809c284d113350c5b47ff846d50c8a2cee0be831fe272e418e11be88be090908de462da2ce8121e0c6e452f854286f7235681c4c53560842155a0c5c84f209e6a16c90bcc0bc70b8b13fd18b7044c091105b244ef817f80c0c8c0e49de22e5c0bb4171629348c5a470fa1c410d5c0d5f037c02d7d169c0b4f046fa4dbc31744d0c338c2f5c2b24331c339435689ed416c116be8b4e289f08df42a301520127c04a005032121120ee1b6a11be85b2431724f0c0b8a8c7f499901c590b6086b2049f012800d88121224e419b20cca4efa21a219ca0c5c94800a39a5219291c12ae42d822a3c1bdc8c0f46ad032389e54237d0c5c854a049f01280181e848446471359846fa51c10df08d5f03880146462d42fe8169c0c0e42d722a3c09e20def437c21ab81abe0e0603880509862d4237d28be146902d821520127c04a0062d2121120ee387a0c5c8dee437c235681abe0e260388031fd18b48a8f278705b24317251510a9405b046f7235681c4c0c7f4647018449b0416c9181c8c0f49e1817309ec416780c5c935e463fa24f8169e4e2e11be862e428f028fc0f4887c947bd228bc0c2a0a06462d236d90d5c387e0a2c0a2f1e8d06ae0de10cfe433283368220c23790cc2066a033a8405511ec8458084d05b2471321c511ab40d5f070f01bf018b486140b8b05b243172159818de0bfa0302217302fb4309863fc14c808bc24da0bf2138a1ffc0660065f8ffa83880c5a826aa17c4637415a4244416842b8c16c5137c85d609c308df42b3021fc091a10ea10fe06b9036a93ed846f2335d0cd886620663819d40d000d07047b2266c0a4813521ab41b520cb44d2611be8548049f0128022b28484483b8d9a866ba19880d00068404cd04e1843f81510127c043e139f13e511bf05b2431722ffc17fc4f520be80be727b106fc4965a357c127c04a0268d08df4707a4cf51ab4093e025001b04242416702b6416c90c5c8bfa05fb831fd0b8a871446af86fc863fa1680169c16ba181c93c305fd0c7f87130c7f825909bb894104458331019a821343ff809e43abe0b648c0e4607a2fdc17cc171619b411120a62285e0acc0b5f46f7235680dd20dd702b28aee8222a33690cca0cfe04c72255897fc10051076041c136d0c37189f0c1e189f0400462da3ff8106c04ac04ab12e985cb89bb85cb85f5837c2357c6bf43568713418b91bec86fc46ad0357c1bdc0714271b06620ce30d5f0e290d5a0e0506fc0b8b062e4707a1c291ab406b0071301be418fe8b4e16bf0b5f483a8e2685f30c7f846f24df0268a0445449d023d90cea8cef4331033381a4e0d2626670cd7433621988198e0691034a1333852f044b09a2c33f926848665066d1345859f85b083610389c80bc1ab86f7c237d0acc04844360a35680de80dee02d005b0837c01211167c16c21bdc16c20b8a8bf70c0908df431722cf80b3c0484463fa1b110d641c5a11be862e448b812110d8286c446ad01ac81aec071604572167863fc229c2c2432d863741150417c37b898f43618242412702224198835041988345419f9257a4c12169c0bfa09888aee846fa18b91c1e870a46ad01ac00d820e26037c901b859f8c7f82b20ad68317237b90df28d5a0358038980e140c7f45f30c0f82b302d3c10f40b5f46f7235680dd20dd702b2857986af81be00b482d7e105e845209090c5b431722f780c920c7f4326031b9196c0c1e0523864683172375d0dd88d5a0357037b81c1e0e2702d822d7d0c0c8b4e03248c7f846f223d912744bae257c335e1abe1c2608008cd7466d219880cca0661067f020590974131a0cea8662066b8886856b219b1198e1a52200c8662066b844483310335c222c33f90cca4b1215ae8ad6432205f287ff81fc909421da211bc8c5b451b814702a1415310a1a86e246ad06dc83570da688580df68707a35686fb4277c09e23c3e0c5c8566065d0197818fe8e2646ad01b480e0405f51377062e437e240d11abe0cba032f01c5063fc3368222c237d1b0c12bc09090662034a8ade847b2198833ac237d1b8e06f802a6212382d841c251abe1b3a21128cae181d062e4324848d521a4303e135e133a080285b247ff03ffc105c094e04a7812a009520e3e0390039f80e800ee703ba01dd81dee077c077da3bfc0f00078243c28103808220b7a05bf849bc250c4a421abe1be209e412874317249e11ab40e26212d04b8098d0bfb09d10cfe2125127616bf062e4637813c824ec4a062142339a0b608b3f046fa49d816be9241024221b051ab40d6606cd1271837c2357c0d6806ce24e30cc71a0f087f043304c983172159810fe057c08f9231bc24b48a56059f816c11bde86ae06b701b181b4c10d9043b02479114e1de60cc4068809fd08df43172492c09e4124e05afa16c1248206490242241e0607c3568707c1be11abe06ce22b308df4915249111ab406c10242213c8920c37b80b60859e0ef308df424c82d3c09341231091aa1ac01b5c0e0e03850273c0c00181a0c5c86e4037c8434c2a6418b90c94064902a6216c10dca86b20df508df42b302d7d1bdc8def437c21be50df48d5a03570357c0d6006b203608363c0db80dcf03748375c1bbc06f20386838bc1afc070a0372812110aca04f208fea2a18125c0498029902369179e0c47090182adc2c6c15e50c020b17457f216000b02325e0c5c854c432501819117c050a049b22f3c188e058d42bb0ab7846fa159822c0916e48d68169416be8dee46f7a1be10df28d5a03570357c0d6006b803608363c0da806e906eb81c641aee0dce0378038181c2e0d7e0385012110aca0556029a813c8220888be043f8236911b68936442d82f3c21980566043f819650c0c84e805ef017d91dbc887e4527013b015b60aee4457218600b100b0642ce0221919ae866c43310331c0d22069402b2056c846fa23dc09e408df43172159810fe116f46f7237bd0df286fa46ad01ab80d6006b2035c0373c0dd20dd706ef01bc81adc06c606d3036d81b9c06f007030385c0e1406e502b2815580b4a117f085021531091a048a0657814d010f6057905e782adc856c237d0c5c856602470293c122c052902fb01819179e0bfa032a01860156e0586057f058a82d28b5f8317231fd1c4c871646ad01ac81bdc06c405afa16c122c48b3e0ef308df42d3048483172456018fe8e2646ad036688acc24bc808c13c8265444e9090a114b437ca1be90d6006b2038501b9409e4062e4607243bc882c237d0c5c8b5f42d8216840cb00cae048b81238227c054c4607243483724275c13be04f1088f8ede846fa44cc16be85a80894a121109e2438e11be8dee46ad01b040908853502791100866ba13890cc41a1211be862e42b3016a0195c04844360a35680e040e0f220d08de4317232b8169c0eef457b8443411b4846e44578216c110c8cd74331019d419ec08f6424e109582b301af91afc86ae06af838180e1205f60c090caf0a9908df447b842dc21942d7e0c5c887f06f721be51ab406b0035c0363c1c4c070a063fa30390b500bfb05fd021f8117c24da11be85660247014a40b608def437ca1ab80d600e060385017d8607c18b90d8286c446ad01ac81bdc0e0f038b02d7d206a303a09e242be0c5c8c960325016c12010303e192c16c20d601c2a198e1a260cc406800342026684df42fec17f421fa0c5c8566043f837b91bde86f9437d235680d5c06b00359038981adc0da6070301c280dca0c7f421d10a0846fa18b90b50049a063fa15311c4c8d5a0dc505f4136f0c37194f062e42b3021fc0a04091e430c021d90b0c04f1057f015310cac162a0cca336a0c5c856602a6226d8195e05f60c0d06b01aff06f816bf0484459f8169463fc2978493412111abe361a131c908e098d0c7f432c054c82002255c0974205a0a1213d6133c26da0c5c8dc7038a01531192c31fe0b648dee437ca35680d600df60385017150b64862e45ed02f6c3034383d1ab41b060d828d5a1bdd08df431721478147c15320f4285fe1f7f0cda43328d1f846fa18b91b0c0dc7038a0121118fe8529029a054c8200a357882b410011ffc078107d38816882d241011abe357a080284f208202357c1afc06ce0828a10c4086420be0802846e446da4041132e8420042b882f820023ae81d8c205a18b68af7056b22b5d15bc864402d10c6e846fa18b91b0c06f8038481c5009088b5f42d823039167e0cae18ff08df4813062e833aa198819ae057c110d08df42d9218b9146c0f7b03e081f180b8a8df6481006fc846fa18b90d588d5e46ad0357c1bdc0d86038a02d7d0b608b4e05a7831fd167e121208008fff077d03e7c40b4245c24241460266423791ffc0f8703f608f68330030390b60870a435806f98200223790cc20675040b23dbc1f3423da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20273 24368 == pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| neg 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| neg 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20273 24368 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| neg 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107)) (b6 : f 6 = false) (b7 : f 7 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b51 : f 51 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 14, 17, 65, 73, 77, 84, 86, 103, 169, 193, 200, 215] := by
    by_contra hno
    have : (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| neg 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 103/2=51 by decide, show 103%2=1 by decide] at ek; simp [b51] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b51 : CertH5.Sinz.extAssign p w 51 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (50, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 50 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b6 b7 b8 b32 b36 b38 b42 b43 b51 b84 b96 b100 b107
