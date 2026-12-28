import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9866109059)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 1138699)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008879808643) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 84023517438318590189256710)))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 1253401) (leaf 48929945329673))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 14698373275))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 122606218076303)))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 56628003266567)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 59926403964965) (leaf 33538124849165)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 135801968418967)))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 1531963)))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 48933166964805)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625468997) (leaf 51132458639373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 121510062301325) (leaf 139034586759936223286427788)))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)) (.fork (leaf 131405666967751) (leaf 131405532717199))) (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (leaf 64327672045637))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631447)) (.fork (leaf 135804116164807) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 103972048106303450790821912)))))) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (leaf 119311307448473))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))) (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856913457))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (leaf 68727329300565))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 69826975162423) (leaf 113038991888536552793096246))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 16980598971) (leaf 17114816699))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4227385))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (leaf 4243805))) (.fork (.fork (leaf 4292957) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4276585) (leaf 4227437))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4309357) (.fork (leaf 4211055) (leaf 4260207)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (leaf 4260223))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (leaf 4440485))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4440533) (leaf 4407767))) (.fork (.fork (leaf 4473303) (leaf 4440541)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (leaf 4456937))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4555241) (.fork (leaf 4440557) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4473335) (leaf 4407803))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4407807) (leaf 1138707)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 1531915)) (.fork (leaf 1138747) (leaf 1532043))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (leaf 1794187))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (.fork (leaf 11275493416) (leaf 1531923)) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (.fork (leaf 548883) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1990803)) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 10201292824) (leaf 14698086424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 745507) (leaf 1794083))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 11275231272)) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 11677687854) (leaf 136351119769646)) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13691740236))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1990851)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 14698512460)) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b05bd888247a513ca98625822aa59531f6706424d2a67d8228489254c31ec12f628a985c58292c16f60e8704838c2226e530b09049449ca62f920c1906c14aca618020a1105f087e027a531783073d825ec18960a4b06758241c645121298bc182f2c3f960c4b04a5833ac1a0e32298702824143fa617d30fd1890a618460d429c14c2ef419fa0b829814c23f440530a0306794ff263f9639c897e4c20041a520b7b0fbd833ec17160c4b04a58272c13560e4b1ce4c7ec410e21f9106288bfc27d9308010bc18362c16f60e8718448381c18960ceb04828381417b217d904c08c32612f20d429064c31ec12f60b8b052582dec1d0e090711048c22246930bbd05c14f5261ba20a65056283b141a6a0bb894a4c340c11313149845888526155a179c9f24c27f419e52e49869482ca42eea0831055882c9412d20bb506b4836a268930b290bcc8216412d12849860088d0448421f809fc4c2714161a0ac49bc4c24e4150927898fe985f4c19260e9311c4c5e0c10e60a530729896261a860cf30fbd8c62618960d8690c4c2bf417053e89869485dd415320e9906d44ea261b522a898555826ac17560b8b06258252c180e1f7b0bc38c2262f0608730fe985f4c19260e931d84c350c56130c5306794cc2612320e029184c2e2c3ed609049684c2284448135098bba85f541bb2210904064c42617d209689084c216c14b60b8b062582dec19d6220906024c8263f7a0b829104c5e0c13c627b09604c7e2c1c753409863d829ec17161f8b0fed838ec13da0d1c97f8c36a41862098093f8c8cc416f53bf1859a82fa257e30de9061e4cfc6105a17c091f8c241c1496097a96f8c312c1cf535f1860282884120939f1845a83b1253e30e6505424c7c618021f8304418b5c4124e0d2706a383d1c128e0b5706e38305c14ae0d570fc08370c1e460b23069183b7c111235810be085f9411a20f350401824f25ae30c010714824a442e21f81044483b7a42e30b2904638331c154e0bdf076f83924161209689138c300471020b289638c362c13013471871482e84124e0d4705e34c1c619f6207184a58392a7f630b0904448c2026f63261104b449ec617c60d429dd8c32243f012bb18594838a412520e490684825a26b6309270714496c655a208ea9cd8c252412d129b185c58301a636308dd10d8c374416e13eb187ae8bac61d620d709b58c20042eea099904068216c14b60b8b06258362c19d60e051458c318416c209809058c264c75a22a409798c7e0c19a60dc307098acc616ae0d47056b48cc617160c7a9e98c3ce41672353186e182be43f013931872d87f4c149609069098c7e047c6308d104b44b8c616f6177b1318c2e2c3f160c7b0bdd888c61c060d829e18c29841ec209809a18c241c4863080d05258396a5063096906588944240630a3907b24ff465e0208d697e8ccb442f7537d18fc18370c58a233d095e8c351c184d33d1859487e0c1b86375107ab8235c1e620f470663831c43fce0aa7076883d1462213ad191888351255a31f8b0ff54cb463f16177a9168c331c11ad3cd185948309c144e0d4707a38229c17ce0969045a823125ea30b03044c4dd4618021f83049c834e466a31f8106e18f5461d8e09c7066b4d54618020b29078282d9c3ece0d4706638251c178e08a70bf38389c6f221f8107988914258a30c2706a382d5a48a30c7106b88ae441da20969052482a7417413791866883ac418e13b91845a8371257230b290638832941da2097504b44d6461c4e0b7092c8c350c73230b8b05bd4a6461b160b8b05a548646148a0e4504c982d426d232e11060082ca416ce1f6704738351c198e0ac704a38229c1c4e0f270fc0838a4125209c1168849c4616ce0c849d88c351c16cd2b11872287f4c46231feb1e88c7e2c140d2d1186848e3826a230e6306e149446165208a70bf38c44612d2097507924f8461a8e17e69708c2d9c5882261186a38229a74230e291508c292412d1321186c98274a44230af906e14f0463f060c1304098370a482308010bc182db41ada3be10bd182604199a0d4293f0c2d7465013be18bc18362c1c960b8b04a583b6c180e0cfb06b685f4c3fa617a304118350a5dc326e10be94db86180e17d29370c5e0c16da0d6d046685e8c1a853ce185e18350a59c3177906424d386184e24e186a38251a71c30969058c831c261c30d290439835f416fa09829bb0c20042eea17830488834445c020da51b108e68413020d8b0bc58212c1c960b8b0fc58312c12960a6b0fb583b6c180e0cdb04d5833ec42422521072e85f8c2fa61fd315d08210c10460f2d11204ae862eea178306a187e8c140a0e050bca838e2734308010bc1824441a222e011b10826041b16084b072582e2c1896094b06ad83b6c180e09ab067d884841cba17e30be987f4c54820c9312908350c2f46224106b6836f41b9925218694821cc3ee608f306d4484861a520d7f061f836a26c4308010bc185e343f1a17df075f8d0044482342185c583b6a48430c0119e0824a4164e0f27066382b1c1c4e089705b8837041dd933c186008270417822dc185b88fd041dd925c1859482dc41ae209d10598825a27d830c011260838a4164e0f27066382b1c1c4e089706b88268415d924c1860083a841b4230c186b882bb47e830e2717a0c331c1e2d374186008309c124e0d710750838a24683094704638351c198e0c27049382a9c62830e29049482ca416e20d7104f482c6412d12a41852e8264c3fa52241872e85f8c12d92c41860082ca43ece08e7066382b1c1c4e0f270714824a41d420a490638827a412d12381878283c9c158e08e69ac0c2b441112092914c0c7e0c124e0d2706a383d1c16ae0dc706e1838b42f813281860082ca41ae20b71045882ac471030ad104e88c2063f02096904638bc06198e0aa69b80c7e0c184e0e2706a38331c16ae1f67054283c1416c60c1306e14a40618020b29054883a4418e12e018400834a417de1fef070f826041b52084b1600c312c135534018400834a41b160aab04c082efc1b51) (ReplayFast.packedGroup 6 0xa1c9c8ac21cc16f61f7b05c58312c10b60c0706c38ee14542b3d990fe94c8563ff608eb05038de92582b0801061583c6c5749381586948b194602b091906c1480562eea1f6b042d83bec180e0905040687f4c108a0d929ef2c3004165209290714832241e12094905a48c2027dcb0c01059482d5c11ae0cd706a38331c138e0927055383b1c12520e2904a482d2456ca09689fb2c2f3448d12f658524826c41131276586008fec416512b65868487e0266cb0aab131883aaa7acb0b2906138389c1a8e0cc7045382c9c6e5209689f32c21e413012e658690826026ccb0bbb043d82e2c14961f6b06038201c6f492c65863d839ec12f60b8b06258292c2ff60ceb04838de961c0a17d306128254a574b08e506728230414113da587708300416521fe10fc08251c118e0d4706638369c154e096907848fc92554b0e6112424ca966c4a0b6c9152c200415820e389652c7e2c2f1534a585c58929617760e029c52c7e2c2f760e029852c20041c820a389f92c3b4417d12f258400838141c820c049d92c3854122a0a790fc448c9618b60e5b1692c7e2c149609fb04838364c3fa53125857482032424b0edb063d829b46c4b17ed05c149896164209809d12c312413912a25844c8c89611921f809112c2e843f013c259af882002584b0f4d04c04d09616921f809212c9fe42f0538258ff083b843f01302596f8822aa404b0dc90fe482e54189137c58408827843f013bc584b48b41413e533c58600830441bc21f8096e2c5dd4172a39c492e2c376c14d939c58400834a42eea178306ac83d64155e0a6f06d4826d42f120a149162cee14441239309662c30043f061fa50542832143ef2177911ac4fd16114e096897a2c7df4469137458600838442fc21f8095a2c81a4165133458428821c2468b0bd90fec824d25a8b0a79043c821d24a8b2a45068e4e51659c22f5894a2cb6642ee9314584da82032428b3d690fd84f91653520c169722c331c1c4d3645864b8271c19cd3a45866e820f2548b2c0905034c91610e60c07050382e2c3f160e8704238282c19e53045858a83152408b0e3306a14fe16100217830bc68213414393b85869485dd410e608d5066a820325b0b0801050e83d041a393985871b827ca530b080106948224419220d1c9742c35441a393685872b83af24d0b0cb106384ea161a52095105b4880c2450b080104828301414422485847082602710b34e904828a864107209349f82cd3a412092f05860082ca415e20ef105148203a660b0e5104a248c16131609f29e82c2c4410dd2d05869b8271c134d250587138a3e4198e1f7916544841668920ed106384b8162fd209689b02c3d1c3f4e08989d02c31ec580a0b829902c88241e3d22059cf48d3a475512c058bc1821cc1df60c0705e985f0c67f120058fc18370c4db224f905ab49fe61bc60ee306a14afe61e8e179699fcc7fcc1b2523f991048c1c47ad12df9993c82d9a6bf30e27147c8e764198e0af91654487e63f0608a705538aee41a8e0cc705b38235c150a0c85069c8884269f30dd112ac493e61a8e177913884a3e63f060c2707138351c198e0b570fb38b5e41b852b7986a38331c114e0e2717dc4b5e61a720a849abcc2aec18f636789cbcc281c120e1f8b052583aec12f6367986fe8260a4cf30c07185c82e2c5331327986a38285a44f30be9069383d1c174d34798594837441da20cff071f825a240f3344918d84fee611ba0b7097dcc25fc16fe0a3f1ddccd1244fc12bb986008229c154e0d47066382d9c118e33589cdcc21cc180e30b905c582bf41d0e0cf29b5ccfa241b0526b98449898e275731775043983a943fea0d8307858254c19e61ffb0fc58261a61730c07048382e2c14960aab04bd8fa2417052b39877e89da266730afd054982e0c47e209d29a9cc2ca418e60eb107ae82dc41e1a08c506ea82e126c730eb1052f498e61bc61fd29d1cc5dd43fea3e89161c85f4a78730b8b05954b0e653620aaa9a1cc8cc41b0524398768825a27073097f07ae85e72607308010bc18301c1c0e0b8b06258362c16f60ddb04c08350c14c20ee30596835b273b30c0106138389c1a8e0cc704a387d9c66b126d98fc18dd441b860a851d8882d5a79b3087304f58306c1d0e0e8506798394c1c4920d984f682e2c3fb52f598542832143ef237509dacc2c44137d2b598588823fa66b337890fc048d663f0208b906e14b5661622098e9aacc30b43f0125599a24831c272b30b11048882f3a62b30b55052a8333a7cb30d29043982bf41dfa32e89d2cc5de43f012a5987a382f9a64b30ec506068229278b309a305454b1661002178307718378c1a860b7b067d82e2c129609cb072585ec43f620c4111ccc218413013d998549833ca5b330a3507224d6661a520b830fb487f2253330d29043982aac1d0e3e4906d44da6619a60d17056b8cea2553339b107144ca66179a0eec914cc2f343ed93c99860082ca41a2e089706a382b1c128e08a707938e8443f01371986c58212c1c960b8b06258252c180e0d87067d8c2224a330eed04948a466112e3119856383c9a4233318904254f866177a382905c1823f47433276906c14a8662eea17830439821547d920b8b0fb58216c180e0905070287f4c2fa60c230fd183a4c108a0d43040687dec111623a89af4c345c49c21f809cf4c2ef462d129e986008345c1e2e0d4706638251c114e0e2712e087e0265d30da9067982eac129617869a74ca2c4100124e986d48e3a658021f7a9474c294c1ca60d430789833ca5ed31fe506b24dda614fa092893b4c34a410e60aab0743880a41b513d69840087e8412c2098092b4ca8443f01396985cb8a5a64c22344898b4c34a410e60d8b042582e2c18960c7b04d58361c70520b8306c18d1a660520da89234c2ca41cfa1f6d17d4881a617321f9904b44bea618020e2904948368477612ba984458203267530e13077648ea618960d8706794b6a611fa35a98785833ca4b530da905f887f2253530f4706934c6a610020bbd0fe485f243fe20b8904c04eaa618f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b062587dac1ab60edb06038212c3ef622850fe98850e18460d430fd185e8c5e4a0dcd05364a90e15820b6c9921c7dac1df60c070fe985f4c3fe60d9307858308c19e6211911424be0e2fc608fe9bc1c200418f63aa905c58aa0a67071fe1063848e0e3f06258306394b60e2eea0d9505ef4960e10660a33071e4a60e7a0608a698c1cf79452321f6c9f41c30041ba20d1114ee88d0477612a8387308b1c265070c7b19818eaa279070a5f0bd28367a69070f0b04a94920e1bfa0b8b055d4a20e1396399110944820e1df60d929f81c2d741ba209709b81c7f846f212703863d82e0a76070b8b0fb58381266070b8b06c58f5a27a070d4706f34b40e12ce17e705fc8329272071783061183c4c120a30d51701c2e2c3ed53603840085e0c10e61ff31c018256416de090506798d9543ed53803843989ff41c0a1f6b05c583a1c2ffe0cf293fec5e0c3f460c2516fe8241441fa1f6a96fec5e0c184617ff1a7e4e7f610020aab0755826ac17161f8b062582cac1256179b04258b514130208c11b6e4d3f62f06258904394e3f618961f7a947ec5f24604a0d82907ec2e2c2ff6095297bec20042f060c0705038381c120e0b8b0fc58312c14960d8b071582aac1ad609eb070d82e6c16f60e87061587eac1cd60f1b05ad83aec1e0e08ab06758376c1976097b04828381461c209591d6e82fdc497a3d5d1a1e85ffc10020d290bc1821cc19e6299904fe823f41232081906c18fcf4139208c11e5ec2424130208391864492f6159223dd0bff8293c417b343d1f9ec20042eea17830439833cc7d92299904fe85fcc11fa1ff305da826d41aca2c15151e8210c12460b790450825b451d92a3d8bc18350c454a0a6304b687ef2687b080106948260c12320da916a28260411820b41077449f76100208710fd882d045cc923dd86948360c170609190bff8293c533129dd846e8344412520b71176ecb914164d36dd84e48305418913add8bba821cc1ae60a73064587ed42f6a0db504c18360c40ba3d5d05fb8bd762f060985172e8350c14c60979138e8a5727abb0801069487dc411e209c90ffb4a5761a520da91f0e87da474492e5d8400834a42f060843049182de41e0208a10590836a444820cfd0fb4827243f79205d8400834a42f060ac912ce8350c16f20923058083c04114222411276496762f0608430531825e417ee389c9f4ec300446820d7106138389c1a8e0cc7045382c9c593b0e2915d8835243f01389d8694826144e3a3e1d04548fbd43efa1fbc938ec20041a520dbd04b6824cc1582098106e687dc419e21fed1058833941c713e1d9276834a25c3b0801069485dd42f0608731836833543eea256d1bb68301c1c0e0907132682e2c18960a4b05218362c15560b9b06758376c1976097b04828381461c20c23061c8248c1c460981043c829e41142224114768322c3f6a098306c1893b61b520cfd0fde4a3b661aa3245043a823f43f7a38149bb6c34a410e61fd30be98222c58ca3665190a8c38458d9256d8400834a42f0608730bc687e34177e23b50fe985f4c11162c651b328c85458db1f8b04c3833cc3fe6330904c14c1b6100217750bc1821cc596a0b730bb9829cc651a38ad15208264c180e0a0707038241c17161f8b06258292c1c760ceb072d82414101a09590fc28fb242f1a084d048e4e2b610021783151682e342f1a1f8d04bb87f7c2f7e0e9f11da821cc2fa60f0b115a834a42eea09ab052d839ec101a098305ea85df41dfa36cc9516c34a42eea178304398a1344c9a17d307858ab34120a1f6b067582e2c18960aab05bd8296c1cf60d4304068260c1d6e0eaf05d7839bc1a5e0bd5057485df46d9b0da90bf4831647b492acd8400834a42eea178304ac8eaa41a86098305bd85dec3ef60cfb077e82e2c3f160c4b04a587dac1336085b0635826ac1c960e050406836a4468a0981069082c841a31264d840085e0c180e0e0705c58312c16f60ceb06a1825641209284d869485dd42f0608930fe98301c140e0e07048382e2c3f160c4b052587f6c1b360e3b06758396c13da090504068248c1072091d0474824d2651b0801069485dd42f062fb5167a8290c7552300d06038281c1c0e090705c587e2c18960a4b06c5824ec7d920d9b059d833ac1bb60cbb072d824141c0a080d061c8248c10720e2304c0824d411420ae90bb48890467aa0b829806c34a42eea1783043987f4c2fa60c23078582414130608eb067587e2c18960ebb052d8203415d23ef5856e837f25deb0b2906148249c1a4e0d4707a38229c174e3108967ac20041a5217750bc1821cc5aaa201504ac835641eb2088105c58241415960e2b0555821ac193608eb067587e2c189609fb05e58296c1c0e080d0fe985f4c1b260d0b07858394c188a0c35070a821c41b5209310424834625f6b08010bc185e343f1a0c431eda88ed6456a0e069edac7f4c636a090507758252c2fb62f9498dac5dd4656a080d04228364c13f61f8b04ed8be52656b0a5b115ac312c1bb62f94965ac20042f060873132a8a7541ce6097311ea8312c10960a2b06758376c1a760f3b065d87dec120a0e05072c8f8d42f1a1f8d17ca4f8d6100217750bc1821cc1a860f13061c8248c10720e230fe982604120e08a10525889041cb6080d0605838d461720c0919eace9143f7923d58bba821cc14b60e0704068202c3fa529d58bc1821cc4aaa3ad50557829bc14863e549d6ac5e0c755230e116aa8c35417161f6b06038241418461fd2986ac5e0c10e60b7b0743833cc770a22c5052d8308c18963d558675824125aab178312c8880524aab1783043985f7c177e0c431f2ac33cc402a365585c583a1a4cab08010bc1821cc472a3a950bc687e342fbe0bbf13ca833cc1d0e0b8b076d8be5644820d11075f49e5615260afd0fe98a9147f092395840085e0c10e609590557829bc120a1f6b067582e2c18960e8707038a852752b178304398eaa461c2391506a18224c3fa622c506038281c1c0e0b8b0fc58312c3fb60e87071d833ac13da0cf3048282bf41246) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8730679834a42eea0873044583c2c101a357911ddc2ba413053dbb86448a6025b770c0105948251c114e17a70fc08bd9412d13ebb84a48dec25d770c07070382e2c18960d8b065d8da8c3f793cbb846f82a24125134bb84938ade4164d38bb840085e0c10e62f1b1e1d85e343f1a17df062183afc44820edb04ed8376c17161f8b062582aac177609fb073d8381c7d121fd306c98a8ee14e61ff3146588f527877178304398eaa459b61fd30be98e76c10863e6b0fd182e2c1c0a0aab05dd823ac3f1609fb06c9825cc7d12261a9cedc5e0c68d634f30611824143ed608eb05c587e2c15560ebb1af5832fc7d112cdb8bba8301c1c0e090705c58312c14960d8b0555833ac1bb60e5b04828381452b60a99074c884846a1627eb13264a56e10023b85102d8f06c4c9a086f041c830e414ca0c59046f826041aaa0879053c8277c6c720b5d1f4e4816e1002178305518298c12f20e79063c826043fb20ac111208f20c10de09df046f831641ba20e550544824a4124e0d2706a383d1c16ae0be718654b26e100217830bd08bc6c69d609af0bd78cc6c10dd2f1b840085e0c161e0c8f04c78cc6e75523c1b04218a9ac7cd60b8b06c582eec4c360e070625833ac1bb62a0a930dc5e0c10e61fd30be98f5ac75153c1b8bc18d1ac69e63ca313f587f4c6bd60c231f44824145c060aaa93f5c301c1c0e0b8b06258362c19d60ddb11f94d7ae1a5217750bc1821cc3fa617d306118e40c120a0f0b0445833ac13060c4b06fe8296c624934eb840085e0c46d6178d0fc685f7c1c860ebf112083b6c17160aab1f448b87246d73aa918354f5ae3fe60c530fd18260c1c0a0ceb06258d74c47a93e6b8bc187dac180e266b870287e8c2fa52a6b8bc18fa2474720aab0fd18ec0a68d717750439829cc12e63aaa9835c30042eea08730532837441dc21fe10fc08251c118e0ec706a38331c138e0a6706f383b9c19ae2a4b0539825cc5b963aab9f1587f4c180e0a07070382e2c3f160c4b06c582aac1ad60e1b05cd824ec16f60e87061587eac1cd60b3b06758376c19763e890482838147c6a1f75105e4f8ae2eea1783043983c4c10161ff306a182dec2ef61f7b067d82e2c3f160c4b04a585eac3ed6085b0bcd826ac1c96090507028fa247b97343d04064b72e2eea1783043982a8c61961fd30be98202c3fe61fa3070287dac19d60b8b062582aac17760a5b1f4482034519735d304c14c32e100217830fc18301c1c0e0b8b06258362c19d60ddb04828381413b20a6304bc826043fb20ac111208237c1a6a0dc305c983712549708010bc18e22c4b160c07070382e2c18960d8b06758376c120a0e0516c58d3cc14c6097904c082b04448208fe96c5c5e0c10862e1c92c5c5e0c10e61fd30be98ea2c108639030bb98222c65193a8b843988c9469e60d931dc28314c1df6365506794e22e2eea1783054c83a64681634f31a8587f4c2fa60d930fd1827ec1c0a1f8b04754d42e1002178306038381c17160c4b06c582aac19d60ddb10908a82e450a0e050531825e45d4622409a05c5e0c10860bc316f98301c1c0e0b8b06258362c15560ceb06ed8848447e722851fb9838125be70d290bc1821cc3fa617d305898308c7a92090505c287dac178a0b8b055585fec1b52177304a94d3ce2f060d43132682dec3fa60b8b10414fdce10021783061c8248c5a12098095b9c331c1c4e27e091b9c34a43f06087315d9835f416fa096f05df839cc15063aa9186188ecc2f420d7f05e18299418b208dd18d882f34184e0e2706a38331c16ae0f1706e183bb41ac61f6c95d9cd68c14fe25b291d9c29ec5a4a097a96d9c7e2c13f60d9292d9c21cc59a60a7304b98974c4d6608ff05e6882ca4d670d290bba821cc3fe60c0b0fe98241c4cf20a4b072d825ec602a080c9059c20042eea1783043982e0c61720c7b073d835ec75521fd30be982e2c1896094b0bd08202c1e26085306c582dec19d6095b04068350c156a0aa30fd18294c5e4a09810fe0833bc1c9e0d5f0532831646362319307588309c1caa0d4716814d74e66120d2892e9c5dd410e60a9918e9cfa244cf20aab075587f4c17161f8b0ff9831ec2f760e0305414b34e2eea087314718d54c1d323a391f4482aac17560b8b04a582aec18f6178706fe833cc5aa70f0b05414d54e1a5217750bc1821cc4d260b8b0fb58216c15760c7b077d8301c17060d830fe985f4c1bfa0d93078582ba410860c23067982034180a0987061287e2c3ff6095291c9c299418b20dd1046e8c6c473270c9d15fc8289a63270a65062c823747d0609ad18c149a4e1a521775043982b2c1c560aab0435835ac1c360c9b05bd83a1c19e6211318118360c14f6097b06bd87e2c1496094b075d8241c12b60dfd0be982ba4575121138400834a42eea1783043982e0c61720a7b073d835ec755232830fe985f4c3f160c4b04a583c2c1a16088b07298314c1e360d9b07a5833ac12b60d4304068308c3f863c25060282b8412620b7905208f38c1e521fd504b28ec9279c70d2906d4824d41a32081505724a38e1a52177504398235419aa0b0f04d7832a4187e0bcd1f318203418b6095b0fc58252c1d760d7b06fe82e0a7cc71f83064c829941ba20d11046e8c6c4184e0a2707138351c1e8e0cc704a38229c17ce0b27078b891a41dda1f6d06868358c5e623da385c983c8c1b8935a396e18c30c66460cbf1fa14c68e15120929176e89f825d470ac104c04da8e554a08009351c5e0c19d60f5b06ed8850c45093ca38bc182aec1d760dbb05c587e2c14960d8b04758281c17f622850fe98308c1b2533238694821cc17060d831711832a412e63b8506fe8316c3f160eba9711c34a42eea087311e182e2c1d0e3023053987fcc181629990fe98246468613023869485dd410e60cf313b483c2c19160ae91a1885f4a478717831921821ca5b8708010bc1821cc2f1a1f8d0bef8310c14da0edb04ed8376c17161f8b062582aac13f60e7b07038fa243fa633f905c14c30e755208e11bc14fd0e2f063e891d1c82aac1356) (ReplayFast.packedGroup 6 0xc7b04d58dae265df178307518f16279df08010bc18256416b2090110c84a3be19120f091e4c483be1d260a0a9fb7c20041a521783054083a043ee208f106a182f2478720b7a9ab7c3a4c5289256f9afc8c6c272df0c2707138351c198e094705ab87d9c5989266f86c38dc3a74df0873053982a4c73721fd29e37c31f4179d2c6f847f829f4145d246f843e823fa70df0c07048382e2c1496097b1f0c4bebe2f06087316478360c7c320b8b076d8301c16da0d6d0be9823342f460f0b1a7e486be170630b9063d829ec1cf61fd30be982e2c3f160c4b049d82dec1d0e0b5b059d8376c19ba08010bc1821cc4dc2202f06a18314c19e60a9305f9837742fba0cc107664a4be10020d290bc882da41302092106e4498be1a5208730785838641c05222f85c583b6c180e0d6d05b685f4c2f4608cd1c7b480be2f0608230fe1837726f9f08010694821cc659e0a730ff9827f43fa60a070703899e43f160c4b060c830ac11560ddb06e482db4198209089967c20041a52334f06038381c17160c4b071589da411560ddb079487da41ada0dc9079083122669f0d29043985f4c5dee0f0b067983a1c130e0b8b0fc582aec2f760dfd07948380a749f09f306e188b44126d224f85b68208c3fa52c4f87438c08a689f17a306b64913e2eea087307438f3642f6a0cf29fc7c30f4179a0d8e9bc7c34a410e60ce9060e887da671f0873053989aca7b1f0d2918d4896a26b1f0d29043982e0c1b0608fd067e89da4171609cb060387ec42fa60e1907858cd941b512c8f863d839ec12f60b8b06258292c16f60ddb04838bb826e1f087305c18b6a41b052b0f86038241c61720b8b0525823f419fa390f84bd8e862521f080106948bf24481e308907438361c2f0e0b8b06258252c1396084b05d58e722481f080106948301c1a0e0b8b04a58362c15563fc893fbcd0841ad93bf78bc1821cc3fa617d3062985e8c19e60d6d0ff98376c5be20b8290fbc7fcc1bf93ef786b088e625def1783043987f4c2fa626b905498e3dc18a617a306798d954424938f78bc1821cc1a8634fd05bd83c2c6871377785c2823124eef1ff9144b4edde7c8a0de495bbc21cc65063457144182e2c574e08711f3587f4c2fa6089305498307469fa0f0b04c14e9de155a08b118604c9de7e820d70913bc224c15263b08963bc20042f060c07070382e2c18960d8b05bd833ac1bb636a3070289fac1a8609790531826041e9a224092dbc5eb464ae0b910400834a42f060a65068883d741da231d7171b87f4c180e0a07070382e2c3f160c4b06c582aac13d60c1b0fed82dec1c760ceb0742827b4123a0d1d077e836a446ae0d43049182b347c6f3c2504c04b8de2f060893196b83a1c130e0d8705c382e2c3f160c4b052587dac1ab60a3b06038286c3ef60beb061d85f4c1a860e8504f687e8c18a6235717928f964139a0e1c98ebc2ca41bce0be706a383d1c114e0a271d4b4ab5e4a8a1fd2996bc21cc18e60b1305498331419e60d0d065a8242c13e60e37069b8351c138e0c2704938269c62812357859485dd42fd2096904538351c184e0d71041883ac41e5e0a5305da8349274af1fd315228247264af0cd30532834441eba37969a2bc20041a520d8b05558f5a451060871124b87ec26f2f0b71051383d1c17ce17d704628fe24196a1f929acbc2ca41dda2dc1068b83c5c1da20d4706638229c1c4e3a9784b48aa5e15620d70994bc20041a5223f910a2821c4492f334505288bfc2512f0bed063e8fb9c2fc60be304f18be0c179a0e4f1bf38a79c1a5217750bc1821cc135e17af04b78350c16f61f7b05c58312c10b608bb055d831ec13560d870fde82e0c1b0631e706fe8805e1b520c0b048c820326fcf178314f3826bc2f5e096f06a18e3a47d112de78bc183afc424238e906a14a79e630e2f8298f3cb01413fa307a9f73c8dcc1bfe337b05e6897ec7ece0c8f0bd78c61a79cf08b51673c3c2441cd34e78439833cc1b260e8705c583bea41cf17fd05f44fd9e18021f831833832647d120aab05c587dac18f60c070fe982c4c798e17a119338c61c11b20ad905328eb1a4ccf2dbb0681825a254cf0db1044c4c99e18020b29057883bc413e230a705328374453b93067860082ca4544e0af10778827c41a2229a695d3c301c1c0e0b8b06258362c19d6090513ee83812534f30a705148349c1e4e0f4705638295c112e0dd7071e82374794f1f83066987db41dda0d6306918384a614f1f83064682a341a1a0d5504148349c1e4e0f47056382f9c14ae0837044b830f41c7a0bfd06598348c11460b93077682c741b892a27946382e2c3ed60c7b060387f4c16263cc70bd08c71c630d202794c1837127f8f0c73071b82cdc460927c7860083c34131a2b45045382a9c1a8e0cc706f38231c6a0d29c793088ad12638f0c010fc18236415b20a65062c8eb1e1ba231b105628a964144d3cc78bc18f9ac120a346b06118d3ca518f0c010fc182aac1d0e3187046c8336415b20d29059485dd410e60a65062c837441a2231b118838309c144e0e271e688242c1a8e0f47066385fa416ea0cf30bf382f9c164e0da9071a82b14118a0b13068687f4c1c520907072482c6414960caf07928396c1e5e0eb504064c61e1a223e8690c3c8f54700d3e878fc18334c14ca0c5906e88237463620c2705138389c1a8e0f4706638251c114e0be7059383c5c13ae24690fb683bb41a1a0d631ed18384a5a0f08ad18c14d41e3f020bd106e24e41e115a0d5d0fb64c41e18e60a6518d88efec184e17931afd4e81e1a52177504838e5e414960e5b04bd88eec10193807869485dd414b609bb073d8203413060ae906fe4efee18e60a6518d888e4c184e0bfd1afdc351c730925fb869485e0c10e608d5056a82c3c135e17df0654825cc7cc63b85042d8316c464a0b8b0fc582dec458a1fc30532831641ba22c1507af82a241aaa29dc99bdcb26c71760a7f175d87f4c2fa608ff04708de0c6d460d8b0bc58212c17161f8b06258216c2f7609ab06c3832fc48f708731f448a8ec60f7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa726f059f86115a51e0a3f0c3c7c1cca0b111e0882f34adc173e1906c8ab5aa7c30c01053282dc41ae20cd136f0c2cc43f014de19a24825a415620970b2f0c5dd4118a3f8905ea82c4cc5421fd2b8f0d6684165151e1846e87db41a2e0f1706a38331c114e0e27103c55b8618020b57046b8335c1a8e0cc704e38309c1a2e0aa7076387db4689209ad05b89d38615a21f80aa70c2f3415fd64e1877e91684130664a107018ea54c2c20bbaa870d6d84165160e1869c824e46a617f6192379c582bec32b59078f5bd86115a4f61860082ca41eba4e2133d093182f6c30ad1191256d861a2e0f1706a38331c114e0e2721b0c25a468922a96aeb0dd88411ba0d17078b8351c198e08a707138d12416e20ad114f45c586ccc208fea8b0cd1247e05616185c58f9aa82c30b29045387e5c12d20d03055887e72acc3086504695998618020b29055f833bc1cfe0e4f0bfb82ffc1eba08ad33d08cf149c424c61868b83c5c1a8e0cc7045385e9c152e1f970713825a468920d03055882e741ae20a7106f68383415a22a24b3d0c2ca4128e0b4704638351c1e8e0cc7068b8215c154e09970bb6825a4179a0d030558837b4173945a1877e98684130559a1845387e5c12d20ab1068182e72c34308733b5087f4c2fa60a93078594082ed43080107038312c19d60e051f82839e414f2264d061c82602c543090717be890c2f9432fd13da05728618020b290578827c47f1d54a197be8e81ac9430801069485dd410e60c8b07859f48417160b2b053587dac10b60c07040685f4c2ed21fd5061a8882417c609c90bbd9e3043f160a01049583122fa430801069485dd41c560b7b110485f4c1c0e090706258292c11560ceb072d83814101a176904e482c8418914e2187ae8b47aec4308dd194c558861a2e0c9706a38271c128e0b57067395082e44370210bba548862f7635d2b110c2eecf6814221846e82f341ba20eed16e08a5a41a2d5421860087e0c1cca29f10642833e411f22358b810c21541e3d50218439833cc1d0e0d8705c58312c180e1f7b11048f9ac3fa639031a7e56f06440a3828b5e0c362c2f16084b072582e2c3f160c4b04a58216c18f60c070bdd826ac1b0e0cfb110494302d38317750439833cc1d0e0d8705c58312c3ed60b1b042d82c1c1096091b04068d3a41aca69410672820e4126552c186ed82db2c5830b29045385e9c11320968b660c2ca4114e0a1704b4829d4152944c19a528301af183080104c0838e416420804b860c27b41c3950c18fe985f4c48f67b41077e8260ade83087305c18360c13fa35a8b3a0c2ba457522998bda0c21cc1e160e02b5a0c34449683395905a75cd0610020d290bba821cc3eea0c0b0679837f414065a410ff49c504139179419f2f8be0cf081694184028bda41ec97141bf2082d942fe22e6504025f90610020909049a82804118209931982824c4104a0bd2ad20c20042eea087304068346418160b890bc4833cc13020eb311a282a2c100a238905bc5e10648fe343eac20c7fcc4ed16841a30092204fd020c7b053d839ec12f60b8b0fc58312c14960d8b046d82dec185608ab06ed85f2c3f62087124c097604155e2424aec0c20041a52177506d4894fc3fd228fd06e487e541a820908a4c0c20041a520ca9358082204525d7e818400834a41b060b833d40832a4d60208811fef5ea061a5208733e4082abc1352177312128e2942ef57c818694836a41c321fb104e58372c17960b8b0fc58312c1c565900a440c2aac1d560b8b0fc58272c15760c7b060385eec3f62087106c182e0c6f1e262f05e95ac061a520f2934808360c17060ce904388272c1b960bcb05c587e2c18960e2b05559640611b6227eb480c34a42eea0c7b073d825ec17160c4b0525838ac115617cb043882da4404946018400834a42eea1783173f825641ab20b59055782404110220ff063d829ec1cf6097b05c587e2c18960a4b071582aac193608db064383a1c148e0ccb0ff5822ac1bb617cb0fd8821c473fe0f2905f88809273ff0d290bba821cc1b522dc5070c828643fd20eb3147e83cb41dea0e6d05a683d446ade0e45067982b4c151520ff8694821cc1b0638291f0c82e2c13961fb1070c836a41d5633650fc583c2c19160ecb050d838941a612e7f8694821cc7fbe09a90bb98b8c44849227f861582d6c11560ddb145f491fe2ffe0bf704778defc11fd207f87418203418160dfc9bdfc39741bc60ee30bde8e0fc149e0cbf053f8d6fe484a0b7b0bbd87dec7dde0b8b0fc58312c10560b2b06ad83b6c18f6092b066d826ac1b0e0b83111f8a2fe10020d290bba894fc1e520efd0fb48d6641b920b950624828041e420dcd0736494fe10020d290bba836a4183217c906e487e5412120a01066083cb41cd9223f8694821cc705234689a1fc3c7c487f091105174e0fe177e0d7f187089fc448493fdf8400834a410e62c59121282dec2ef61f7b067d8bf2417161f8b06258252c13960abb063d83bec180e17bb0ffd826ac1c96087119af83ca41c320c3105188360c1306098106de8de3c668a0dfd05e9829cc12a5335f8694821cc1b520ce905288260c4c5e0e0305e9829cc1b253e5f8bba82a641d320999194f8967c58be082f04888347a58bf0d291fcf82fbc1c3e0db70707893a4753d3f9f93cf8ee7c12221ff693cfc2444116d3b9f94cf87dec189609ab048882b3c2f9e3e8892cfc38bc1222094e94cfc2004753e39591212834041902376104e74ea7e183e1fef12124ca7e17c609e30bf185dfc16ee1faf07478b79a513f37c506004c27e1aba331e904fc23f45f5d3f1f87588fc0a5e3f0d4704a38f47a4e3f17c91acc830641b51331f845682f342ed93d1f9c12830025a3f08ad05764d47e16aa0f1e928fc38a41252094905a489d92423f0e37049b834dc1a8e0cc704e38249c118e09a71e0fc300416520e2904948222416122568980fce5641a220c1e9ff7c300416521f830626829341aee0a8f04df836fc103e0ced0732823745b820d1704e88dec27ddf0b7b0fbd82e2c1896) (ReplayFast.packedGroup 6 0xa89059487e0c18e60f492314830a4124e0d4704538395c16ae0e3727249a1228c530c010fc182634568a08a7065382a9c1d4e0d4707a38331c158e092706f38385c118e08d704f3828a41b8617b3064a82a5413ca0aa1077c87e04170a0ec104625df2616520c73053a839d477897bc98bfb82ca43f067dc9076f87e7c1a6a0a892b645f7261dbe5dc98fcf834d4151268c8bae4c2afc1c9e17f7059487e0c145e0bdf076f87e7c1dfe0cef073f87ffc1a6a0a892f249a324ad937cc904b48ad141c92538906148351c1a4e0b5707a38305c89917cc98fc18229c154e0d4706638205c11ae44c98bf282ae42f660dc2b464c30043f067d4904868ad14114e0ca705538351c1e8e0cc7040b8385c118e08d70bf282ae419720dc30fc0835241bf20a94bea4c3d2418021f8306148249c1a4e0d4707a38251c16ae6cc1060b85f9415720cb906e1837e43f015e49845983cccb4914e498fc1831cc16ae0e3706e1836cc13e55a498fc1831cc1e9242490bd982ecc749d4249859487e0c18e6404906148249c1a8e08a7072b82d5c1c6e6849b660825a41b8609f33024c338ccd214049860082434568a08a706538351c1e8e0927070b828a4152a0c950550827944f8d538984938205c18520f1505f2576261bce0be706a383d1c114e0a2728b0516262f060d9306a18e6441df5498984bf8367c79060a5f04df82d741d620c591f818fa745e3e0c26b344c5e7ca9c23e86bd44cf844184d5a899d5482b742eea087333f88312c10960d2b0455825ac2ed60ceb044d83d6c1bb60cbb0fbd8221c120a0e052b0487f4c180e0a07048382e2c3f160a4b055582e6c1d0e3ec90fd58396cfc1209833e84829cc1c6a3dcabe84c5dd410e60cf30645820343faa590913f5936443f7959098bc18350c454a0a63073c825b4c9421fbcbf04c34a419060ae904fe83bf4a94156098400834a42f06087306118350c7cd61fa3063c825e41cf20b8b0be982604155609eb0fed8fb24140e0b410560823043f161fab071d827ecdfe21ff305748bd72dfe317750774838d4e1820d92b3f8c296c3f760e0706c385f4c3fa676f121f882e2ce3e143f18bc1821cc3ed63e6b04828308cd3e20a73044583c2c559a3a8ab4f8c21cc7c560cf2b8f8d87c4f6820982b0f8c34a42eea6741043957bc61a522769048c88f52ede31775043983a4c186a2ba9067956bc6100217833678825641ab20aaf053782814f9a27130b678df4c415920dff065f834a42eea5531063e83a542f2a0e4f16c183b7c19de0e7f0fff85fdc17fe0abf3b38886bcc5a208fd0fbe95f441dfe0d8313b482e2c18b20edb060385f4c6e1e0d870bc38312c12961f7b05d589b841b5208ff0bf4823741a223d6519408219414ca4670bb38c2a24f3625a71047f519c63f3e278906af569c61e925db115a2830a4124e0d2707938351c1e8e0ac704a382a5c3f2e0b57052b8225c1bae2b293bd882f34632608dd1e5387e7c127a24a90bbe82e0aef630c010fc1837b4115a0f5d27108c60c3f9a082d06e187e0487630e6318a45f6c62fa23ce6aed8c229c154e0d4706638249c118e2b2905145e6c616520f4935989ecc417160b7b33188381c120e30b906258292c1bb6097b06b68360c1a5a0c033458835a41dfa0eff05ae831641852092706a38229c2f4e416138f0825a41d3a58b1853a82262d1630d290639836a44ed217e906f983164f6a20c29108f8249c13e60d4705d98da12f6630c7b0603918c2d6630aab04d582e2c18960c070fbd998c2fa6317753568994c4aa6208550517554c681a25830b298c5dd410e609730bb982b3c10aa4a30b898c21cc3ed60ceb05c58312c1cf60e0705c18360cb0821fd2b318d68c48c630b8330188360ab4630c7b1b2a9c0c2946317831dc28216c14b60e5b05c58312c14960b7b186a833ac120e266b06a15e0c6f94226e0ac18ceaa417065fd106c15c0c62f0678d12168580c610e61fd30ff98cd3abfa3087319c794084cea22768abe8c20042eea17830439831ec14f60e7b04bd8eaa441920b8b0fc58312c1496179506ca88ecc1ad6093b0743830ac16760ceb04838210c19ba0cf30be987f4c1ca61fc306118208c140a1fdd05bc8280418116ad18bba85f3c61c208551d5458b4619fa21aea168cefdc1a857cd18fb5833ac17160c4b0743839ec1c0e6f410be95e3462f060e7b04bd8312c14960ddb04838893a81a308731d5482e0c1b0609fd162794084cea30b8b07858db82f6a33d1f07708251c4eca0d470493830a2c6a317750fba8bdf42fa636030fe953546100208ab067587f242f9209050702823044c494951869482cac18f62728b0a8cf79482a30f2705638225c9c416e5186b49fd829ca30aab05c587dac120a39fd07025e9467dca3c10ad28c30047a621f82a528c3d7469517251913889f8416ba3992a128c288413017c518400838841e596c518400825041b99745184b4838a412520a491dd85e146593a0c00ac28cfbdc1001685185b387d9c1a8e0cc704538389c77717f91863d839ec17160c4b06c582aac11563d8ea3c8cf0c410017b9184de8360ab72308010be482db41e422c24a9c8c2d5c11ae439186a38331c184e0aa71ddc53646fec20ae30bff91642cb2308dd364851646f52208febcc8c25d416ea08d3042e5264616ae08d7066b8351c198e09c7061382a9c1d8e3449144f89f82cd230b03075e51a46120609f2bd48c23bcde215a918fb5833ac17160c4b05dd839ec1c0e09832e48ded042fa56c9186008399416223c1105ab8235c19ae0d4706638271c184e0aa707638d12416e225c13a705bc4648de451105ff85fdc1c9e0f5d0594833bc1cfe1fff055f9c8841cca0b111e0882d5c11ae0d4706638309c154e4360a288c2ca419de0e7f0fff8393c2fee0bff055f930441dfe4211078f8399416223c1105ab8235c1a8e0cc7061382a9c12d2344907ae8aa5a84235bc135e08d3a4755264e0a608c2ca411ba47e12de09af0469d22a190fcf82f3414ca0dd133f08cf14128e08c706a38331c184e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff076f8393c2fee6584aac2c22c42f3965858fc183d2418b20a8906148249c1a4e0f2706a383d1c158e0947045382a5c3f2e0e5705ab838dc182e0917052b8225cb40a5c853502822cc1b5a0dc2ae42c31ccf10a17e5059a83cd4f20a0bb304f95e2163f060c7304ec94414f20a47050fcf82ae41972092d06e1824f41b5a1ffd234883af28e0b08012d548a90413262b1105028301c140e0b8b0fc58362c13d61feb04c282d1410f20e5104c05e4161a520b2904b4977242fd23a88a882c7e0c18e60bb30bd9827cc1b860ab9065187e7c127a5aa90ffe9c9a2b40b2b293bd85a81618e64205075e8240c1e6609f2a102c2ecc2f665168ae02c34a4aff25aa91544836a42fd20a2f055f85fdc1c9e0c5916c183bfc1dbe726907a482744166a0b090bfe8bbd2aff30d29397c836a4155609ab05d582e2c1896094b060387dec2f0e17d30fe98214c162646f905178300416520abf072796be41d2209910bdb87ddc10ee1fb7062c8299418ea56f99f8f9ea24114946f98bc18a3a410e55af985949d72417525cf8b97cc5fa4157e0e4f051785fdcb9f30e7f0fcf83164cef26b790ff083b847a3e0dd12f6c8251c1a8e0da71e73583e6179a3e86a07cc30043f060c4d052695de4133d777984c48efc2aef374b906df59de614ca5378a3bcc3bfc3f3e0a6531bc5ade61bbe0cdf07a49ed42a6f30eff31bcc2d74dab227e111a08389c7aca0cc705af82c9cf0a145798400834a42f063aa93df496da41b5217e90fcf946e48f7264b927dc977641306091911ea8312c10960a2b06758376c1a760f3b065d87dec120a0e051f1a8298c12f20c79073c8260415821fd911208237c179e177704c7828fc13be0d5524c453ee6a0420a0304c182b74967147b98bba85e0c10e653b91d4a829cc953153b9840085e0c10863e6b05c58362c3fb609ed229c85dd419065dd9281087ed4a47271b9862985f4aa3730c010fc19e764189a0a4d06bb82a3c107e5cb915bb9b8e4ebd20a6507ae8373c18be0c59068883ac464ee1f6cae5cc36fcc9720dcf3a5cc29941a2251e0b25cc20041a52178305de92ce413060a03060c82464a04266e9267488f54120a0e0504e48312c1182084b051587dec79794b398bba85e0c19065dd928108e5e43f6a17d30fe999ba475160c230482514e6130627692f7882a4c18962ad70675824141c0a0b4104bc82602dc7317750bc19e0e419065dd9281087ed4509a52390be98314cc53152398bc18301c1c0e264d05c58312c18a60a47067582a2c18c60e04bc1cc20041a520983050183064123250211d4a933a4152623d51f35827243fa60c4b05c58281c19d61fdb0fc58241413da0ccb04608354455ad5dd98bba821cc14e61ff3060598d4468621fd2bcecc2994c6320bed055f93b62e3b30eb90be05476617160c4b2f78507661a8e0c2704b857b6618023081059453b661c9e4558bb6cc30043f065a590556832b4c1b208591a2494384114e0aa707538351c198e0ac706138379c118e09e70fc083344105a0e7107768da641e463538b06cc300416520cd33f8c9b56412d20ed105b88309c144e0d4707a38251c1b8e1f81041683a246b2e17c1075c8384adab308a7274c8351c19a20c2705b851566165217f707ae822b4ebd25a5919e28251c118e0d4706638309c154e09691a2483b4412e20eb106af5696618021f8306699de6410b2344928708229c194e0aa7075387db415da0d4707a38331c158e1fcd041682b5c10ae08c706cb8384c3f020e6304589ba62ef337f1925cc87db41e2e50e1066383b446b214b99860082ca43f060cd30fe6820b49d320969076882dc4184e0e2706a38331c128e0a970fcb83c5c3f020aed04588384c1cc66e9986f685e729d330c01045382a9c1a8e0cc706138231cd5335ce906b852a663f6a0a03142698a661a862acd118482deab9330aa306e15b26618021f83065382a9c1e8e0cc70be38231c11ae48998fc08370c16920f3104fc82e82fe330b29056b8275c1a8e0cc704538389c8e330969076882dc2b6330c0104a38395c3f020b49055e58c661c9e1fff2e8c5f4661a123424ae8cc5fdc157e7518a68cc2ef4145d7519a50c87e0c1dfe0dd1211082f34a3c20d63179883c8c17264e1918d883c34404e3448a70cc2ca4184e0a2706a383d1c114e0be71dc8825a294330b2906088cf14128e08c706a38331c184e0da705338379c172e0aa707738d12412d23479045a83bfc179a08dd0bfe8327417d20b9304c48fc7c17720b8532f05efa610e65aa91f6482414171617d906038f9ac2fa61fd3152083a4c95d175e98bba82ed483d2502114268394c2fa60c07132682e2c18f2244ea0f4c21cc14e623d51d4a8312c18f20ceb070259ba63ed60ceb05c58312cbde22186a574cd3f411162d54a974c28b42f8162e986b882dc411a25ce9845887e02d9d30f5d0fb6533a62eea0b2b0795822ac19560b8b0fc58312c14960d8b05bd839ac1b360a5b070388f5415d6080d0be982414468a388515d056da615560bab05c58252c180e17870be990fc43fa55d698758825c2dad30a65076882312ead30d290bba83ca41ad25a89074a821542f2a0d952734545a63f060c7305ab838dc1b860b3304f9539a6b6525aa905ff833bc1c9e0a2f055f9c9a2d4d308bb2554832eae4d30b290bfb82f7c1dbe0e7f0fff9f2a415120c593d948249c1a4e0d4707a38251c178e08a70bd38395c16ae0e37059b8305c14ae3d1f04b4829d41c927da8bdd4c7e0cef620bcd3b108237463060d6304d68c7c2fb530c7324d485f94111a0f3504f982ecc16060ebd044c82674131549a9860087e0c13b20a050bdc9b3042f660dc30651826e41c7a1f81059e82cc417415aa98fb5833ac95530b8b062582dec1d0e0e0718445f2a616521f83063985fdc17be0edf073f822cc1e660a89062c9eca4124e0d4704538395c16ae0e372724825a41b8609f3072498124d9817b2987a4830a2b6530bff07278b60c19de0abf073f828bc3ffe7bc90bfb83b7c3f3e0f33069a9df241166) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6525da936d418021f83046c8336418de4c35044252ed618020b29054883a443eee08dd3b108fd041ce14db5860082ca4cc6a6f350bc082bc41de209f106c08363c179a7621068b82c5c1e2e0c9706a383d1c198e09c704b38395c16ae0a57041b8389c19ce5ca1071e82ff4916a1f8305468295412aa3eb1065982d0c114617f90442522d63f060a8506428228c1b8608e3065682af2de6b0c01369a836fcae6b0f5d359a8345c1e2e496528705acd618021f83077682bb4105a1fcd065682ab466a16d35860082ca43f0608dd2eb09d884149a094d068b83c5c1a8e0cc704538395c1c4e344906b88ffbcec6b0f19058c832f2cc6b1f8304e18313cbac20afeb51ac362c16f6723591049e752a46b1775042a97d94671e34e9183888822986b36453b105d0d61a521775042a8882417c609e305bd85dec3ef60cfb05c587e2c1896094b041582cac3ed617eb04cd8216c15760c070765831ac16d60a870723826ac1b0e0e4b0406836a469d27340aaeac5ef4bca965d5acea917561e3e79d59a749c112b3ab0b290fc1839941826081305ff8393c2fee1f9f067782afc3ffe0e7f06e19491416ae08d706a38331c1eba0c2705538d124552e4718ae6ad1e44f8896cd5a26a837f41b060ebb0fc5829ea89ab248313b45e35610420e30ac6ac34a42f060873079492d5417160c7b06038360c4f120e190501833cc69fa098706d187e2c14360b24a5aac5e0c10e60b7b07438291c4ed20d4306798360c65de24a8aaaac354c7f8d6555843982aac17560b8b04a58301c2f0e6a550679585561802094705e388892bcab76552c925b9561a520a032af25d956484a307123c8599561a5217750439827f4402d6a558bba83a941ca617d2a92ac34a42f06087306c585e2c10960b8b0fc58312c1db60c7b077d8301c19b609ab06c382e0c1b0609d30ff9833cc14060da9077e8364c108608233dcadf14414d95b9585ff93a52d72b338f162752e562eea65e5074a82fd41dea08550fca82e54a22a0b8306c19325415c617d306038381c17160c4b046d8376ce52a0bff254a83c7c9d2b08ff067782afc1c9e17f70fff839fccb220efea54ac2bf456717295840085e0c1ada54a53a4a8220412860f2ca64ac5fdca9297495ae8a92252a92b0bb12d8a823fca12a08ef053f9c252912b5095384ad64946f9d50959c378f8645e8a38290be982e2c119617eb076d8e814a94a3cef2c9256c562f5a0bff207252c56168e08c707a38331c3fce0ee721225745610021783248a8d63c910237cf04408290c12866b013e40524561dc60de32552544562f060c7b073d825ec17160c4b052582aac18360b7b06ed82bec120e17d305e982b8c2f865c150721952943fc55c158477830042f061f832c928350c1b4608ff31f282364136e0a0f06d7835bc125e3d0514f8839941eba0b670fb38351c198e08a707138d1247d620d71172483cbac7cb17f7072783c7c16221fff073f9679417bd55e5b728836a2cbcb61c524329279411fd59e5ab109a79610fa4e20a4f2c29fc11de76e4a8f2c20042eea178304ac835641c5e0da504025db96beca0cef055f96b941cca0f1ead72c39fc17fe0e4f078f85dd4c1ca0ae30bfb85f4c3ffe0ea529228f0441abe0b57046b8351c198e0c2705538d1247d6160e58bfb9039648de5364bfb2cd38493895f65a7328fbbc2eea0da527328eaa416f61f7b05c58312c165609ab342254d9618020e4f055f83c7c19de0e7f045683d7416220e6522b2c2bb49ec20d17078b9259610b20d4706638e9dc82cb0947071387e0411a20b70a732c5dd43ff20da511049c1128ccb0abf060087e0c98ca7865062682934103e3b5904df836fca3c2099ea632c24bc7a0a0b2f04379088418dd7865afb083bfcbac208fea432c2004f54a0aab0755826ac17161f8b062582cac1ab60edb063d9254412560a9b066d8212c3f9217c92a5282e0c1b0645a52c9282db41ada0cc10790826028b4b08010bc1821cc1ab20f59048082204148609430796839b413ba0dcd1f2c8322c16160e1506245ea96b84a54a5047794a92954b177505d29a102a54b17832c52964941b060b6d06b68274c10465b24aa52c20042f06178d0fc6839b2b14b17750bc1821ccb24a0b6d06b685f4c13a609a5041196c94170668450bf687fcc5b660f2aad92c200418f60a7b073d9fe4417161f8b06258362c16b608ab0fe496e4419820dcca292c32c45ea17925a492964961bc60ee31adf524962f06087305b6835b42f46462507858254c2ff60b8b0595831ecd0894625840085e0c1b063eef147e831ec1a860f2105c58333458e15c2586ed82f6c18960a4b073d832ac8d8944259fa093882f04b0c011cb7887e4728a0b6706a38251c6e061f81079885de418e221051aa883d144a2147c58400831041282091cb5e2c2a9c43f20cc7046b8f042c78b0b8b24a850f166d4671c4bee2c259414295dc59f81837447e3e0ab105c297b6473e208b536b482e4c177149c58432975a2e38b0e5d0bf192112c38b0c0707038241c17160c4b052582aac1156097b2362da1141b057ac5a3c89a112b58b0dfd07415ab1617220a70a562d964412aa0c852d2882a12858b094721c88231ab98b0c7b3fc882e2c1b1634e8aa62c30043f063449042c8229c154e0ea728708351c198e0ac706138379c118e09e70738822c46a721f81075c85f341b860cad04765cd1656e60f16a9a2c301c1c0e0b8b06258362c155608ab3aa2cd3a47b1d554586e98301cb48a0e06bca2c3d74edb159458400828e4614a2a42b8a2c31041ea151458bc182efc61c227f106a1579162efe0b11068f5391618b24a50bb22c34a415fa0efd1a7e8280c1b515a4585c58312c1b1672459a7493542a48b3c111ea88dd12848b0d8507925f1162eea684505ca87e546f9d7445873e823faa88b0a7d1e37591162f062c8f06c1888bc4ed16845938f834a2908b1ff93822d6bc4137a0cbf0477837fcbf0b756905ff85dd419de4579074a83bd410aa179506ca9701417da0a2f055f8b60c1cfe) (ReplayFast.packedGroup 6 0xb7129f0890e2d4bb0c01072785fdc157e0e7f047f94d94a48a3c110732822b41eba0b57046b8335c1a8e0cc704e38309c1a2e0aa7076387db46892082d354c53e7618021f830642983841509479d86c585e2c10960b8b0fc58312c10b60c070bdd826ac1b0e1fd3123d85f4aeb3b6e9d078f55676119609cb20a6516761b16084b072582e2c1896094b0603986761b0e0cfb0fe9969342fa56e9d8bba9a8d410aa60753cea82e2c18960e4b042d831ec180e09ab0fdd8361c12961fd30be9833ecb49a247aaa4ec216c51520e5aa24ec300413da0f5d045687db41a9a0bcd04168287c3f02099304589ab1474ad771d84399a474849a3a6f05c18360c1dfa5e4d0be98a9045dee0f0b06798361c1896084b22ea87fe417fe17f7047f9975481c9691dabf6892a455120b8306c18dc64bfda7fed07278399417fe17f7055f833bc1cfe08ff0bba821cc16221fff077f99644858a499134289b954958a0edf0fca85f54671e6b95067982e2c130e085b0fc59488410197fedb9f683c7abfdb4791104f980c4a1da536cabf6c7e7c19de0e4f2df65efb6b55a0f4eadf6c39fcd7db17f7053298fb2e7db79d51cf49c7b2c7db178330d6823bceeda0843051782b74b5da49ed0ffc82ffcb72a246f2332527b61e3e71ed8bba9a8d410aa607505c58312c10b60c7b06038361c170617d3291a8c1eab5db0873287691e441b16178b04258392ca4aa0b8b0fc58312c12960c7b060387fec1b0e0cfb06c187f4c8df23482a876de344d6620b8306c1980c4f88a3ca907035ddb696da5b6d05c58362c8baa0a2eadb6c31ec180e736ca5b6c2afcf2d9736db93682e0aa6db080106038381c60720b8b0625828041ec20b7b06ed890449729796dbe3682e0c1b067ead39368301c1c0e0b8b06258362c15566b95045583a5417fe6a6d05179735456b16a6dbdd697354145d726d843987f4c2fa61ff33b565f1b62f060c7b073d825ec17160c4b05258362c16f60e8706ed8241c1a861fd30be982a8c2f460a53058982ffc145e71ad2ed69f6b4f75b1fff077f823fc1ba2499105ae9aab4782254c4bed6d1e441ad95dad8fc1834343ffe0eff06af837441d6249912ec48370c1a720dc4b8d6c5e8477ee2b58b0d6c2b2411de5aacbf56cac3c11fa1fd30be99dab669ce56ad8439829cc1e1623b306c156ab618fa5b2cb556d67544add4aad860087e0c11b20ad904db836bc1ade0c6f0597824bc1e5e0dd1063283ac4bb123f88b456c200410420930b856c2ca418e60c0d045a832d412d209f307818262aee5b0c0104a385f9c3f021779065256cb61c9e17f7399652cb618b22900b996c2afc17fe432cb196c24442fdd432d860087e0cd45a0c4d0726836fc133e562d06328244418b20dd105ae82dc4144e0f470bcb822741e3a0b130bbe8c2e43fa5562d840f96bc4b45a40f904df568b6f71a79ccb516c33bc15ba4acd366694f3416aa0e65062c950b4173e31a3064f550b61dfe0dd12c1682a241dbd582d860082ca412520927069382c9c1a8e0f4706638251c114e0dc705d38389cfb620c7104b482cc43f020939297454f36879a351f37a650f36b5e26acd3ce69c3341dfe0c59053290a3469763cbabce6c21cc878a0d8b04259495417160c4b063d8301c1b0e0b8337a087f4c3fe66cd4b366cb60c8ef20b5d05588fa72d59b0d55076f52b36d99a4ccd074a8d47c3f3e0eff0fff89ddad99b09113c46533362eea5f4d0ffc85e54fe9a48cd0fbf99a2415fd48cda0669c3361b3e0b9f062c90a32819b3ee7077f5fd3661863322afa6d8d34de9b0c01059482bbc143e0b5d062c8299465026d5911a08289cd29a0e26b1a6c399418020b290fcf83bfc18b242c513f082d74144e0e2736ac9a5361e8e0cc705d382c9cfb627450a0a6d593410017e4d84b28c112bc9b0c07048382e2c1496390eab26c5ec4e28a1fb0a326c5e84908a4b40ad26c5e0c44ee0872a526c36f4cf1a2c8f2dc658936f91a1fd2a126c5e0c10e60c7b04bd82e2c14960b7b07438241c3fa622770be95a13610e60d8b042582e2c18960c7b06038361c13061fd30be982a4c6b51678d8fbe8c2e45ded7b8d8ffc99a32b71b178306c182e0c11fa0cfd322289da417160edb077d8301c3fa617d306c98dc3c1086082304c3829b43f160cdb3e285863618020b2905b888d04184e1f8106a3834247e89668db822836f4878a0d8b04259495417160c4b063d899ba851b08dd2e465f2368df217d2ae46c2f34e9196c8d844b8c46492e9748db47a832345a0d648d87138bd043ed9788d8bd0834441e3e794138225c2362eea0c99057a837d42fea3e89055583aac13560bab05c587e2c1896094b0fb582c6c18f60c07054d8212c3ef61787287a82b8c2fa61fd318448214c162646f9270685e84daea0a1f057783bbc16ba0dd13fb28f47a9c1b6c0d050f8397cdaea086507588da8c12fe3eb106138351c152e1f9706f6822b470716c0d859487e0c19a65df5056e98fd415de0eef05ae8374414ca6d59075892714184e0a2707138351c1e8e0cc70bf382e9c13ae7db104b4825d4194a0b63048958fd6aaea1f7f1f738367abbeb08dd387a953d43f3e0dd105328c6c41abe0c27071390b14dab20eb106a38331cbb1217e705939abd4141a0d0d0652837142f7209d906025abd62f063e9d07148f07c17be0d89076f99dd41a860ba30fd183452a9eb66891f738227c179a0865347ac22b4e68a1f6cb87ad83e415dd50f5878f888242fa61fd3184491be4daea17a11b5194dd2ceeb08010bc187f0c18463c2507728202413015375a1ba915d411fd437584bf82e7c14ca7174b6bac5e0c120a2a6b1214555d64d4636a31e63515d6179a3e8738ba82194113d49759477824a2e2eb0c01059487e0c976a0e4f2a3a83134149a094d06df833b411ba0d17078b8351c198e08a7072b8389c68920b7106b882744ec6a0968ba3ace3f444115475aeb083bfac8eb09492f6c511d6d66a3a77068b83c5ca1c20d47066390592c0eb084b0fbd9c8d2ff6b0a35107757ed63ff2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fe3b2fe921129fc70d55059a8eddc125167e3860087e0c189a0a4d072682534151e0c7f0461826fc1eba1f6d068b82c5c112e0d4707a382b1ce3c20a57041b83c9c1e120c3d0494838f43ffa0d5506595bb8e18020b290fc18334ce1c60af10778827c4189e098f041483d74115a092707938351c158e0e5705ab8225c1bae0abd1e0887db412c60b2307095c38efd861ff924229e18c11fe0f5d04569798c7bca0e950646828341a1a76bd274c87db41a9a456306a38309c1ae20b71055882e44edb26b7d04c987e7a8ac709472fbe5e58e3f060c7306698384c5e620ad70619828ccfcc70d472d8c5798e18021f8306698249c164e0d4706638251c178e0a970fcb87f5c1c4e1f8106f682d2411620ba110a482e741ae20b63048195982f0c70b290fc182104191268230fbf9e68c1b5a6da31f728f7941b860927069382c9c1a8e0f4706638229c1c6e0dc705d38389cd246492326918f8c2db470e9506aa8bcc411be62a338518367af3470cd3205183a541d1a0a0d06868355411be70a306cf83344c5460d1317989928c15ae0ed706a383d1c1c6e0ba7347e82fa2c5471f83066982d0c164659bd04898371c1e8e0ed6b251c2ca419a60d13179882b5c7d765902b851c20046e324251375e5028e16523ee51ef28249c1a4e0b2707938351c1e8e0cc705638229c1c6e0dc705d38389c1bae492326919148c12d14d238bf482ac4d37a458319c15148e19a608d106899a48edd061f82a491c2004165217750bc187e0c1b1a0e0d05868299410ca0d9f052f8dc64548269bd04c08301c2fd20bb504108288417160969060d82dec11a20be905929a3f414a63ce106e15a08e1eba08ad04168c60c3f060cd3064683434d3860d47054b87e5c1bda71e104688342416e20a27071383d1c198e0ba7078b8275c17d21f6d0bbe82c8c13060e1306018398c1b3969c386008309c1a2e0b7106e087db283870b553d285fb0e18020b290fc19810cbe861f7f060f82d541cca3de51f728249c1a4e0b2706a383d1c198e0947052b8389c3f020b4905d6822c468e20c7105b18370cb6060d23059183c241bd2093cafa1c2ca42eea0f5d04569c90c17526543074a8323416aa0d55072a9db6413de0def05778a904d37a17d50483826d448616543860087e0c7bca3ee518c18249c164e1fcd06a38331c128e0a970fcb8389c3f020ded0458885241ae20e63073282c7c1b857243adbe9310c7bca092706a39710e152e0ded38f05310e16520c8d050682d541caa4e99220182c7c12d208b13d019e20ac0870c893cc191e0c1eba08ad041687db463060c8d287051e0e16520c1f05aa839947bca092705938351c198e08a70713825a42fd20ab134de831c48b070cd106cf5e60e16520ba904689f20c1e8e0dc707338295c1eae7683047f5ba0e1e460b230be05da0e3f060f5d0456820b4470617c118c18f0441e460c8d06aa969641b717c8385138349c7bca0c8d05aa82dc41eba0c1ea241d000c11fd788386398340c5eca1fa704338319c1e8e0cc7056383a5c12ae0a37062b837b41d7a085d074587ecab6070c0105948334c128e08a70bd382a5c3f2e1fd70fc0825a41bda0bad04588340cf3222f64ac81c2ca43f06082904938351c114e0a970fcb8395c12d20ded05588340c10ba0f63075e5e80e3f060d0317b28219c198e1fc704ab91df284070b2905a38231c1e8e0cc70fd382a9c52920968a201c30043f025ed905a382ac41a063604a801c5e84908a301ea001ddb749ffa17a124229ad029ffb0c010fc193bf411b20ad904db8283c1b5e1f6f06618353c125e0c592422997f4115e0d55054490544125165fd840085dd42f2a6efd2d548dc6413260dd91e128260412820c4135be5bbf64b6e0b2ea77ec3004165272fd054883a44196e0c5907ae9109414e172fd8fc19e8f4a6fa09c3062782c7c185e4845062c93884d91a0e95050683434ed7968fd863985df43ffa098304f98300c13665554afbec300416521f8105a4820a41e122666a3bec2e8411c60ebcadbec2d24c8e96b7d8fe98e95c41b20c06a9bec20041a5217750bc1961f41b9e0b4f26ae9211414ca086507a78233c6e322a4104c99a6f4176a0c07050383ca417161f8b04358306c3fb60b7b071d8211c13da47c504c08308410420a21068c82c94952a2769052982874146a0d4305118282ab0fb0c01059487e0c18b2413d3cde83134149a094d067683d741a2e0b17044b8351c1e8e0ac704538295c1e4e75bd0646829941252099f07848b814d37975bd85948b704a1c209e915f85e6f6ec7a513cacdec3344e3b169bd86948aa245482099306d48301c1dfa095139f05baf6b5520dd906025daf618020d2905948345c162e089706a383d1c158e094704538371c174e0f273d9e87e043f8209ad05a4820a41e1209690bf482cc4c2aa62c10bdc8300c13060efd06d482aac17160b4b0fb58bc9415c17b3d840082ca41082082d0644820a41292096906b4823442f820be904ec85df4d09a098304c08f0943ed60ceb28ec96a42a27b0c0107ae911d2827b0c01059482bc41de2415104145d8f6191a515d3646918f61eba6b34bd1ec300416520c73044183c3c107e08bf0fd482bcc1de60ecf062c83d74d66a0d17058b83c5c112e0d4707a38331c158e0947054b87e5c3fae0827052b8355c106e0e270793837b410066ddd06468299412520c890fc087f4411620a70b6eec30043f060cd31d3b8fac43f02082d19e089084127a0829061e835541e7a0cb3069e82d0c11a60d9cbb6ec300472b274dd073b83c3c1b5e083f045f83b3c16aa0e65062c83d7474ee24211af49acd2e9bb0c010fc196d7411b209b705078353c16aa0e65062c83d7481bb29f105b387d9c11ce0d47066382b1c114e0e2707938c502b6bb0c0105949b5741d220cb70732831641eba442506b85b5761cca555ca6aec3004101e5734aaaec39fc1802495d0407822b41eba4564a4aec2d549c8a515da0a88bc12c2bb771d04de85ef4177a759d0ffc87ffc17fe0cef352e519761652) (ReplayFast.packedGroup 6 0x452b870d8326cfb89592b8400838145e4a0a151b518308499a5412b872e91f2cf7195e2b840083764180a3c2504828260414820c413da5829141aca1fb904c2548ae100217750439837642faa080d042d8316c14b60b8b0fc58312c1b161feb078d83c1c19d609051e128260414820c41077282d1417e60c93049951f2e1cba371921e256f2ebb961774b5e5c2ca41ba23f1f06138f3441a8e0ba912885772e1d6a1fb91a845372e18b20b5d073290372cb975a4d0fe95172e2eea2209042a97d9419f671cb90388d3a2a39779730bce5872e2eea1fb9075a8dac2bd970d290bba94b2c2f6a0bb506d4826ac9ca20c4b04258d3a2959773d32cb95cb2ed4967f4aa965d232cb48a6ccaa165c39fc2fee0cef37b05b32ea99609bb073d96b12a997177504398296c1cf6080d060583a0a9197177504398216c15760c7b103f5fd2e12d209d10bfe829c417d208b1074487e028e970c8d289e5ed2e1bb20f64ada5c2ca416ba27e13c3982ea413a2438aa1a5c2d74157e3281176e8f7929a970b5d17585d52e1a5217750439824643f6a0983057e833ca9297084b07258b1dc1896094b30ce5f92e165217ad33259692c10d259f30fe75992e16521fa92cf983b3ab4976c4b05175a92e18020b2905d482ac41a0662c13db0829c2b89778d504005b12e16520c59367982ea41ad2678b282587e7c1eba0a65076890e2aa0970c8d05aa82b749f1670cd21469e5129f170bed21269594c8905678b8694892a45512371906d49527419de43f3056e9162a87170b7107138331c164e0929071482d24c319658b84e88fee28b17480b3a0582fb413262a4106038281c17161f8b0fed838ec13da7b0b0784824a4124e0d27059383c9c1a8e0f47066382b1c128e0a970fcb82d5c14ae0e27044b8375cac16448330459222c7822770aa445c2ca43f067e0b06395822e3f060cd307329dc2c1e860ac307095dc2e893a17750bca83654f7517b0b859487e0c18e644830784824a4124e0d27059383c9c1a8e0f47066382b1c128e0b5706e38295c1c4e08972b059682c1cca3c113f05c20cc14660a3d07ae837a416e1560b860087e0c189a0a4d36745682e893a08010600921148f8a098130a987f0413b21f8104688cfc2e8170eff04e883c242ffa29dd049482c3444f1480b84df83c2412520927069382c9c1a8e0f4706638229c174e0e2735f982fb4b7e77cd322415afce12fe09d10bfe82fa4161a2fb8a1f9c3a541aaa0e550bba83b7c17be17d518a2597ce19de59f2a2f9c22b4dba61f6cacf9c300416526cf305c082a441d220d9106fb85ddc18b20f5d05388309c1c4e0d47066387e5c16ae0f17271087e0c115a1f6d0bce82c8c6a216cf3860082ca4dae61781057883bc413e20c6905348313c131e0c5904148249c1a4e0f2706a383d1c158e0b57052b8225c1bae537306c790934ddc6413ca9b9c2374179a7621071e8f044794d6d7385ff945ca9ae70a6518d883744144e2bf9078e5e5ce57a21f96acb9c300474ee35e905765c5ce7a2217d2a8b9c2afc18020b290fc183164c8e60c4d052682534137e0f5d0fb68345c1e2e6dd306a38331c191a08a7072b8389c1ae20969078c8252419796473b7a9901cc11fd787385948309c1c4e0d4706638229c164e2a98a039df34cc16670b3046e9eaccb6fa71b320e19aecc191a0bcd347a5aece18020b290fc19b74c1c52092706a38251c178e08a70fc0825a4135a0b310fb682e8416460b6317985c6ce3f060c730619828cc1e860ac3058f95ccc16aa0e6504d69f98c6e817ab38fc182b442f9a6cb307a182b0c163e5f3307328322453b96cb38fc19070c91666dd30fb683ab45e620f231edd8f79291670c8d347a5c2ce15fe41c3050f582ce3ff24845045694ccabe670c8d2fa982dc45c8a09d6ab99c3004b6fa1f8104a38351c124e0ad72fa9838a2a6670c01059487e0cec660e9536e99934c11ba1f6d059185f34b6fa0e2904938351c128e0bc7045387e0412d20b3105d082d8cf2c57633860082ca43f0659d32fe996df4c8660e2904938351c128e0bc7045387e0412d20b3105d082d8c96a56433864683d741dfe29e9114c5a0ce1a2e0f1706a38331c128e08a7071391972bfa708413ee9832341aaa73d3066f9c28c173e082d066883d7487a573d3846e85f3415a243d3b24682dc2fba76dd304169b3a2dba70b29068b8225c1a8e0ac7045383c9c553159d3840087e0c1e860ac3057f82374f2c608410be69334c3eda74b905108225c192e179f05638271cdd7a0f2705eb82b7cbea6251ebe69c2fb4849a0add3dc95334e1002098114c882b82c9a70c01045683d74b8860d4704938345c1c5209290fb682f04b6f95f5386699304adea767530646823fc8ea65474b3a9d854411fd4753856e82fb4849a4002b5a9d400c8c994b53860082ca4128e08a70bd38395c186e1f8104b48340c5eca0ebd05ba829d43f6559538bc1821cc1a8634fd33a882deac2a7080106038381c17160c4b06c5833ac7c6d5653860082ca43f067b9304c68316410b2179905e78373c101e0d4f0617825a41eba08ad065382a9c1d4e50e107a38331c158e1f6d042b8231c11ae0d970591820b478220ded179887e041cc65584bdc9c30043f06711305e78373c101e0d4f061783d74115a5193384982c8c3eda0d17078b943841a8e0cc704a38389cc5d15193840085dd41cca0a65043282d3c1e9e08cf24229a9a45482099334de8301c140e0e0705da82e2c3f160c4b043587f6c1c760f4b04f691f1415c20c21041083464952a3208b849d3c4c105a1f6d078b94384198e08d11ac853c4e18021f83274c90c4c1a8e0947054b87e5c16ae1f8106f690ec41b85431385948309c1a2e0d7105b887db415620b9106a6825a4d6fa0ed104c983d3ae2270c010fc18334ccfc66ee3046c8336415b20ed9050787dbc19860ec3043783d74115a68132e218351c124e0b67056b9d04c98270b5507095d04e12520a8904579bf8c125e0e6507825a04e1e124fe304579bf8c125e0b55073288e041251)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b05d582fdc14da0d6d2ca282e0c1b0617a136288250419fa09dd076e83b941c9e0abf3c03820041a520ac935668316419c264fb0780830841b520965048a85fa4860e17f705ff831f48ef14307b2ed824bafa0f550705c5831ec1df6713b06c15541e2f060d8b071582aac1c360c9b05bd8291c1a860c5305458274ce2760a030589827ec1bf61f8b062583cac13b60a7b04b58226c1eb6088705c19651417ee0abf072792ab4a80f17f7073f82ffcd00d7807a09d9eb14145d68078527820041a520da93d62833f43ed20933077282594a7f60a010fc4824541e3e0a2f063e8c5641222634ca9fdc200413020dcd0596829b2bbf708733b7d927ec13a60d931a73827ec16161f8b053d8360a93f7087306038241c17160a4b0743825ec19e60b0b06c15dbee2f067b3b043959bee2f061fd30be98bbdc174660fb12548324c1d26595306c15f3ee15ba6b7aae7dc3bfc2fee0bff39285d3ee1cca08650777593ee18021f830526839341b7e099f062f85e94feb560fbb0ae9fcea81f71783043983b6c1bb60b8b062582dec1d0e0e0706a19c6e419e56b7b8439911ec14e60a4f0bba821cc9af60a9905fb8c74a9af7557b212688622aaf7697b30ae8ce3cfe7624a905c15a5ee10020d29070083aa484f60d83063d829ec1cf6097b05c587e2c18960a4b05bd82d6c1bb609070fe985f4c1e26533aa13dd71ec694a0c7aae3dc5dd410e60b830ff98302ccfd61fd2a23dd3eec180e090705c58292c1556097b05fb8293c7d1230b916278360a9f7717750fe985f4c17ee71bb074c92eec149e65eaa5ddc5e0c10e60a4f1f4482aac1d562a8932aa82e2c3f1663eb055d831ec3ff6084306fe8b54c12a571bb977b95aec16f61f7b05c58312c10b60c7b06c38c1eaad7717830439952ec19e63089044583c2c18a656ad1c038360c10460c4b2d1882b6c1bb67b94aa5dc34a41d0e098705c587e2c15760c7b0bdd8360c170653eb06fe5fceeb55a7bed06e78353c101e6becab9dc3ac416ba0dd107385ecee1a160ba31a7e5acee1a9e0eb1062c9af2aa677178306a1837342f460a6cae9dc7e0c19a6200506e18acc41425653bae129e4949729793b8439829cc3fe6095304e95c4ee10e60a7307858c84282770801069487dc411e20bc90ffb5d8ee1e0a0b670bb38351c1e8e6b2b05f3822d4dad1723b9f588e5bc6e020c13040982c146fa16c3b860082ca415220e9104c885edc3f6e0b1106388309c144e0d4707a385f9c16ae0be71e0889414141a0d0d07928341411897bdbb5e28d122b7b70b4d05365af6e10020e41062082912a7b741c31e088ff4456897ddb860385f4c6e1e09870fc585eecf68165db860087e0c11b20cd9076c832bc1e5e0f490fd2831d4112a2df907825bb6e2f060d831f77839ec1a860c4b043189712b5b70d1906d483bf41dd172db840087df4169a0b83063d829ec1cf60b8b0fc58312c1b16093b059d8376c19ba0bdd053682db414820e2104c05fd6e1d620b5d28e599eaa9eb708010600834a416521783078f8399416aa36911f728f794124e0d2705938351c1e8e0cc704a38229c15ce17e7071b82f9c1c4e539b15208aa24132669bd338d8301c140e17e907948260417161f8b04b487f041a96086b060d87f6c16f60e87071d8211c3f0209ed3aa58234418e2083107588357ccf360afd1d37937ac13060a1d3d8d8288c18321fad06a1835e41941679b8400821cc4ed20cf3068c8394c16422e48a9cdc21cc18e65c1b0fcf93e74f5361fd3060382e2c1d0e0cf30485827cc196a419b1b818334412723776a0cdc30043f061f8105d6822c416926155108282d8cb6057a9b8bc187e0c10e60c7305898224c813617d3060382e2c16f60e8706a1833cc1546090b06e1827cc1e460cb506e2833441da25b02a04dc300410a6238906af83ac4572237031d2c59c6e1e9a0e5135be5ec6e100247c5063682604143a0c21041092a541a317d1bac8d82b24e2356d1b85948293ccbe61fa9043487e6415ba5bf2ac8dda86c149e615ca48ddd114e237661b056e9f86c149e6b52bf0dc2ca4149e65f30fd4821a43f325bf2b30dc2ca41e6e17a935a9997cad4370bcf065b87fdc101e0d4f06e79ad4cfc955c1b8694821cc14e60a93057e87f4c13060c07050382e2c3f161fdb05dd8332c1c7609ed07018ab5c5b0a0f2906a855fae3f32678ab3f5c301c120e0b8b052582eec1cb635d3040654fae1e527b40b1f5c364c8b1234e704fd8314ce2e54debbfda85dd2ebd70b833b228360acbd742eb1f44517aed3d60d4704938dda2d3d7094705ab907aae3d7177504d28369415dd41eb860087e0c14fa0929128c83c9c158e08970576832b4155a355906e152bae11fa0cfd067987ed41b5142eb8555826ac17560b8b06258252c180e1f7b0bc391eaaf1d70c0105948f04416ae08d7066b8351c198e09c7061382a9c1d8e0d7105b8822c415622130bdb5c5f6419260c0506e985f141c89536b8bc18294c184a1fc506a185f641c8a25b10602555ae2f0608730555826ac17560b8b06258252c180e666b0fbd85e1c18f20cf306a18394c19260dd2b335c5dd43ed6085b060396eac18094a6b872e904ac878a30c323ce509ae2f061f833c358301413b2083906e28350c17265c98bc35c5e0c3f0617b9073c832941a860b5305e18370aff57494b21e257eae14ce0de72ee253eae962a08a505a982fe2cf570b5d10d851eae14ba65cb1d1c56eae101a0a352b9552eae3f72732ab9d5c2ef4a68a60ab3955976aafb572bd11f58576ae100245ab1a748fc141c0a0bd91f32516ae2eea178304398362c10960e4b05c58312c1296085b0fc38361c19f6080d0bda833cc11fa0e9306e98282c14a62044b955c5dd42f060873051a95cac180a3f05063c8212c1c960c4b04a58361c19f60cf306a18394c19265544b055c7dac15d60b8b05258362c15560cab3aa255cae2fb2084511c48374af6570e052e2582892d6570b2904538a0c2e6570aab0755826ac17161f8b062587dac1536084b048d82594b255) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e71662573de10fa5fb4b67bc2b8ca48a58f72a7bc5dd4145e0a4f04cc98572b1ef0ac92a2294f6a91ef0d290bba9fddc15320e9925db5fdde17060d832dbb833f411fa34fd050182fdce76e0d28adbbd9edc17ee0d29059485dd410e65677045482ba413fa55d51a7e95edc1916080d074a9f1dc1cd20e770787836bc107e17ef071f83b3c487e0e65062c90d2aacef087306fe829cc1a520e03055495754ccaa0e952bdb82afcf8ef0e7f0727830043f067077046c826dc1ade092f06a7831bc487e4dcab83bc2ffc2fee0e4f203bc28bc1e3e0eff062c824441cca5b4aabdbc31f4145d67b7869483bf415fa34fd050192ede17ee73b78527836a2a76f17752a8b83a5417ea17f5047a83bd417ee0a4f040085e0cff2e7f37057b87e3c12de0d3f0fdf8c384a28a0c7b053d839ec12f60b8b0fc58312c14960d8b05bd82d6c1bb6090721e285f4c1c3e17a30529835b4fb5a0a6d04af85e842f9e09410fd283164c16e0add299d582de17da2a412de35fcdea3ae17a1065f820042eea1783043998574cbae47cb1b8c892a4b0a20b8306c185df4906e1fd30be98bbdccdf62789058987fcc1e1638f70bd187e8c81f60cf3053683a1c130e0d8706a68250417161f8b0625826041d360d5b054d8246c3f820c2136289f76c2fd27e4d04ca8393cc86e0e7f221b590de860e0d4ea21bc2afce9f65cfb062c828ba906f0d290bc18301c140e0e07158782e2c3f160c4b0565827ac18360b7b254a87fac16b60ddb06a19b144a7f60a6d05319af6c2f460985059283864b89565d7b07d8bbdc849a0c07185c8360c17165d16a8ebd335c9dae60fb212682e0cad2e0d82a76bc34a42f0608730654826a412e61773246b87f4c2fa6575729ab9888417160edb063d8ca9299af0d2904399d55c195209a904b985dccbeae48d786038241c17160a4b05dd825ec44615f578bc185f4c548253572babc360c18f60e7b05c58312c16f60ddb1a278350aa6af24a505c583b6c15760c7b05c19e0c41bf9755784398dc64521e24a905c18360c82ae1fd3301887fccc5a26444a0abc20042f06087306038281c1c0e2b0f05c587e2c18960acb04f58306c16f64a950ff582d6c1bb60d4329fd835b416da17a3053182cb415820f4105a2829143fe609852c6a838c416497f97869485e0c10e608433d4b9e34461c20b8306c19a65c192645170fe983b54180e0a0707038903c17161f8b062592a5419961feb06ed93c5c16d96997869485e0c10e6569704d485dcc89821fd3041182db4694a0edaab4bd2934ba2e0b8b3d985ea5e8e2e0c930fe98301c140e0e07048382e2c3f160c4b05258362c11b60ccb0ff58376c12f65851187082e0c1b060cbf069485e0c952a7c51053693c5e12460ccd05a2833a416a14717b68b8301c120e0b8b0525825ec61c20b8306c1832fcba2f4a95307d5b45e4d720dff065f983eaaa2f0dff065f9845a8a2f1783064987f4c56220e0704918312ca58161178bba85e0cf9f60aa50752826941b4a0ba50ffa833d413ea52e7042182f0c157e0f1f24f38d47ce02e0c010fc18236419b20ad904db8283c1ade0b2f079782444ec7570178488831641c9e0e7f37f382fb4f78d6fe78488831641c9e0e7f059487e0c3ffe0eff06af87e7c2fee0bff2e9d83744f04a1f7906b18d54418fa09392c169b2641e1209693c3989a1293cf0a2f05fb8293cc8ce0b8b063d8301c170646e71d5c92e54a4aa4790a373c21cc14e6793b347387fec594a4790a973c21ccf44e0a7306f99069c17ee47670bd09e39c1c1e77672d935e39e1222243f3473c20041a527767047882aa4827628fd070182cac17160bbabbb3d94ecc8ce63c519b251d9e1e3e17f7072782afc18021f8334b39699c11b20ad906b782cbc18de0f2f28d3837441d620f0d2ec482312d2cf0c010fc1829341c9a087f06df8267c18be412705ae837441d62085907388af44e3c15a6785949519c2f32085905ff825a4114e0d47061383bfc1abe573b0fcf5519e17fe5866b233c362c15564791329d5619e3f060c730fff83bfc1abe1f9f24c882d744fc20eb106e89b564184e5d8906a385e9c2fce1f97071b82cdc13e60d7507a98240cee5a0ca50fce824e43ef20dc305c9938641b8a45250446822f4e15951a786009149c3f0541a78400834a42f060afd199c82a4c17060c7b053d839ec17161f8b06258362c1c360c9b05bd8332c1cd60f1b071d83c1c108e0ddb06a18a614141617a305d187e8c1ada0a6d2ded8d0241e9a0d3306a8822a4750a098106b2830841a295b27840f82edc121e092f050f82d3ce3d60eef1e8f8374418b20eb105ae90764128d4527846c8336415b20d6f0597831bc1e5e0eb135e55049e18e6087f063f836fc18be64fb26a583d4c6bf60c26bd13d791c17da0e4f3e1382fdc149e0a2f3aa3821caf84f0ac91a8f833bc157e0c59073f82fdc16527bc704889671c1c1e0bb7048f9c7ac17520d69045a9cb6cad8e27691ed282e2c2efa2702bde3c5fdcb78f1fff06af87e7c1e3e0bff063e8f794f04a092705938351c198e094704538389cf38f370320cd5671e18020911077087f84176e091f077797b643f025b7d0758825d4840556c78400834a42f06087306c18fbbc18f60a7b073d825ec1a860b8b0fc58312c14960acb0555821ac1c360e870523830ac3f560e6b078d83c1c1e960ddb0483833ccb28a0933062982a2c13a60ab304319bb6c103a0d6506b683d3411ca0ce134568382418425adabaa3d251c8f22084b292a8312c71ee0d8715845251e2f064b95329d8e3dc2f4627f705555791e2f0608732efd9761c180e0a0707038241c17161f8b06258292c1b160e2b05558386c19360b7b0743839ac1e360b5b0783822ac1bb6097b06a1833ccb28a0b8306c18280c17ee0abf0727830043f065407046c8336415b209b70607835bc165e0c6f07979eb14d6755d87840085e0c10e67d071a7e833cc69ce0e8704c38361c2f0e09d305c587e2c1896094b042985e8c16960b2b053582c6c1ab60edb063d82a6c1096) (ReplayFast.packedGroup 6 0xe8306458246410e943df869485dd4c3960eb50fdc828d4186a556b3335836a41716178922955277e1a5217750439828d4186a0cf306d48280cbd954edf8bba85f54bc5556df86da8d74acdbf0bff236fdf8bc1bfe48dead6fc5dd413327faf16f883a0aa5bf0b7b0fbd823ec19f60b8b06258292c12961f6b0bf582c6c1bd60d1b0725978aa91bf0cbf286f5c37ef6d60d42a86fc5dd411de0a7f0bff8293c17ee0e7f0fff8393c1e3e0da5274f832641532099906cc82bd41bea17f51f44828bc15560eab04d5836ac17161f8b06258292c3ed617eb058d83b2c1436084b048d87dec17d6320532f583bfcb4be08dd292f93e7ab4bf08ff072e9f3ec137a708ca92fc3234141a0d0d072a9ab34a722328105ef978ac184e0a270fcf83a141a8e0f4706e885f9c17ce6f9f06af87ee4f6556f9f8758909aa9f3f08010bc187e0cee3e0bdf2ccf92eace6560d5f073c829e410ca3eb106a182604a7220c2705e1821041a8e0dc306569e2bab33f5e2b0fcf82994dab244af341990b141c4e0cc705938fd929d3f1775318f83a54e4420d950bca8b60c145e0edf2a4f82b8c2fc62f831637831641eba45eb058490b2aa93f7b1f05f682ec418b27f1f04de82d74ee3e08ff23e5942bccd997f1fab8f831741cba08ff3b8fc22b4f0dd571fad5691f2c58de56f6bd8fc3bfc14ba521f22ce90934878a516eb18fc34a49fde681f077f82974e3de0f29290f9a47c849a7fab3dc89f46ad23f0ae319028be0c16f61f7b1f7782e2c189609bd063d8361c1306754b0fbe9d0d4145e463d062c91d2cf5ed521fbc0f8c81416f61f7b067d82e2c1896094b04e5826ac1c963296bc0fdc1148b3a3d68b40fc2fb4a03d481f847f8be0c94d5501f85ae999bc94d6446ebff7c34a42eea4aeb043953fbea9de4c6f06949c7bcc7de0ae3190285f8c3ef60c4b04d595792c7df54f730ae9c11494d608ff2af78b1bcd89555ef9eb48362c2f160b8b0fc58301c2f765c90b8f7c2fb4adde54f722ce98574e08a424d3fd58f5a4923556ef869482b8c640a09e305f18be0c16f61f7b05c58312c18f609ab3af5836a4137a0d692165553be1a52177507948280c1c3209192637985bc1dfe656f19028278c17c60b7b0fbd833ec69fa0b8b06258252c15260afd04658272c10b60a3b041d8392c428a080d04f6828d45b0a2e84b2b7d53dc8b3a615d382290934ff563d6928b7cb1bcda35616f85f6919bc16ba666f30ae929ac58de5a4b047f599be80de2f82a337dc9bc640a23f905bd8bf24f8dd726fb8228f5a41b1637193e37c2e2cab395c6f85179172cee394c6f862e829741cba0eff2237d01bc11fd786f862c829f41e926faf0be69f6baa0df0a53063c8249280df0bcd2fd75febe10967244afd7c21f4865d6faf86008e41cd1ea0d17044b832341a8e0ac71f72917cc128e0f272f579f46412517daf860087e0cd55e1f810556822c4cd5e0d4705e382d5cbd5e0c8d2565927dce89e1f6d05918370abd5f0e29079382b1c112e62af057659abe184e09271940832341c516aaf84a390b141a8e0c8d1ad858abe18021f830fb682c8c2f9a0dc30fc082d8c11623470a257c2994cf5578af860087e0c128e0bc705ab92262a15f0b29070682c34191a444f1ef28249c1a4e0b2706a383d1c198e08a705d38389cd496096904e88b39a865f0c0105948e41c1a2e0b17078b927dc1a8e0f470663826341c1a0b0d04a38229c174e0e2739655f8be3ff20e4f0bba9cd3c154a0ea504d287fd4e79e0c5d052e83974c85e5c2f06cf85e7c829e0b9eae17c23fce85e634f057f5d0befb9e78eb2e7b590be18021f830639831341c9a099f062f836fc137e0eb106e890d3c1ce20c2705138351c1e8e08a70bcb8d124113a0e0b20935cf3e2ffe0e7f34e785eb4bb9d7dcf85469ef6abb9f1fff0fcf8357cb39e0a8d20728f044fb560b56ace7def6ce47569cf85fb8293c1bfe4ecf05aa829fc197e7f4f3767d313c11fd4ecfac67826f411fe1fff0fcf8357c2f7a0a2f062c9e094889e3de504938349c164e0d4707a38331c114e0ba7071396a3cf38d58cf853f9433c167e774f20675433e3ffe774f3fa75033e197e7f4f8477823fc145e55d529db5dd3e11de0a7f047f87e7c1abe53b7062c82b8cf049734faf2785ffcf29d634fa4fb98fda869f0c010fc1831341c9a0dbf04cf837449ae63969078e5e53e11de0a7f065f837fc17ee0e7f0fff97fda829f49f732c89a792bc9f17ff05fb837fc197e624f053f823bc11fe0e7f0fff9be3c2f7a0b5505175893e11de424fae279f13e1cba08feae27c29fc911e08fea627c5ef4145d744f8fc182d8c1ac60ba0a227c251c118e0d4706638249c154e2b451ef25813edf1e2b59072e91e3c487d6f8f85d89de3a9f1f097515335de3ef71e08ff072e91e3e2f7a488ebdc7c3994b91e0a4f051787e7c11fe0c59072e9223c137a36911f728f794124e0d2705938351c1e8e0cc704a38229c15ce17e7071b82e9c17ce0e2727ce82b8cb51e0eff2126997aca7355a8f860082ca4fb620dd11a7c960b412d20c8936f05723ed41e0bed052e8264c149e0a2f047f83164961e09bd2447d4edc15c60ee306f18909416f6177b0fbd82e2c3f160c4b042d82aec18f617bb04d5923da961f460f057183b8c1bc6242505bd85dec3ef60b8b0fc58312c10b60a3b055d831ec180e17bb04d5820ec17a648f704f6821b4143a0afd1ef288e24d5ee0d5ea307c92a46e3265eb27ad5a83ec41e08ff072e9ffdca76d620f8571823fc1cba0ee306f18909416f6177b0fbd82e2c3f160c4b042d82aec18f617bb04d5923dcffef09bd203b57fde2f5a5ef7062e82974fdee3c1129228235c198e0aa73efb52fde2eea080d0fe283912c7ef0bcd043e8e41afbef0e651a249e3aadbef0b7b0fbd833ec17160c4b04a582cac13560e4b1ec7527de1e2e50e10663821641c4e658abf7bc2c44b9ed5ef7b67b90392ddef0afd0549827b45b0956f7b50d9b5cc1ad257eabd7bc345c538e6c8cb57bc249c1e4e0d4705638251c16ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xbf70477829fc2eea447f255f83b8c1bc60bf530bf8fdbc3fedbf01d88085eb41cbabb01718082964156e0c0f04d785ebc12de176f0497985fc122217bd06a76ec061eaa0c77068783abc3fbe0d3f079f85fbcc2fe09110bde83b3bc6030f1f0488ad4057a0209ff4c806f4073202097d067b85e3c1cde093f0bdfb64043f9db501878883cdc1d6e0a7704bb82bdc13ee0cb70bde985fbb20317bd2e3f66406dd9e0dff0bff82fdc149e0cbf395f6c406bc8a0f1f060082c4476b209e10408824445ab23d0505bb835fc147e1777061f82dfc1d1e0d9f0fd787e04128e08c706a38331c184e0aa71a24b2804dd9e69bee500c29746c723f0304bf6c8062f7a447ee900c312cc0e99201878f97fdcc09da201840085dd419320a99074c826641b3217f56200825dc111e1fdf068083204139e66df0bd08dd8388030b2906399b3fcd7fe09d506ea8343c7d120aab04d582eacb97e0b8b06258252c153e0c070fbd85e1c14ca220932f58e8e4c49a0e3f04298217c1d6256f8b5ffc300416520a4f1f4482aac13560bab2e5f82e2c1896094b0fb58301c10961f7b0bc38882474721fd331268214c16266d750bd08da8ccdbe0a910748826442eee1fb70bdb85e947d620c2705138351c1e8e17e705f38c962d9ff50ff0bb883cdc1a1e178f04278383c3fee0b55048897fdcf71d50ff9f44826ac18961f7b055f91dfc1dee1fcf048f82444cdbd477fb9bf9adfc603e517eb5bfc32dc968266deb9bfc5eb4957e242504de997ac145e351f0bfb87ffc1c9e604f3846515fe157e497f0bfb82ffcfd7d497f8bfb82ffce57d517f8bfb99b7ac2ff1775055283a94134a0da50677901fcf4fe17f724df519feabaa447ebd3fc5e84b0fe5c7f05db832dc16224b950bbb83b4c88fd5c7faddf9e1fc972a0ed3223f82c44d37d447f8bd694edaf0ff1fcf395f561fe2fde0ecf058892e54147e0ed329db501fe15926dbf0bd694edc15c6351f35df926fcc65a09112ddfc247cfd7d6bbf860082e041bee0bb70fdb85edc1222250525965b6fe1802301f24df82e041bee177705db83164d87569bf85bf986fa937f0abf336f5c6fe2f5a17e329db586fee57e0a7f3f5fddafc2f5a53b70bf183c7aed7f1775235f836941e3d46bfa36f83c7c11fe0d112e3752afe2f5a488eb95fd1b7c14fe091105889fd3af97f0b11336f572fe135674751544532fe2eea0bbd2e629febc189609ab0fcd87eec1b0e7fef2def95b7cb5bd40bf8bba82154e7555f3f8bba85e0c101a36b1042d8316c14b60e5b063c82e2c3f160c4b052582dec3fd60ceb04839c37ada7f0873067983a1c1b0e0b8b062587dac2fd60c070fbd9edacefbe17750439823d4176a17b506798d3f41d0e0987063c82e2c3f161f6b07658286c180a0e050bc29712ca0dd5c3f85de833ece3966df6ba1fc34a42eea17d506ec94b7cb796522b05da85ed4afbe77df07499a7041be20ec92728836a2efbf536b06e955f7e1c0e6153062582d847aa95bdf8694821ccffde) (ReplayFast.packedGroup 4 0x3f1f06c2bbe03ea830dff053fae5043ff209110bff9bb3c11de0cbf21276e5062ffe0a4f05fb823bc197e481f078f62506182233c506f08251c1a8e0c272fd56850763028380e0a0d70fcc156090573c083813bc830e5d5940679062eea0a99074c826641bfe0cbf0bff834a4cdbe17a105178344412220bf70527836a415560b8b0fb594794f89ea200f920c2ca4cdbe0eff06f083044678a094705a38231c1a8e0f4706638309c1b4e0a6706f387e9c1ace1fe7055383b9c6892d0410fcf83615df020d5f3a1f90f7c1dbe0bdf5fc0825a444e2c380e820c2ca414ca0dd11f81977141562c38104b46fe061a060ab10664962c3df0349c5043283ac444e20d0304ba93e3c19924faaf3c0c5dd42f0640bf0bec932fc1a86080d0fd1821141ba5ab818bba82a941d4a09a506d2833bc2fee66df0bd0afc03870317fd3bbc60e061a5217753fd78312c1356081b052d8381c1b0e0c4724ef97cfc176a17b5369f836a413fa0e93050595514efbe4bf705bd85f6417160b0706996c6062eea17d5291594b7c2f6a6d3f07499df7c180e0a07070382e2c3f160c4b06c5827ac1c361feb078d833ac9dbda681869485dd4ea96080d3a1a8260c14060c19281082724106a6ef704846ca062f5a9c80e940c5dd413321ff5045b8373c129e0acf0be78353d44019c81fc409bb3d4902848105a787fbc1c5e0e0f06db82fbc8cfda481853f823bce37d84818ffcba203f1030a6f05df8e0fd640217cef440dbb3c197e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9ec15100915fc137a0d1104889e504bf0a0f1ecf60c297412baaec1fb6083bfb9d8317750ffaaae03ed830b5d0bba82fb5f9820e950bfa837fc197e0a7f05fb85ffc11de17757960821543ffe9200f960d9b7c149e1fff051785e8524020d1138e2823fbf9839e41336f85e85ea8217ad058883444182233c506f08251c168e08c706a383d1c198e0c2706d38299c1bce0d170fd38359c3fce0aa707738d124197e0dff053f82fdd6e8209bd268c85ffc145e08ef052783c7de4820ae3184f6dd062ffe0a4f051783c7c11debb410571891bc613dbb41bfd78312c14b60e0779a08357c10cacd40f9a0c2f14170aed413055b0504120a1f9f04ec829941ba28941069a82313da83d04150a087e7b9a83) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbbf06bf8c3842f9e7cbf073db48041c3df7c185fb99b7c2f420d29053f8393c145e08ff065f82ffc149e457f2a7b9f2fc177a0ae3190283c7ce4426e5105bd87dec75520b8b0625820ac1656085b051d826ac10760d8706d4a9a055d81d5c1872785dd4cdbe17a174e082a941d4a09a506d287fd57e01e9c18477829fc1bfe0cbf05ff8293c17ee) (ReplayFast.packedGroup 1 0x55f833bc2fee0e7f0bffb57059d82d02105ff8393d3d81d021e940b790411de0bb17be0823dc171e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 120, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 248).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h113, h120, h128, h145, h193, h207, h213, h215, h234, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b60 b64 b72 b96 b103 b106 b107 b117 b124
