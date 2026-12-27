import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 1275125763)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114908697059465)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10671579283) (leaf 10671579275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 51129505521691))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274414894044026257412)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 22542605918217) (leaf 57727112241189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953443865) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 48933703852041) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595131529) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 61028197556295) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327403610133) (leaf 64327135043605))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134705007206597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (leaf 48933972287513) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))))) (.fork (.fork (.fork (leaf 103972048137830297449857048) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))))) (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7181459523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 70926084202605)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084186217)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4342047) (leaf 4227361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325665) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4260199)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 12080078900) (leaf 12550832180)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcb5f2898703a881db40f3207a243d203d3ed0bc12511ffe5aef4231024d80e9a076c077d23bf80f05685e09288cb747ff96acd149e05280294814a814ac0eae03ac01dd01e6c07c803e483e781f3e87d103e901f500faa0cbb2d5d03e5d1f5e8d06028090fe0b59a052204c316b09140e059481fd043a0437810d00f14898605bf829388d488a0603db226b895fd6b00a94add620b6246a44293029381efccc3b0f15057507d7a16f81a0c539668f01315a565d69b10b625aaf43a85a4f87ff96a991d6e0761476383b38b54e59a61d7705be0ed30fff2d4e23bbc1df68eff078316a790b7c1e160ef4861062d759a407ff96a590fbc87e103f25a1787ff969d0b5228c6e2d0b87f987ff96a281fde0fbb2cd301fa116f43fdab4545a182cde169d8b4f4da8303c859a6acd3232dd0c2c0c2e030c03fdc17740bbe0280d80a8280962411fae85be1ffd0b7f07ff5a1787ff818541f7e07fc03fc366980fd485be1ff70bb7432e23ffcb43c5a5242f6017b40c2a0ccf033401d900f000fbf03fe01fe1b41a07914261166980fd48599043f814049b0054b445275640ad2821e86cd2569351e7407a8b345040147ff9690508280eef077da3bfc1e0c5a0d076b36698a86e1dea1ffe5a3507f781fe41f7607de2d0683c7db34c0fff29e3221fc3f441005b4568826075b83b38a944da2c4308150dc75dd685874f568a51f8d685e176eda1742f7031b81fee05012bb5218401faed4372d0b0f2687ff811040e98075003b023b180ecc0501b1210fff2d06a3adc1dde0f3a03ee03eed1f7e0fc6b3ad0401424ab66850a4005552cd116791082804a2077f81e00092885012bb5218400c1c126e43bd21e150d9286ca46cb21b31a72c8526034201a181a1e0d16021881dc90d280d46035b035980d3206d80345113582248120d9cb904956ceaa251c1d8e07642a5121404b30c852603ab2184024dccc67089252918280d82d87ff96690b39c0fef028095da9aa41661ab3808615028095da90c20126e436623fedaf320d16029301a280f8aa25798cb59bc2cdea1f92cd2d66eecd6c3ebacd2c2edd0cb8857529cb2bca91b7c8dbf073f9669518ec0c7707fb8ecb40a035daab35207e907eb81406bd1566991fee0501b13d0501afb50501b10d07f40280d8a38280d9838280832dd1ffe59832cca166550c2a06160617018601d8e0effb3035993aed507f4b1470fff2cc7a3bedb3161e161ffe598a43fc23fed1a0d660a1ffe59866cc12341acbdc3ffc1fec8769aecf07a599b90b27b2f30fa603f003fdc17740bbe2c050fef83fd01f7ac56c2edd0cb88fff2c82a2f5c0bd80615030c81868186e0ccf033401d900f0005e8033281fe1ae44576a430615e64b2c406100fd5057502920125524dc86c94365236591b2e86cc434201a181a1e0689068b026180b320d46035481ad81acc069906a7835780d1422572c94112f8b2588dc606eb81bc01bee0e5e05db217690b9204a444b7131940f8a8c8f065b239fd0e848dbf0372036f80e38072117950ecac203c845e4503889e873f01d040cb48a26195d5919032d2325c923207bc45031646d1b8c06e203900bca80b00946e8cd92c1827d28f66873fa1d050e848dbf06e301b901b7c06ec072b01bc01cbc07211795017690b00901e45d30eda8140c11be23650bb76c51963d50bdc0ecf078383fdc338cd76a473fa36fc1b7c58f642ba8bcaa9cb418407ebc1005092a8fff2c592105008cc08cf025083bed1dfe093e2bb5218300c20077a69cb210c4af32059904c304c00183e0524093721b250d948d96434201a181a1e0d46035b01b501b6c0d66034c81b60241a58be03b82281898ca077242ce03218b1220c8f1b75adb450a5c0dc602ac21cb01cbc074540fd09ae24a9229d809c08740454f226580dc2052e070f8287898ca1dca1ffe58a907f781f78aed4861007ff81fa10a494f320802d8904413152890c200524b1270fff075f81df01fcc87f6b1210cb747ff81858185c0618076383bfc1f4c0bba05df1601c7f7c3b1ca7983aee5e514b26b10c8ebe077b81e800fb80fba07f381fd4aed48610aa4504006c3721310098a098e074f83b5c0f380f4707a71159c1e76d86f03c3214900f54d51c42df01498a72c8f2f42188b3d427055da43d5432ddb06e85e10637818e00c74076503c081f581f8e583807eb21ff91a0c585403c92130816fe0a4e253f218400a441298599c221bc08684b868442043a029216130b07285b104c30feae53f414980f8cc18604e3b05a51a0e8685468721a100d0c0d0f034a0357c1acc06992563044907124850a950f0b778a9357950ffd04006c16a20381d5e0eb603b115da90c200eba6bca8768865bb5fc1177e06160617018600efc0fa603f002ee8177c580a03c821308b0168ffa468302dfc149c4a3442ca0184018ce86d0436921a101a1e0d07036481a9026a60522150c8281e2b4d50dc3f4d601c0fd2d7951ff50ffa4683026180b280610021d0149018ceb3fd436821b450da485b1034201a181a1e0d07035501a90138c89c75bfa8dfe251a55fa51dce07ca07cb15da90c20551e0f9957d942ba95f70afb4840042ac81568156c0ab70403010100bbc0610af270400420401842bb5410010928d7a2420402318118e0464077701de5aed4d7ae03b522df8098453965146249b90dc486e543c221b250d948dc6037303418149c4a88434201a180e8a0e6725bf263a51abe0d66064b923000a4417e6428d21dc5137e054428650524093721e110d928d0602df01a10a72c869402188123109735b66af408559a89d57986bcd81f649dfa8b77223357962a1353f3a6de126eabb521f650fca8d0602df544183eca1f951a0c578304c315e101e2e8524021d158e9241a8dae4342035d80b282bda149d28ea0b2c577e078ba1308149cc1d212f40438057b235d91aee86bc46bda1a100d0c0d0f068b034bc1b5c06a203580347c1adc06d2035304835824d5d96bb3429380a4554720fb136ee08b15d820802849542088251c0ea3529e0802849547ff95b6119f60a8f02a502a5c0a9c120d46d7236bd0db086d9434201a181a1e0689068b81a501a8c06a906af81af81b0e06cd0368035981b3e0d0e0357036580d50572e420a011880944074c03b683bed0f000f0703c2b5cc50b6205be19fed4aea64d01de9a79f4e36ae08857522b38cff50b62570744c315c740f08076803ec03fba6ddc1971199e0668076303bfa6c055c6d62acf34a0cb8d7152b8921998199c07829b010eee07cb03eea6a2c10010928cc9a44630231c1dee5709424481652227c1da924b812321ffe0760077d4c9a87ff95bdc0ff007fa03b003be80f4407d003ef03f980fd08ff6530954c784c30b4b4add68eaf075b03af81d8c076603b4245901d7485bea8810bb76b72a17b01dfc07ea69ec8ffbab7015b8916ed52baa7a287e4a95f0ee7077703bdc0f04078443bca16f80b3302beada88462077b83bfab36c1005092a8fff2b60210500944074c03b683bed0f0056c84291399b83bd350dc1dac878542df14e5908620524ac7b0bb7432e23ffcad5685ec0667819a01d8c07a403fc22618ad5807ea42cc959b10a400ffb42df01490ac821e46ad1159ba092a865c47ff959b50b8205c205c303af80f400fba07f321fd8130c566f58b5a3fb90b620d0602eca1cb50e5c8e5e472fa36fc0dc20dc60372036f80e5007310727037bc0de256862b40a2c980a44e66a0a400a4e029303c798a883e1aacee0f1e42ca0a90c124c8927429104e8d793e0a070f610bb745b381fb5533cc0c605efa19180bf2168aa9743f3e0a4559b20a4558eaacce5663476b81e680f49587e08008405075783b1ab0fd597d1ddc0f9603f0d61faad3159711dfd5696176e865c47ff958e90c32061a061b819a00ff08ffb44c315915ac9684311ca881e457972a90eac4007914527057f1140e56221ecd07ea6b1f81e45149c087f0593d3ba859393c24164e38df22d4543faabb95694ac6a898703a8551a87ff9587d1d5e079a03e503e580fa08fae03ec3545d130c55a74683016c4ac428a4e18b9a281c0f5a8594793f0f16421d395187ff958400ff4076003d103eec0fbc4a9947fb3545d0aea54c742d894e5908635466130c55fc42ac83ad80f3807e403f33545dab4e8d0602d881650793e0f5e4503928d1149c052603c6315103e0c2edd0cb8d5d4463b031dc0c78076607a783f180bcc05e907ff3545d1a0c05b11e2ba10c4abc80fd76af2a29385486900f93f539511e4d05752a1b8bca91e4c8dbe46df81c981cfe161e4657a149815f40f8e58698db00224950360800d5ca4203020380ed0bcd26a8ba34180b6240af62ad04006adba1568156c0ab705e302018080807e54683156ed0b620b7f02df0c56c78bd56e4815e1f660aea0594aa8355b422f40e66ead3c10010aea55a7426201314098c098e03d52c5780b7c551c6954a10c567dd52bd0b63545e0800849447ff8203c081008c60463811900934076c077383bb81df4878203c23545d130c0d0602d895641815eeb06579245a82a2a215d48b5e84312227ac4358b282b8522d501b452760048905b3812311dec85491e33a37188d6a852603b8ae97049202f1e08008fff05930f348aada880f03b603b9c1df48599aa55556b44c3d51a87ff9557d0f3407ca07cb01f411f5c551742cc816c40f98a254a8ef555d44c3555387ff81fe80f440fbb03ef12a651fecd51742ba93e2ea8c416648bd0554e2a8babd443ecc10010b62553b42ac81568156c0ab707e302018080807e543eca3418606a8a4e078ba10e85e948c3f799f4dbb4683154dd84dc1f6aaa5c55341ccd4e7e87932c4358b2836e203692468668d554b1aa563f5e9cfc843a81970400420403bb80f0407846a52234180b6331561f9e8b769e350fff02934fb783e5150983ec415d40b7d4f321e753372957b4f320b634f32aa1c85752a8803ffcaa22b16b1df5316b95330fff18b5876087ff953f90e980750075783ad81d7c0760476301d981d7487685e69234180b7c0b26a8810401424aa3ffca9884cdc2a57353b9082804a2077da1e000f0a85be29cb2c48010fe3b5a1ffe54e943ef21f840fc951360cb88fff2a702333c0ff08ffb42df0c480164f501e1ffe54d907f703fd90fb04dbb58943073832e23ffca998866603fd234180b7c5396589403c99149c228c65b899c687ff952e8a84c07d0189403ffca96e8a4e1e3f0fff023103b9c1dee0efa477f01e080ef2878442df454987ff83f99a84c3fba1ffe54b307fb2c1ce6ddc3ffca798d3ce02df0f1fa70bcf1a87ff81fa10fb407ea07e781de81faf529a0ec9528a9dfa85b1a94733fd0ef30b779b67040147ff81048104c044103a681d600ec28ec7076703b3ca92685b118b582dd875dc1404a8f48b2602ca0100109288ebb69bda10c40ed2d47b25b8229380a4c0e9e43ab319ac6df24c6718698483422484e375608451182924b60a2d40af2484db50fea8e68986235b1025478b54c759b000d062a36a44800a48e662196e89862a2c84d4ca8b68520029301e256df2416954cb035190c6c8635434201878187e06c92ccd4a3463c292c085270148826a646dc1c92cd08aa2621d701ddc077803f081f900fb48b769c2f543f423101d341dce0ef7077f01e080ef28b7603c2234180b320986815f049569f9150d50944078003bd34f241dac8b7e043fd396832e34fd91a0c542c466781d900fd485be29e4d407aa14a3aeda7934ff6a84a87f607e7a16fa78d42edd0cb8d40b29df93a05a7908c76063b818f01fae84312a00244905e548dbe4292036fc0e4c0e7f0b0f232bd0a4c0afa07c7338dd08d216920b6205be03e60261a9e5d4efca80087914261021fc0b32539fa7774e8169cb221fc79341255128e0764076783a7916fc087fa71b076907f701f60130d36e2152e120d46d721b610d080d0f06a303658a7ca078503b481fb116ed4f46092ad3de425101e000ef485be29e7d396a9ec83aeca7a285b1188b121a824aa16f8a7a2894703b203b3ca72cae6f96e153bf29e0cd808218b6f982ba8170096e14e5a67fa0b779b71052472a94f1a69cb0fd787ff81fe00ff40fe629c687e883fa01fda78d43ffc0fa08fa707d7525083c8b31ac5c268aae05030281c75aa07bc47b3218841ff6d3a043060307c24dc8cb64364a31ec0d0806d006db018d122b485320336a2e1c5de22eda0a44e64e0a40539b03c8a293a6ddd31ac44ae0ffb4293137e03e2c19711ffe538d466703b3c1e0e07fa42cc82619e2bc3ffca3ca5383452781d600ee80f9f47d7a341898ad4db21ffe537b476703c180fac07f944c3138a83ff432dd1ffe5355430b030b8185e0ec7077f83e981fde8ffa468311330164e536a1838a371a54742a9c204a8dc6037101c801ccc4f08587da89680de2856902c0a1b900abc0e5f05db21769170e05ce05872405058f43ffca5968cfb033f033f8151e054a054b815340a9c120d46d7236bd0db0868403430343c1a2e069406a301aa41abe06be06c381b340da006d406b30367c1a1c06ae06cb14cc11d5e075903ba949403e841001a5a2d2f8298194c89098a098e03a881ea99510078644c3102d862c43cfa130c53040937117f8a636076903c24dbb820021251a61488c60463811900e9a4a7e583f014980ed487714fce212310a30a490113f06418200a12559a428445173793cb4230c3ade92cc11880e98076d077781e15130c126e297ca29384c243b5a4c2547ae0aac0aa7296b94bb508c4074c0777947ad24dc346c05030770820034b950ab40ab6055b81d681d6e0776a3e50401424ab4b81088a0446a3f50a07296e13bf5815e1e120800849442210221c267a3a9a080084c402630b4b50c6209d626a30fff03b001d841df40efb03d15201a92301406962c19711cbc07451af510bc8200a1255a55e8441022281118128c074d03a883adca5608520295b03a79149c1da60ed2852603ab3319c224852919beb51f9117d0fff292694aa41df40efb03d152028200a1255a4c88462025081db41dde0817040f01278127c058204c301e151a0c52974290014928f5d4a2d149c0ed6663384490164f4a360d98cc65468b01a2912bd31ac44af31d660e2d1eb499d84c009e5a0dc606eb81bb81c2e0e5e03a2842f10bb48bb7432e2118508c0889e4457a2c9c98d6225702e4019a50a8405d2067b8156109dc04fc426b118110c1811c842c0239fd182c0dbf038e0574a92802618a4b6902546e301b880e400e6611aa87aaa92bb4960815e1f961a0c1f969cea902546e301b880e400e6611aa8784877381e680f953c6a1ffe074c075781d81130c2af4205787688200212511ffe09fe02ab02ab8154e522e4221011101d5e076049a8228180ea887685838a371821788621062b02c9c170e1b560c690401424ab486d094004a1040b82078093c093e03c2ac1c59e5a0dc606eb81bb8140c0a0702c1022788d9410011ffe51f02902a1024098804c5026301d440f3407a243d528a8c0f0c8524059384d4562bc8a0603cb231588ac124261ffe520003b081f401f773e0e0802849568fc21114088c0946022f33cb43b4c10019e34855a055b02adc0f940806020244b987ff81d341dce0efa5a1c8784824aa3ffc09420efb60f124d203c2c3ffc164c51e142cc8efba8ee51de87ff816647cfc3ffc0b323fda1ffe51d942cc876187ff947590b321f420b320fff07f781fe40ec00efa03d103e7c1f764f8b07ff81160165e0501282d83c7d098251b14503828180f628f7666358188418ac48d20906818d10da086d243420343c1aac06c90352049b80a44ddae092a8fff2635941fc8bd407ee686a8b0b11b8c0dd7037801c180e30074528c4248351b5c86d8436ca1b690d080d0f0344834580d520d96035401a6824dc20560252212c420aecce2032e23ffc1eec84e502a0918fca1ce1ec60800849547ff9445c1f0eaf27464b944880a44514d42a4945b8570a4aab502b0e64c6dc604a447bb2102908ac05410417022ed0ab08534113d0cb7432e23ffc24dc86c94365236591b2e868403430343c0d1206a906b3036e81a9e06d806af138a40a080cc6428d214650cd40c3f023c026b8137e06694493256e40ca04f8c3a950cb7689ca49b90d9286ca46cb2365d0d080686068781a240d6c0d6606dd01a640db00d5e2714833190a0912de08008fff1886aae149556b993036821b451b4cb6e307bb21a100d0c06890205235380d5406b506b7820bc083204e51b874fa8832e23ffc0a740558429a014d40a6c04e60334a19e44ceec746148e50e4429d01510151c0558687b849b88b50310d628f01b410da28da6434201a180d120d9e06d7036dc1ade0cb747ff941f80a7836eb62c0816e0198c8c7e05e3a68edbbf419711ffe06c946cb21a101a1e06a9035b01b401a9e06d8240493ee80f628f7645370504164568679480550e143061426c937412558b50310d502b03699094886890258835bc20ae8a5f28680a9e86fba37e91b8c06e607334a8a8200a125558588dc60378142f10c18225a502b01cc51cce84a446df81b980dec06e50493a249911fe04b48b670494424aa32dd1ffe509b09370c4359556a056036821b451b4c84a4434201a180d1204b106d701b700d720d7e06db81a8012f6ce2904a783319187e360122d72d1f80cda85f4158d0cb747ff81b250d948d96434201a181a1e06a90368036e81a9e06d8240481ec59c520cc6461f9420d0c688a6e03130315864563dda092a866a0d35117b8252514b182ac32dda0da126e22d40c4350da086d146d321a100d0c068906d701ac01b6e0d6f1b770d805bc5432dd0d9286ca46cb21a100d0c0d0f06af81ad81b6c0dba034c81b606ddc36010663218a40a79026a98d60524112b94158958b41261ffe0aaf02a8815480aac31b858e7837dd1b8c0e66254683e1d89e7213e1ffe4f9125562183024dc8c1f0364a1b291b2c8d97434201a181a1e0689034881a501a6c06a9035a01ad80d7006be06c381b400da80db606ab835980d320d4f036c03578224850224503828180f628f764310cc78a7dca2a980d020cff182aa3a1d0e88874543a3236fc0dc20dc603720383c1c3c07260395039fc0e6a0e77038681c901ccc0e0e27dda28380a084ff7028314005897e4ffb4643372082ce03ffc0b6a0c8f1878a11a4288423e80a348c8f064b86598200a2edd196e8fff062f13f7113cc0c5604e7018b892120634427201ec50c380c3f0278a13c1198c8897026904e71082c8bdf491a813580ae2305e09288cb747ff813949f8e07b14310918d98c7e063442a2012710c5230e70259042c9198c891f446fa1710167419b69f7a0b37064781965246a84d202b2014490b4484760b9b06540647865987ffcfb7a7db0cb787ff93ec089e63e1e18ac0634461f8331914f64724153d0fff050713e581eeccfa527d423718191edb461bee071803a2cfa383109191a31b412550cb88fff03d8a14d00ab0853a02a101504153c86694252219aa25c4315814ec09ae2484813908adc48350db08d0f06cb049ba427c14d03d8c3ffc0a400a4e029303c7d1f0e85012279c23c87ff814889ec48cfb0906a3fd91b5c86d843420343c1a8c0d0e06cb049b89ee68a4e4c270fff1838b3c909e5a0dc606fb8c6e09ece0f1f5a3603dd9140c4eae1ffe4f28450302c9c99c43dda1ffe4f40078fa7aa11ffe4f59429303e1d89e6e5529e484f2d27a293d49155e31b849ddb0718230a11819558860c1d6d238f90e428dbf037201cc41d0e0742182aa9b287ff8281c140c07b166f80f7687ff813041fec8a4e279213ca1140e0a0603d8a3dd90c420b27062b131ac0c6886d0434201b2424dce64e1bbc86f046df837181d0f2a6a624e452c182a917b09d2c36f90dc486e546df837180dcc0e3e073f81d141ccf146a9dfa8fcf6781016649b80872d472f2397d1b7e0dc60372036f80e6207200378826189e103fba98d6895e1a0c3071512d02a9c08c2bada08c1059926e021cb51b7e0dbe5e550495432e33a0514ae052c029681f31164e0fff2765233ec151e054a054b81538241a87d846d7236bd0db086d9434201a181a1e0689034a035180d5206be06c381b401aae0d0e06cb01aa024dc098602cc8b98496e0307146e30bb490e3005584503828180f5a8f6e42ce0c2842dc41f611a0c4e9e4292026180b324c6b112b93a9896e0307146e301c600ab08a07050301eb51edc86211c92b2b3c24dc8c1f0364a36590d080d0f069b01aa40d6c06b8035f01b401b6c0699036c4c78829303dfd98ce11242632849b88fe490f56f630f164261029380b32087f18b9ac1c5140e0a0606e3131ac0f5a8f6e472f018840bb485ce203603dfd148e0a5e04cb8100118ac2905236e2bfb82304b48789634d80273aa1664130c0522273c01e358a8c4cdf9b773954488ca341a66fd38b59c72052404c31395d08623954488ca49b9183e0d060364a36590d080d0f069b01aa40d6c06b8035f01b401b6c0699036c044927204123108f408f7024e271a226cd23052232926e460f834180d928d96436621a101a1e0d16069b01aa40d6c06b8035f01b401b6c0699036c01a28224822572634928d1140e0a0607afa1ee50c433766130c4e2a9b770400424a319ac6bacb0d306a3a1a950d0c0689035844cb84c3138a19b5a8d06815f064e8137078d43f623418149c4a354503828181ebe87b9528e210c4548692cb430602c9c0a4434846f29040145dba3ffc0ab80aba07cb03ee80fbc840d03ed336009c0a078c42610a2808b62887f055711f682920a280130c4dbb4683137d00f708a06251a247ed0a4c043103e0b319c22484c6509373954a6e4928d5140e0f5e4310937ad2248cacf62898699a6f40d1cc6afd376224dc8c1f0364a36590d080d0f069b01aa40d6c06b8035f01b401b6c0699036c02c9e63c432dd68e644c109058c63518cc8d4646a3a18a80d080686066321b240d5405328a870aa70293047ed0f82843125679319424dc4c946d6f0495432e217040b8512f628e0365a1ffc07e607fdcdb187ff01f981ff607ec45bb4dae83f624465900c26189b48850126c0016640a444da926c9c0a9979521b891b8c074508034a8e83f6214049b004d9b421884464795a852422a41669888c8dd617580852002920291c2cd2a54979930b2702cc9362d140c0a0703df21ed5986449ba9b0aaf2a4371237180e8a10064597102546e301b880e400e668c070cfb054781528152e120d46d7236bd0db086d9434201a181a1e0689068b835180d520d5f035f0361c0d9a06d006b30367c1a1c06ae06cb01aa09a8a0ffb07ff01f98164e098609370dd619ab64c9a0fd9057502cc935249aaa887f13090f278812a37180dc42611420023ffc44ae0f2745b7a16e161ba4cf91f1f0a06050381ef967b21ed6176e865c6690a17b00c32061a061b849b8164e4c9a03f5226180b324d2d42188bca924ec09c744e321b890f78cd0606e30281960ec98480f228a4e0afe22818140e07bc47b32babc0c4204e149548c6785dbb34290bdc0986268d03c9924dc984a149c19c6473fa3a191b7e06e606df01be80df22a431e2bac12c0b320f8e47eba49b8fafc49b84c253416130c12c2949740bc08014c9a020023ffc130c375845b7a16e199e48a4e029301e256df2adef0270a1064133c040a45e3a3279b71d292d140c4ced2673a2c9a66ec1005176e855c055d010348b621e32164e4ce165b80ac1c25808c5691a507b956ba927685930a2800b332efe08028bb747ff81054131e04c8026481d480edc0f3703d083d190f4c07a9040f82f3c17ac4cc242d8933141eac85be18b5879e830803d590b7c1e7a0928cc9d4937218381eac86c94365236590d98868403430343c1a2c069406a30357c1acc06990345127d4991885200527014981e1c8798512b8449089ac048c423d023dc09389c68052f813810a2c285a99328b26213749f489a9a611a646214801eac8a4e25560f0e853b026b88982100d1bbea2a791a8c8a5e28af1a0207ab3321d13fc09869497098624be2281c140c07954797218840a440b27062b12348241a0634436824d25b3cc18d191cc853222b5052603b93319424dc26125b7c81a91241a0d0f036947f28345249815e4c149898ca1f0a0d32a8724da106c94365236590d98868403430343c1a2c0694069b035181b0e0d66034c81a2a5c741552057c1251196ecc354294014a40a540eae03ac03b980ee8079903e401f440fa80cbb07cba2618987485200527014980f148f7e61fc010e867fa85b48cf5466e61fc0cff516ce466f0f1545e821520148a61841b250c4312ca196ecc0b42f0831bc0c70063a076701e041e0c0fd644c31307c8ad407f061108cff516cf298a09288a4e029301e490f8cc221021d1061867fac1694683a34390d080d0f034a0357c0d3211241c4932ab60b44100197f0855a055b02adc1d6e0776077783ef8100c040403eca2618606a8a4e078ba10e85e8e8cfe5e970cb765ef21858185e0ec703bf03bfc0fd2898603080ff910da086d1436921a100d0c0d0f0683835f80d48135304e3a27196fea4a4b5c7b1297820021251977e8610203721188118c08c7023201d340804092e19fea26188b54444f421d02d9c0b6846f04246214980a9c0a8e03b8aae1474b8310d428d26301133c8fd20ef40ebb03bc82618975e8a4e2525a281c140c0f5f43dca188418ac48d209068a509aaac1e359714423c493721b250d948d9646cba1b310d080686068781a241a2c0694069b035181b0e0d66034c835780d14225725c701f090a0805262525b15a8140c0fce43dca23e912cc100109288fff25c4307d88922a1cd898d13580918847a047b823e80938840a42daa171414bed74a08028495457d832d91cfe8e8646df81b981b7c06f9114621198119cc69e499836fa08620401424aa3ffc95fa84450223025180ea20eb703b0a1038127e0d0602cc92d7c10fe3a7a196e865c6599a183044b487314733236fc1b8c0dde0396839fc0e8a0986045fa281c0bb48bb6450303a9d0b9c0755490592b3c8982318d5a39848341a8c8d47434201a180d9206dc03551150d0a8805320663233980c5406784334a325cd88d2cbd533c8dc604c34b09832e32c650e6287324733236fc0dc20dc6071f01cb41cfe071d03a281969196cb06f032202ebd0cd28b3f0328015d02bf4261826764b141b68a371a584c2edd0c8c0bdf6584a371831bca9ab43280182434b28b3f0afd06f0045fa281c140c0b270753a1d556142c8d7062b1242591a448360cb88fff2579234180d020cff03e8019a50e8a8dc603712f2aa564b2b35959c4acb43e501664176eaf2a44c3036f90dca98e946df81b98192e0e2f071f01cb41cfe0e67160e2176944b40a06065b23db914ec09ae095e052540f9c8ca605ab82f7d17f415fa0a9d255e0f352b2e9596887f1e2d059904c3227987ff81f40958abcaa08f473960dc486e546e301b980e8a0e67182a8896a539412511ffe052607c3adbe48cd626d01aeb244900d4ac5094344823e81a5c048c654ba2358beb42c9e11e4d6d88a2c0fff2552214941f0eb91c6bad0fff043f82c9c44a839a51c928b0c41eecbac915c607b1982ab07187ff914883f4432dd1ffe052607c3ad7598a12900d0663219393724c311165c14986da2c8c031bd36d162f698de85272ef4824a2143111ac046c024e242190d30868606b3385d865bb1999949685e102f1031bc0c700639031d019800eca078194d10dbe437121b9531d28dbf06e301b981cfe07450733a9b196c503f590b2a061019ebb29848cde1e4a0cb88524021d02d9c0fe0c56a24af050886d928dc60386838980e52074114cf3057466700f7a6115106580cd2c0c97d910400651c928d50ab2055a055b02adc0eb40776079d01f201f7c08060202014045b1407d942cab03584c381e640f382d8a8bd105010200a2edd8d484a1d42ae02ae81d6c0eee03f001034164e4a2425132af2635b41e3184dd16c60c184a1e1b64a37180e40057e79b906105141040145dbb242d131e04c80264813280ea0076c03d281030103e0bcf05eb125f1164c49f9079fb27d40800859903cf316505792056a0be204d4c15ec8abf02b002f1d08148c4f04db0327a3c5c317a4f2c16980b3849f124f9a18400b321e7a1ffe3f396eb1048902cc819710f3cc9df4663817480ca20c5e05131278d1b7e0736073f9b0a86f381c280e38072892cd065c64cb02918936649d30334a19a80c880cb643060af24224109b21d0e874446df81b840de40e0f070f038d80e4c0738070b039dc0c20065c462f016600ad0062c15e484480937086244312a19105818867024ae09dfa4da213f1153e04f0820147881e5d065c462f039fd0e80874146df81b841b8c06fa038501c581cec0e87038401ce40e9007181799219a560d68ba60316019c00ab08a8742cc027e90c4a88b613bf0654032e231780b30498c032d219610c880669491e0e87832e239fd0e80874146df81b841b8c07110743838dc1c9c2f32451fa19a50ad00b564d4f36c946e301b881bde0e26038f039b81cfc074124913256c0f3c865c462f01840184e3758432d232d916ce0f3f64af2998873b0125518bc0ae702d822439096804b535130e875e0440c3850fc596829212320924e0b27928f05490892225dc5320126e24f9060c0937219690d928d97464b81a100d120d46035b0357a48cc19718196860c093721969196c86c94365236591b2e8c97034201a181a1e068906a301ad81acc069906af0449092320f2e4a600a65d1d0eb0f846df829f80e5a0cae62cd0bb6912ba1a291a2c06cc093736ba87873245110fe22460a6682499124e95ce22f3b69a84d7029d80a3284e05bb70a9e83cf218400b2805222065a10c426a690a122ed0f2ea3c682c9e45f41251196e8621031a21b410da28da6434201a180d120d2f034e81ae81afe0dae036e034dc0d5406b906bf036dc1ade48e642a2014c80a620cc6424e217404a3008a604b3a164908f208f615bd0400424a232dd153c8a7a053d8de9109388cc642f8811240b8c100a44ab2dea42c5415380a92097723f62a640937436b90db08684068781b401b2c126e0633ab8800c424252241a86d84687834381b2c225709373cae9caf375885dbadae432e411605b140eba03bc81fa4913a8489229603ffc0b3848ae43060dd610b708d875572c51e9ff09227d8ad405981f4e0bbc4124c892762f70239c759a8dbf073f832d960de8f022df892cb5487078d429211fad0862484e4743a3a391b7e06e606ef01cb41cfe0dfa2065a1830183e126e432d232d90d9286ca46cb21b3118f6068403430343c1a2c0694069b01ad80da80db6034f01a640db0068a08920483490dec56a07e7312fc191e07c262c6b6eb824a212550cb88bb642ed22e1c19bc05ce033d1216c094890d4425884335111c0c8f024e214b812ac88d60f850401424aa129412bc27d85125222fd0a74089f042b0259d11f64cae82631922906607b964250e37e36e432dd0cb8926e63fda1b251b2c8dc603420343c0e0c07091b64a1b400db009ce022e0483418ac0634430e01884187e46521ebf47f94306049b90d928d9643420343c0d2806a9036801a641a9e06d80892048348ff68dc606fb81c040e0c0e17038c01cb01cbc073c03a483a5c6d92c7ee045b920011cfe874046df81b840e180e1f240581f0987f5191690100f5f44cbc76c824aa19718cc440a34252316910cf405418ae50cb658378323c5e64c6470f850e6603a0c7ed9c6f916a0224836f909069165052de0635431b21878187ea78e8ad4c3920c18a6ca71bf14f28f20860c093721b250d948d96436621a100d0c0d0f068b01a500d5206b60368036d81b74069906a781b600d14112409068895c8f66c7bf065ba197118ac0634430e01884187e0f5f46632339814f606695437a19100b9004a5065b257f625dc32dd1d0e94cd46df915a81cfe0c5607e7219690c688c97061fc4cd83dca13948f428dc603a0832d918f647924743a3a391b7e06e60717837e86906854102ac214b9b75c12511bee070103830385c0e30073c1a41a12c40a821658024e315c80ab0c63f27070e6603a0a9b29bac2af24820ce57a0aea05948f090c0762f92c5706cfc4278224846db8a7505228db9059c233791c8c8ee2876203bf01e410c20375845b383f790874456a0a110db251b8c070d071301d060e950a908e6e076a23b5218421824188414bca3f20c203758636201e3908008494465badb882f88056a057b31d0d1b8c45a822ca02afc0ac00bc742052313c136c4604454b815140a900a4717f7115f00c6aa5022253833190da2849c461f81a180b8c06d506db90a5820031650157e056005e3a10290bfc09b60c0831811192e0a978be50400424a210e88e4e88c60463811900804092e0308014906eb0baa342a704835451e12320c2005241e5745af852fa86f821881160854846ed638ca1e410c20375845b3912847ef41001080286101bac31bc00ed436e222ca05f108de285a602b502bd90abc0abf02b002f1d081485fe0423026d86258841e237d91811152e0a4722f921e25192e55da176e8e7f43a0236fc0dc20e47039883938166e466d17bf44a10f1d0b67225083bda0e54db251b8c06e20386838980e480e4f073301d048d4ac6aa235d81da80c2046c4059b91b543c74e695241a8dae436c21a101a1e0d466b4517c41b71015a8265e84004200a2edd8b280abf02b002f1d081485fe042302f7d082c841e7c710fff02d302db91b0e86c5429101a100d1238df7eeb0b6703080af248d6a0ef60292423b8200212518d5888c604638119008040807024c447682920289a09541df80f208b670308107487ef41841bac41251196e85280294814a81d5c0ee6079b01f240fa20cbb16c503e5d8d24c69342bc815e1bac519bc92dc16700b28466f03c52197187f03758429202d9c0f9ac66e1b64a37180e82299e633c919e81efc8c8f20648f1910ca20669537f40c3a08d040085dbaa8490ca81c9d460701910191e140c48c92150137f412262a3d12843e6c19182d242d5c2ed41ad91adc868406878341dad7d18ed08620f5607d7c65f824aa12745804f9ce0fca07aa03b401e100fcc0ffa03ff014048c7c07ec6327a2c988960f92e198c84f1467313cf9b64a37180dc42a43088c816545793128e8b2898460a8515ca0a885bd61ebe84e60310918d90c68853a615505318b5705991795244e9b64c3d580f54462003f301f96315c32dd0d928d9643420343c0d6c06d0036c02a790c68853228b7076803c203fe80ffc0faf03f6216500a023e4b424484466254c15d48bf6461b22fe8c00c793c12240fca076803c201f981ff407fe07d781ef913fe05990c6fa37180dc407200733059a4164e126623018d1cc8b282e20209889c68200a2edd0c18152c5bd385808593bcd28200b17e05dbc1005176ec5f542ae02ae8514047da0b3218df5a3d378886278301d0c6a91531b3d04728b690e8e535706f6628dbfe18ec20896a04c5159c79dc1005176ec5db44c781320099204ca040f82f3c17ac15e04a789585911aa2458280819710b38058222df03cfd8b9885991a3d05334360a94c00334a539cab9c1e790c202bc909a985f108b28056a0997a15788b8239a40f310a470fafb16c9ccc43ffc0b4c18ab22db81e790c203f396d6b05990c652f294ab9cff84493c96c020b448e0906c1f695140d93a7580dad60928894e04a7858a8224933d834a2ab95d3041a696f508d16036d120d824aa39fd0e828dbf06e301be80e0a070a073b0b011799419710b9005c920618669824aa255c477c1b251b2c8684068781b400db0120d621b0530020021251196e8cc64320814f06dd68a5f024e211e80ba115d6189e1b2145e3a14c018fcdbae1b5c86d843420343c0da00d960921949d84b3a11444e1412320928be73425881158093884b8446b011e02464169a250c1ec81ece2f1e080084c40262826381e8e0f4e0308455f8547118a828091561152e120d46d721a101a8cb4b60b2805221696a35190d4886840687836b80da40635431b232dd187e0cc64677255384c33758a2a33cc982de409588032f37dbb2410e9e56432dd153c8a7b06632188018cc92eb20e7109e0892032dd6abe44c1031b218d5208006282297a41080cd838da22eb0cb746632dbccf4543a1d0e8a8e8e46df837180dcc06f60371037e8548696c60b2a2bc902910b455ccc432dd1b0eb0bd0d89180944b50bb7512d0c15444be63a61ffe04c11caa0f1f86878343912bc11b011ac040a424e2136414ee134e42840a9e820023ffc61a635d658e1a351d0d4886a543430343c0d1206b006b7034b80d8a05b542368123111ee047a02053131482bc49b90c1c06c94365236590d98868403430343c1a2c069406a301ad81acc0699036c01a282248120d112b91358091888f7023d071a020ae84e0452f828bc54f410010928846c046b01029093884d90998a1424270512cc6634155205d434b8091888f7023d01029093884ce052f82a790a28285a0d6cb4711add0b6644a50b8f79b705d845578baf83a48ae1981bc2c9d81ac1294533c1251153c851a453312cc853dc09a862b409c8224040a82448446479a40faf03c203fe80ffc2bc9089044a38258811447ce685ce416f16692164b998820021251889c8408023102318118e0464024d024d81dce077e03c081008100e092e024c01de50a0206101bac312110e5a8e5e46df837181b7c06fa06f7c47aa23aa3a1d0e8a8e8e46df837180dcc06f60371037e808b0318e03b5249700a4911be88d68dc6022c1113d0a48043a1191111490a9c2b8574f70df7039d01d24889e8524021d016d008b00598222921538621aab850368ae9ed0d0c05f014e401878157e068d06bf036382dde133e48ed048c5bf2aab9434a502543b5508d11b8c0df706ff01c040e2a0718072f01ce80e78074503a483a5c85908e7f43a023a191b7e06e10373036f80e18071c039401cc41c0c0e1f071b839380df243f66216a18403bd50a9087ee422121fc01660631c061003ec81fa40f1a926e4280814900d928d96436621a101a1e0d16034a0361c0da00699036c01a282248120d112b91031140c0a0703dcb0fe47afc10051ffe059c02da8247d60fa047803e130fb50ca205d202ecaf9cd0b608a861f11210b8417c2b9e191edb660c42a3ee0c203e5e0c201f3279a443df452781f281f4c07d603e62b07113fd0a66092a865c4334abcc90b90053605d30129108ec04015606212c13bce04200ad10fff028090b5487a807d907eb01fa41f2e375842ce0fce02dac1251196ec3824294014a40a5407c803e881f508790843a18c7078a82c1012550cb8b18e03c52149087500669579921720174c306b4252219c087708c4681fd040145dba317817be862542ff0113409608469023a811d8082c8f7e4423071a04100271e08028bb7432e2331c0ca205d202ecaf9cd0b920a8618a7a33e9102c082e21cb82f7d18af04b208008bb7462f017900c8c423a4316a2b9c167c0a0602d8269a908f00485088b014180a22134e426c83df961a6102a0800c37d42ad02ad8156f0816196eb75861af21858185c0c2f065f0ff910da086d1436921a100d0c0d0f0683835fc1b1e0d7e035204d4c0800b18e03c8214905eb009c742c8a2c79109e05761c7a840a85dba32dd0cb8c3054637818e00c74318e03c9210e80a4843122195a331c0ca205d202ecaf9cd0b9204b10543033e986840bdf4200ac53d102c082e86830c5771110bb7462f017900c8c423a4573818b5167c05b04503011e0090a0558428304458666e051103e330618758a09c6426c9086824aa2edd0cb88669579921720174c306b4252218700ce0431c42fe031186f20fb2218bc06254226812c108ec07c660bb906180c6cacd282d3065c617f02e3c57b205d95f642174860d6b17d0334a19c00c4404d46f2143035b711353832e30bed532e865c4663c2f8832e22e3c0c884ef60cb8c2ea0334a17480bb2840061778e37c826209c642e4897ad8a7c3ffc152e05240f7a816705b741971198e05221c6f81001092ac2d60252251790c38413104e32271d71ce42d805e3a46888264102a0d9297cb1b2d0ba65e650401424aa1198119c0774077783bfc1e0c077a58d383b590875072a19fd09b2092a865c615210a8d09420774077783bfc1e0c077a42808184057921353215a019610ca2066943350148a13650abd0cd4064503b92291e136419710cd28ce6213b8323c0ee08772462b0291c532c36f920f140931d7542a14527c289a13230a250f940fa603eb0b0710a0206100503828180f5a8f6e55e4831582f880621092d04d4c611e8a9702a4014903dea3c6c4a190bb7432e30a000cd2af3243220c1ad60de8bef84e10bb74328817480cb486585f39a17e0150c110084d10bb743288ae250cb486584302017e2134432d9393b09a26dc4135384d7426a196f052280d536f90906c0ca85dba317817be9443184f07cc03ec83f580fd20501212a01e3584ae860c032d30261194c305f54870fff1bac2fce05b7c19711ffe0524211f819a50ca2065a432c218306eb0b6e2112b904c4138e89c642ce0323c0b6a87c246c3a443dbc2508f10c180644196d36e2112bc0cb8200a19440ba405ae45af2217c573c1b881bde070d0388038981c9e0729073301d040a03088e0ca2065858d1ac6790ba4074a42cf2eeba110218314cf418407eb4f34883bc8431210681f300fb20fd603f483e5c0ef4375847ff814887480abc90906a895c1b5c92a616df0400610221568156c0ab7077781f200f940fbe819b0cb7602e907d518de0638031d019841e0c07d609a9a341d0d0806d01ff601489931c1251196e9353421d010d00d0a86860693835980dac36e24294814a809320cbf047f014886e2e0c9f0a350401424aa1198124e3b5a0802849545dbb074d08cc08ce02340a6797c700bdf46534099a06641d187d340e6a0e4a293c0f940fa603eb03c590f988524821104006073107090ab40ab6055b81f22066cdd610a44040145dba32dd0cb8c14b4637818e00c74066107eb21e49533cc15d02830cce01ef4929820cb0fb21191e40c9085ca19610bf40651130ba14450cd28a9f047703a1d0e888746420b236fc0dc206e40717838581cee0e0e1d6393ba9c3301f1982ee418604e3a271982d28d07434201a501abe06d0031aa18d90c4c061c7157040046a32351d0d4a8684034301a241a0e0d2f035901ac01a5c11241c492e17538542a3c0a9c416820b4a35191a8e86a5434201a180d120d2f035901ac01a5d057a63e610021a0e8685468721a100d0c0d0f034a0357c1acc0699094d38928200a197153da865419a321218153e0540032c210590c880c8f08c9219a57d9085c90226811d58e4410010802c12a59a321218082c882e20970e37c0814c13104e3a27192100413b1c9607b9a099a1a101aec06d02054236591a1e06d879cb06c90be240a886a321a101b5d03fe0f14b92c03db2c5a5b664100109288cb760802dbe4821885280294814a819760f9743c5216d0533cb86607bf2c34c6bac8d4646a3a1a100d0c06b2035801b548002846c02450102909b2146271be120d15440e3b5308ce37c71e8920d46d721b610d080d0f06a326caa07f40ed8906aa88824a232dd0a500a5603d621884817040f305e3a4ba9099ac5560d9286cc4342034581a8c068a543338df1b7c8483455102a190787ae3d07afc2efc0f20bfe4429201b410da4868406878a6791a0e06a404e3a271981ac40cf150c87b28200acd19090c392c020b23ddd105c44520800b8666fe707e260c32a43416538df80d52703198d0bb74322814d9c31c2edd194c06060b5d04954743a3a391b7e06e60396837e88ca413340998899a60e28dc661890c4f026d12f48a110f19d5e540dc603900399844b4c2ba45968dc6037101c801ccc2f2a46ab381c6eb104004215026d815ec85f6178f049542522b00c0a822bf1130ca588031a4454c31a418a4173c19e20c0c2d7e3c801d84133329b482ce102490c20f34a092a865c6034a293c14ae052c029683b9c0f340fa603eb01f611a0c0a4e2039210c40c202a4346df236fc1c3c0e2f02ac22818140e0f6e43d6a4968611e8a4707bfa11d1875c184080d80f7f45238af2426a701aa08e80c8f360f3cae73313e1e1f658dd907fd48610203083fe80f54fa8e149c405c42f001df82dfaff9280a0879907a7014885a5a8d46435221a101a1e0dae036904834bfb4dd617ffc0400424a300b1118c08c70232024d80804092e02910932c7580867e067f01528241a8dae436c21a101a1e06d0036a036580c820bc74fce2313c08e80c674493a18841dbc934f102b3713824a22edd196e8fff062f04d4d10de0d07468721a290d080d0f068b01a441abe0d87036801b500db006cc05b7216987ffe3ac0467f01528241a852a04978237880020f7e423a05fb1191e09275269a1be17fc285f90372018141cde309e492006413fcf0a97293b0cb747ff831bc0c70063a033081e0426a68d0743420361c0da00b6e42d30ffb040ac39ed0887326385038ce5094c4fb6c7d488a4e128e2b0c45de2ff8e610c32de0b3006107fb506f6437ca36fc0dcc0731074383a194d9432dd6eb0befc1fc4231bc0c700639031d019840f023fa903f8215a80a443ac042a5015387f5e09264493a11e008d20472023a0fb190f8c8a071e6aae7b41abe86b04358a1a100d0c0d0f0e75a35dc0da2069c057b2319d0b0a058612ad0dee4370839387f54b338253120567e65040047ff8169878888b6e46f72361d0d8886c5437081a101a1e0689070f8341c0da406a51fc92cf60138e908004cb0fe3c20543de92530205669fd04ce026601f191ece84740647814d028941251196e8fff1fab214a00a540ee60497832ec7ee685a605b72361d0d8ab7ec434201a24152e0d07036481a95308c1f350ad405221fb121a100d220d5f06bb01b5015ec855e02b002afc11bc064102860e6907bf410011a0e06c906cf098450d4c8d1606bd82bd90ac00abf1f80040a82002fcec7e688402077b215a82f880af6455f8148875808cfe02a5048351b5c86d843420343c0d420d4606af81b400da80d9604e3a19045aa8e9061ffe05a605b72361d0d080dae09069ef59f8822a5de57412550dec8dee46f7a1be51b7e06e106e301b980df40e47039883a1c0e940dd6074301291166e22131030afc6511ce3acd18a184f69cc2c2edd0cb8be38102c82f7d606e8669432802eb891ec3ffc3dea36e20be202db90ad40af64200282d50ac00abf0368210290d0806c906cf02f1d0bfc0c4f04db2d568200232dd1ffe06160617030bc0efc0c67436821b450da4868403430343c1a0e0d7f06bf01af00d880b6e42b502c790b208af642e70227c0ac005d9420522e1c08a40589494b97dd820021310098a079907a383d38196e86100271235190d4886840687836b80da4120d563d3eab5f612f37c803432dd18de0cb7431d01f19543a3d9e7d6a065c5521a36f90dc4942246df8371808b80dfb06fb81d14798a19a60ba42a43437021b89284486e106e3022dc0e0010887ce73ea743d523418149cfa767d448555052703fe80ffcf92e7d3e3e785f4f07fe87fd234180b042a43443d821dc1b7c86e043712371d0dca8dbf0370837180dc806e6037b038d80e4c072d039b039fc0e000704070b01c481cee073e074b037dc0e0c07451165a1c380e4a0e67045b822e8166ef92a7ce88d06034001a09e7241609f38412551bee0e5e798d2a43443d821dc1b7c86e043712371d0dca8dbf0370837180dc806e6037b038d80e4c072d039b039fc0e000704070b01c481cee073e074b037dc0e0c07451165a1c380e4a0e67045b822e8166e3e4a03083cc9824aa2edd0cb8be3542488f8e017be85680e4eaf77458180b4654d5871d10cd28bae032d212d488042edd0c8c1ed70b49049545dba3178634e847202522f8880bb2b0375837a25bc2cb00ba70322027380c5c1c9d02d1217e5efa41720175c1a6a454f84b885dba19710c2a061a061b83bf80f4807d203fe017940bd0066507fda3418149c3cf007efa16087bb6aa4346df21b810dc48dc746df81b841b8c06e4037b038d80e4c072d039b039fc0e080e16038901cf81bee070e039282cdc092a8c5e043d821dc184e0568032d232d9195c8c8f02828f774634e847202d0812910bb28bb6453f8dbed12dc08ba04fd84de824aa1245e5e4b0c45de20610024aa317857923d5c45c3817247ad83d7b46df81be81cf62eec4252237187b0e0926437c21be50dc806e6073783a187b6c8a06061381ef126a60cb6484f031582f88056a057b21685ed4c10010802a6770be2015a80f78909e062b086f10ac03da942052239c9bfc10010abc0560055f8934d08148c7b02290f648621aafee036821b450b248590434201a18173c0b0706d7036dc3d14b7a43d0f0a8f0906a36b91b5e86d9434201a180d1206d006ab81aa0841c3178759a84800473832b8124e86f8437ca1b900dcc0e6f07431b0a8200a12550dec0e7f04932249d11ce05a1020b21961090408ff06572129179a01cfa092a8dbe437021b891b7e06e106e301bd81cfe073e06fb82499124e84a442d081200b03c17650b9c3d5546df273911b7e206a3c7917c402b50f40058563d0d057b2f5211b7e06f604932b04940d43cde1bed0400424a212550dd006fa038e039585dd88ae602eb237180962049d1035069ed12dc0dd7133b814b8117687bc44470427818ac049c5e8fa1538241a8dae46d7a1a100d0c0d36036801b0018ce8b1e5a43816100814841812ad04004200ac4355fdc06d05a4381a1008148d4e06ab020b8082c889e42182273c09ac04e4053b115b8200210050abc0560020522118082c88e70493a2d190dec8b3746df8e47820022818140e07bc47b324d4c24b40af65847a1580157e0a97020522f1d5fdc0452416f05a6030803ffc599e8b6e46c3a1b110d080d0f06d701b48241a82d679c407d86ec907d8032e219a555781d160dc20e570bad06100fb50bb7432e21864186c07ea459730fa9d0a2249d0a94dc7e0ec40765574106e11bed040042ad02ad80f900fbe17a387d999feaf2990862f2f623401766092a865c4663817205e648ba60252214e0ef9c1489e5d4120023402d1a1f5ef2c20dc48dc602ca8e37c793e0f6645038b060732e1ef20f083cad5b7c920d82ca35b598698d759532c0d46434201651b6d43d59e4f447012dd094cd08f9811c829e4da6a6e1af0c6792a0ffb1d6021e101f5e05941b710483526a6dbe608008520054b815202cd2878407fd83ebc575c8a060503816506dc417c40f7a81ef90f6a925a1ccea4d4c18ac06d04368a1a100d0c0d7f06cf036b80daa0db703108f1b04a188af642d901580157e040a45e3a26bc08a45a1a15ac0ad718b0845d10890460a1bee0e5e03a2b0e49e3021961174c18110e830495432c239fd0e828dbf06e301be81cbc15fe09490bb7432e231b818ec0c77031e031e80ecc078207a781f541f8c0ff702f3017a478600fd75e1e8f10c7ff462ad059431781a0c101e46e3039b80e82c3a613fc0aae055382818140e0f7b43da2184075ac0f26429201651850c4d4dcd0c1255760c0f265dd82f0491c7c872046df837180dd806fa037803978783e3b82425222ab89b741005092a849d1e0b210b06352845e4557025785db446f808bc8461450308af824aa675877e8849d1e010eff50aa00aa705030f0191b7e072d2bfd0de7070381c446256243a0802885f1dc50160177f2101e4ae7037181c9eed2218bc0aa7032c03099771239ba092a8c5e1de3aef8d096804b602ed239791cbe8dc60372039b80e8206f1023022a9c0cb0309a08028495425221be91bec8df746df81b841b8c06ea06ef01cb40de806e202ed22ed977968816042f810b063528afe422f2281ddc641005121e841642d6119d8200a12550b028580442f8eee51b7e072d02ed212d80b5804a44487a45306fb41005092a8dbe037d01c70082c84a45db48108088141255770e89fe055702a9c140c0a0707bda1ed10a483b8b1b27a1830765a8e7f43a021d050e848dbf0370837180dc806fa038e037580de00e5e0390812910bb48bb642c0a25b8174c045e5d9582c5c44f467190e828dc6072f15fe9dc1a1b891b8c19d6203d19d676e90401471f238fd0e408dbf0370837181c9c06f002302118562868420041f05a4880f237181bcc071e03900393c0e520e6e03a08ed7d70b415c02eb412551bbc86f146df81b900df40e5f025221769174cecae0a400b271da621be91b7e0dde02302118575b4860c02808af2444ae36f909068e494734a07b449f80f7b9d8e236fc763e3b4742e496518200a12550948bb284378a1b901cbe05da45d301fc576560416442301404765a04005b710c4c40814a25707ff214981f1c88fa1aeb211b1382c1830195e3ffa0802881602ba119d8200a125508c0846158a1a25b808a8042005af3085824aa5738763412921bbc072d203704015d892397d0dc806f1023021185107cc50e18bc05da45db22e98761208ef429301680184c1606080288160210b0859d82229387ff4eb59155c0d061d74aebcc124ebafc161893a3824aa36f90dc48dbf06e3037781bee04605ba38461824aa1bd91bde8dbf06e301bc008c0846158d4812d08df43178124c86f646f7a1be11b7e0dc60372036f80de0072107378118108c28c260200a16050b008420611919c6424aa1d051d0c961c46e301b981cbc06f92c0b0401424aa36f80df48e861ffe0a061eed0bb7462f3723852f823580918b0520a1905940ef30400424a2e901118c08c70232024d80efc07810201024b80ef2982802ca0ea8d24b8843a05778ea7430c607845c77217f8189e0635436821a101b3c37e147553a6515c28ea700ed4ba9d1d2e3a528c31a4cb87ff816d016ce07845d3faa720269e0ede5bf2ac4350c3c0abf02a481b450d0c068d0358035f81b1c044a1248016290ee28b8705c7214980a68066a1bd2a3229d2e063000a348a8e6fcb0cb75d29217f8454c0c4f0c08218d51b8c06d046fb839780d082fee03470363c0d920dae14dc0a7d1114e0cba17ac20b782cb0e9840ed4b76474bd24e7434a2599034b4122430c6e96e6d9e609649963a525b678313c15ac0635436821a101b3c5fb6196e8bc75c6d01b251b2c89c743420343c0d420d5f036801b600c6ca9f4466b019b00c40144d09a30494465bae578744e8528029481f440fa8092f024c83e5d08b03a2a434201b24745a868906d301650a4ec3ffc0d400d6f23670fff069f81ad88d9c32dd73a48c6f031c018e80cc00fd643c92dd9074380594742b13534683a1a100da007fe5931a449c94c4d05c704620561d00a341d0d0a868403430357c0da00d66031b218d5224e0621031303de91eceb22b46e3323682002e7d00fe0b9ed02b5018d50da48d0f035201af0138c8af642b0227a82d303ffc0b3834fe05b723de922561b120c4c0c5607bd2e7951b8c070619158139933bc10050dc40def160f25864124c8927437d237d91bf488e706df81b840dcc04164396838581cae0e8e73390cb75ccb2e66d0c2c0c2e061782ee8177c11a65c6d01b410da286d246d3a1a100d0c0d0f068b0341c0d1c0d2f06bf835f80d7806c4034804d4c138c89c742ca0e69808008fff1c7b0e6a816dca50c455f02b5c41306cfa08009faa02b50940c2c8446c5b78cd57dbca411d0191e24d3124f0cb75a420a72054d6a99224b4a71a40fc4ebe0b2836e209a98d6cd886cd57c893c1fa40f1ab764731f0c56031aa1b416f061b4a1ffe07ec45270e6100f728a0618daa2c983dea059c0b71089e117709e6065ba3ffc72cc396718daa281c1ebeb18d4905835190d4886a543420343c0d120c560364836780da406c5063322dbd0c3c062005e3ac760198c856e63550b266b57396145930428418ac354c621b31b5450382c9daaace34c72b0a257421d01fa41f2edaea72a0395303f483e5c164ea2ca1ff40faf02ca38f486830e48d0fa20f9745b381f3572568b261b102dda8140c392503d62e4e872768dc61ad9818d90c6a861c0313385a83a0b9398293393694cf2e4b070cc0f7e54cb018d90c6a861e06278e368138e89c6426c9c68853f32708a1101654724a07ac49a68509db1041884690818da164e390a03f48e464615238ee52eb21a911a1e06d2621b05dc1c8a818d52f70a2c20c0009c646a321a910d080d0f069781b240da4112409d629e38200232dd71e88616061782ee8177c11a65c6d01b410da289c744e321a100d0c0d0706bf013640814856071eb379d080108370b112a8804e3a271971ce30a91c7602f1d6d2c1b2608008be702fb0267c251abd2a080086000603026d82f701783057b210742054341d2f7093184342018008cc435190d488684068781b240da411a6178f0cb74637818e00c740660033082eec0cbc0fd642da010e816ce07fe43f8234180b2838231c1d0100109288f675c4721a100d280d4606af81b40138e89c6431b218d5224e061c031303de97156852603e32133809b2e276080084945c2d237180e1a071003a08a67970b63866028301f1909b23861020521a151a1c86860687835980d3211241c492122811ac739a0918850c423d0297c828c341c1a5e06b208920e21c710033381ef50400429301f1970ba040a4267011b118e4100170a88d0f0369018d90c6a861c03130e1691b8c070d038801d04533cb85b02830e1740814b86104e3a351d0d0c06b01c3301f1908d81436176e8c8f029a042e50bf4985e132c04ce03e32323ccdd4136411ee5f9a14fca7b61bee074503a483a5c60d62b894c33069603520271d138c89961c1da1001083804ce024621f19144c04780647814d04c2e8dc606fb81c040e0c0e17039e04079366488b666d7227a0801049447ff8a9910c422a1d031b21b410da286d2434201a181a1e0d2f06c781a480d2c06a4089201745138e849604b30133097b44a61140e112747b3a1b491a1e06a4240d05751c0b21ff91a0c059915072df2865badfc90c2c0c2e030c01df817740bbe07fd23418164e0632436821b450da4868403430343c1a0e06aa0352014040b322b0703c82895c138e89c65bfa8b629140e129758f187b28200214985b5e1f126fc08ee607d7a3418164e05016fd50d874a5086c482cc8ac1c0f14b6204503379a820021251118c08c76eb90c972fdb37cd42aa82ab8200c8d060743a1d150f080dbf06e3014040b322a9a037b01b88164e07be586a0d8b8793c14040b3237af45538b7d00f080b270f7a8db88621a86d04368a1b490d080686068781b241b5c0db7035209848196e8fff02dc22dbd1e4e85251b018f8f84e3ade104e342c9c5792343903c20d1406f0a3c9e0838468e6e3c32de0ac8056560950dc632ad0494465ba151014f40a7b024e2bca466344451106e041d0b112a9a0c6fa37180dc4071e0390361d831b241000c3c0c3f3d15049542e4019240bb2851245d3115c8663214f12d6c37180e3c07206edb28b0621b2268080106840687835580d9206a46ed7056e2fdb142b44e32895d122c0d074342a1a210d080686034481ad81acc0d5e054f28965141e1412140c2a9a6c3b30b34c230d07434521a101a2c06d00366149d82aa840191d0e87454747236fc1b8c06e659a3048c434a21a59164e59926d6a85550557040191a0c0e8743a2a3a391b7e0dc6037301bd81c7c07360371037e8164edd1a12ae573e67a80400424a2dcd5118c08c7023201194126c076c077701df80804092e12422cff45e541de61ff4050107d78dcbd67fa28a06e070f561b95abca864021fb26e4c848919fe8dc890b32c3521e4eb3fd0b34b12a8302062c83cf0b0783c6c1511b75c11a4286434bd0d34a5bf0342034580da006da2c1104da028c21465193c23fa092a86f646df81be864c812920c42275e1a0e8d0e434525f350d080d0f068b01b400db006cc6109040145dba31780ab80aba05e7017a861f21f6a09000a7f0a3d0dae436c21a101a1e0d46068736bb836c2343d4e54100108b4b08808b30cb74c5d8193866341251196e8a9e453b814f009388cc642e31176905604008683a34390d1497b843420343c1a2c06d02f8f308a0c6b0495429a015610a820a7e02522141808ec14421ccc074145990bfe03010831031acd1cc18ac2e2063310718072f042f10bb48495432e2bc9521e4867c278b0d2f434ca1a101a1e0d4606cb26118593abc98647019154d3c9b4061a6c6f20802845819fe8d9b1082a076c079b01e940f50081f03cf216640a440501189403c3910fe36941b5003cb96d3cc27213cc369d45270f5688e025ba12b9c04954a2325078096811820d0806d0621b040045030281c1e5c87955b3c8c435151e120d46d7236bd0db086d94905a1a100d0c0d0f0344835181aae0d0e06cb01aa0135c142b426605d9170641b410da4868406878341c0d9206a4093b229d8135c142b42660265c96ac12516cbc8936077701df80f02077942cc8d9800ed4887f158387848292014058bdc1005176eb4371b1b21570157407c903f001034514007da5b2701e310a48050162510b2761430495443f82bf923ec8e3e471fa1c810e428aa70503836fc0dc20dc6037201be81d0e0dd6037803978217886f802ed2249d095a485a6b8c852005538d7450b3235e81af88d8b5b084d1cc827c1404681c18df4a66837180dc4071e039002c9c6c448a4e1f5f078a5b0e81ed9248034730c6b0401432e256b062180bb642ed210590b90056508cea19a526da05d20ae935f202808d8290862310d4593b5b48c6fa37180dc4072007330d7fc46aa3c9e6c0225af198d0c3f02981a469886a2c9c0da086d143692af240d080686068781b241afc06a416f626118280b120865ba19880a0211a658f901e41149c3fea0bb485c823b10cb742a6815386bbe86160617019881ff48a4e6b15359147d7a29380f14adf442188bca944ea14220f9b09c644e3a136409b471a2111e255a1f2e07e91ae5215340fd88a4e188b078d82808c4800f1a8a4e0fd9052202808d1fd6b4084311ad083e5c0fd235ad03dca28186b22312a03c6aa90d68f48b261886aaf240da086d243420343c0d9206a44c2335a905938c4352142d57e241a8dae436c21a101a1e0d4606870365893b4166513ccd6216b2487d107cba16645b14aef3059382818269a878a43db2d1cc2480ce4a6b200b275e490cb7430b030b80fd28599177981e4163e4cffe196eb54a45030281c6afe866203f4a469963e4d0f6164ed5be18cca25743150341d1a1c868a4952a1a101a1e0d1602a2013d00d5206d8036612e9824a232dd6aca85280294829581f2e87b643d62c281a1ecd5546ab2343e462b042840c6a86d0436921a101a1e06c9035212769aabac4a9a1ec1ee524cc1e360912343d03dca3d7d24b40c5608508c23d538c86d05a2106d296c503e5c0fd2312003c6a8158636a8b2615e48c435570a2fee036821b450da48da6434201a181a1e06890347034981a5e0d4e06ab01ab00d8206c20364836781b5c06dc035101aa80d600d7e0367036dc0d480d6f1308ad47d18acc2ce0f7284e51a648d3f869e68626062782f1d6a20a0614b0ca14b81b8c2ac619158f5f824aa12910df48df646fba37e91b7e06e106e301b980dec072d070b0395c1d1c0926503f04ebcd3f41255315620b2437b236fc0df40dff02522150408ac0ba663a1040047e72d2d4166c34e6112522e7c690e040a420c81068105e2e2909c30400424a232dd092c34d345cf033190b8c0a660336ad1f808148424021281098285685a842fa8325ccb6c1001690e040a4453810640834082f02c92b8a00adc2f1e196e8621061f818781ebe9b210663268ec178e8ce60d2d0d2f04a103f3a0cb885a60f20019a514de2521029e264b8200232dd1f9cb49e42e28d1f8081484250a15ad28c690e8b9e066322998348c2cce0268a112513fc313c36428bc7431f02998336c1001092aa24a4258812910df48df646df81b840dec06f404932d23808148846051304888200210640834082f1a3f2b8a00b886dea080088470213059294e42a14824aa1291094a28aa5311347b0fd90400420d020bc2c541665a3ac1b891b8c2f254879215089e64d0381f5ed1ae0da086d243420343c1a0e06c903520895c93b4d14d151e054a07fd0c458241a8f2746d7236bd0db086d9558321a100d0c0d0f0344835180d5206d006ab834381b2c06a80593aeb887fd0d14062403c9e09122b0645030281c0f7c87b5462b02c9c621a97b8092d01b410da4b08f43420343c1aac06a4616731200f1105991779889e40f1a933b15072288865ba31bc0c700639031d019841f8e0fd642cc8d02d0a400aa702808d0590862102546e301b880e400e661a0b81e490ffca25a187dac2b80ad2225743f821a1511f411280b510a4e0ffd07fe429301f1966702a1d07bd23d9d6818af2a550706e29893942082808cff9140e129847b3a1ff95de6079242920c7c818ac062105938c67955507fe865ba3ffc64028c6e0637818e00c72063a0330019840eca0ece03c083c180f5007d607e381fd40ff807f944c30cf5d13fc0a07094c23d9d67bc0594062b018846438319e26a68d07434201b400b280c5667250a97224f052202808cf4d1a0c1ffa0ffc8495593182ddc6666b33219be81e495486887b06df21b810dc486e546df81b841b8c06e6037b037ec0e040e0f071781cb41cfe0e8f0380038581cee0df7038301d141cce059419d1211e009221cae03f82120426ba84a4422e022dc27823338025823de9172e608a092ab1a759c881561095810f24252222dc0970965805d38c8701ef49410062b03d9d0c42319e092a8bb7432e22a7c66700f7a42a081508094886694256811c412ae1cbb03e32135417beaa1d0e4ea6fbc7b3c165064f411241965211e0668207f059b1237181bee070103830385c1cbc073c03a28c391116e0495599c011e81ef490514252812910a8216580971049545dba19710e1a0e26039481d04668c3338023d0ccb41ef4905143e321294533c8c8f1961042e50cb0b2de02fd019440948a61746fd214d80dcc42120ca824ef432c272e5191e14160ad40af746bb235e90d0806890683834b857fe124214ecc996151c1124428d24b5c34c4cc95149c052603c921f190b28327a08920cb2908f41051452f8235860e01432092ab26e07bd2c9f00b2a330003c92815866288541025221be91bee8dbf06e301bd80dc4cc12092ab30646e3037dc0e020706070b81cf0094884560b2c012e108f0048164cd06e206f78249908f01cae105907f0824aa197164f411241957237180e52074119610cb0c0fe0a99e5965211e008f4105142528cb78094886fa46fb237e965ac0dbf037081b981ece8e2f074b03a38543a055858d184ecc3e342edd174c04561605212e10c0c24f943289810832e21be91bec8dfa46df81b840dcc0e2f074b03a380ab0b1a3279f0400448fa4ad01a5c86890352835e9939423e8e57412550cb8853a054f815040a84329a423d04145094a04a4437d237e91b7e06e6074783a380cd2864402e426f2824a212551bae06f006fb837f80e020706070b81c601cbc073c03a28ca610a7405410252212940938847a048fab3f028d41005092a865c42ac214b8650494104537029bc645684a4433c833dc18ae04560c98022ed0970889702770105910bc6a1e08008f6743108c420642a1293638d05981828b0b78200234bd0d3286840687835181aec0d0e0ca58c3a020541950634a93be64d6079258f9326898daa2c98643811274547b2658e5707f084d712d0829a20618218810e826a687924683a1a151a1c8a4e05bf881580d08068606878c6d50d520d5f03680355c1acc0d4f05930c9141ef48c560893a319d151e06210272026b84f7412550cb889e602728c8881eceb23646e3037dc645684a442a08504118ae067947550def0493a249908d20478028d214e80a88050c03e3214d129dc12550de00df7038c099dd0948845602a0882c045dc18840c6c8a8f02a502759137c4b3e080086d0436921a101a1e0d07035e17d98683a34390d080d0f034a01aa41aec0d4f024822bdd61d004e50234815a8575884ec43f8217242782088e09610cb758ef21858185c076203bf0140463e893534683a1a100da0059418cf052263db31d3138f06d0436921a101a1e0d076233040042ca0319d0da086d243420343c1a0e06a4035e29bb98f0044510a8a4a56099810f861cf0fff18b581d801df40f9f0280b1d2826c026bc178eb16108be06c996d789c6829131a6853b0f76824084b88743a3a391b7e06e60717837e863701562096092821d0f12b4048fa4a3150cc3ffc0a4c0f8753680c34c2248307d130921a950d120d2e5829049544bf812f82524125509120b7f102b05ba1238090255122a3718096a06e24467064c180f0401421610fd8527049298cb3189832c213714f242edd533c865115c4a1810c0842edd0ba4065102d7219690c0c6042138c929422a505940be204d4d57ac068a4bdc23458189e49765486650a138c89c74840013618b0cc5a9241a8dae436c21a101a1e0d760687036580b280af755e917a4847702b382d2c1001092888c604638119008ca0efe03c1236c960e2c5bd1c5e900f54872c1c4717a1c6158481c6661bcc4ba0b28af3e080086c9436621a101a2c0d4603451111847d0518820021330099a40ca140c13e70f2d112d241b315945bb8ffa98a9a1d94574085941d7506aa49d909c798a8a2ddc3ff42ddc62821fb208028495432e236f80df40dff07438c50c082c84a44334a1210843c10052b7a125661d48867043701e100fca040042052341d1a1c868a43420343c1a2c06d0036c01b31896c153822489237621b0595599f0594610530e1080304de147d0b2717923120988b312086ef21bc11b7e0dc606df01cc40e408d56164e2bc9105aa1b410da486840687834bc0d2c06a46195054e0906a36b90db08684068781a501a8c0d0e5ce30b27416b15ac022a82ed9586411820c4204cc04e3a35191a8e86a5434201a180d120d4e0355034b809ca451e0b7c8a0261e6519a184c15fa08028bb7462f01d112a24aa6a0e44907f176d06c946cb21a101a1e0694034c914e8647851082caad0f86138caf82ca18ac8200213b1106e275a092a865c42dc9435822021059201e1ba60b28ae820a4a2b06480323a1d1d1c8dbf037301bd81bf4c12e6192c00e1a0e868a4342034581a8c06cc04e3a2719133c58b22248b9c60aaa100648e0224992b923a1e092a865c46fb8397820a885c102e10baf83420343c0d920dae03690aec431acc27d28dc13fe584595c28200226b809c298db420c90358200a2edd0b02a2950b01062613f70d07434521a101a2c0d46036801b302618271e24ccc242558cc26e27fc94414ae71108850315aa984ca2199848cab186122a257421b01a29257e8d16026c125d950a104f892d0482c241a29c85371042e082d0b96176d06c906d71631841b821382054185897ac15d057f432dd6102460e2c625ee20c6a86364627126f85272ef38364a36590d9886840687834580d28069903452c14983204008793a2df83f641c811444c14824841971196c865a432211c4824aa19710ba40ba60334a12910c88517a0ab40ab6055b820180808c0d61b7c86e24372a64c11b7e0dc60373039fc0e8a0e675367065c4340833fc334c4ec034ac1b8922e08dc606fb81d1448ac42f20a4a94f646782f7e08b48459431b21251196e845017a3a127114cc0cd60310012a00a4409c6454f2271d144e050c09a3049546fbaba1824a2c019601030204906a36b91b5e86da434201a181a2c06be036001a68140e129643d721884536085884254b013824a2281c252c87ae43108c0400c6c9b3e4368211240d080d2f06bf8127118ac08a60b2107e5430801f650b322ee346bf21a180da2a3ee0b622f5128ff045817af0c00478bc16644d9282920fca8b7f16c501f650c202f8217c4881585de20cb757f70bf985fce86be46bf21a100d0c0dae03689608865ba35fd0d808684034301b401b5eac7a5fa28494465ba94490c52256042d3018d5163c8590424b01b410ce80cef034201a381a4c06b202910229d11fc09ae146f0494424aa32dd1ffe2fa342e701765170e0b0e54d802c3d187e07ae4447033191b5c8daf434201a180d1806d0036401129224e049607b7a17450b4c2c31045da115408ac04a4437d237d91bf48dbf037081b980dec0e2f0d8821bd01d1c09264a5c8488858f22c7d18ac089f17cd81621111c2c3111770494465ba3ffc0c420c3f0663236b91b5e8684034301a300d8c0d1e0453a125808940b0f42ce0b8e821884cbd0d788d0f0369018d9187ebd1e241a8dae46d7a1a100d0c0d76035f034780d80132f42188184040ac2f6a42e70b0c45ee08b875de50b0e4587a317c111c0590444f88bb824aa2c79163e8c56062f8227c114e85884258822380948903411772f2c03ecabd49241a8dae43422f2f824aa3ffc0b9c05d142eca12c48d04bd400c20b4e20b620b6703f2a3ed95e848c3f021d0184022bc4cbe196e86100997a35d928ba5e0e196eaf2f4342035fc1b5c1dce46632173819cc0629179923718533c860c021d05e0c997c19711cbc074527130d760308010e857b4166455541f9644ee10060b8c19b61b8ca67a31d218ff4a7b26e521e50400467d82a3c0a940a9702a681538241a8dae46d7a1b610db286da434201a181a1e0689068b0345c0d280d46035481af80d9a06d006ab835981b3e0d0e0357036580d50069a16c4abb490ab2055a055b83adc0eec0eef079d01f280fb80fbf07e301f950b7cbbaa098412f2458505d94396a39791b7e0dc6037d037bd60f4428c2ecc26180b322ee345538bb6908622df3203d133b1555289e4140e228843d72371853608b87217904944293029380f808f1742482247d11ac44ee5d462e8742ab02a9c5d86840043a68babc285689c6420c82818081487554423ae0c8200212515d70846204630231c08c8076c0777051e916fc91120800aeaf0a15a27190832040a44238b8305aa84b0a0800aea604e3a10940814882f17100139409d44b0a137c2d78093a92c2824aa19710b8205c2075f83bdc0ef807a107dd01fd00fec0fee5738816f81e3c84c20527017650e5a8e5e46df837181b7c0731039001d044518059944c50401424aab9b508240826022281118128c074d03b203b3c0ed285be17378b9c41d3c84c202cc821fc117e933b08682288912b8b9784e3429384c243a7a5ca28ee703ba83cdc1f2c0fa707d701f610b7c059904c30b97d149c26121e2d2e5d58392d7d138f0e2f438c236fc1b8c0dbe039008a210862228c04e32271d5afa3c5a0800849456de210c45c002e3d423102318118e0464023281db01ddc0efe03c101008125c147a426102df924241005092aa2571703a130816fc2e2f44138105008cc08ce03c003c1c5b401e165c262e16170e013855c22ae0e5c3b162c424aa17c00c3c0bee42c5231ec170e2d40217304d8062b040b05e3c26b9706c1001137c041902052211c5c18b84a1ffc961e4c13874182cc95fc970781f981eacac1a5c1aa8a050b105995c1104f9427b241cd099a13922b54b6320f180791079303c9d1e1c0ed604c32d9682aa0b7b048c4225703c601e441e4c0f27478703b580b7c05990c6fa37180dc4072007332355820021094415a89fa08008b7e0527014941ffc07e607fd81e101eac078507c7a166431be8dc603710373c1ccc2dcd0270a109409b409ae020522f1d0f7c85620417818782b58058a45c38bb6820021005176e8996020c82678132e040a45e3a1ed5108c05fe020b22f7d112e05660473842284e32271d130c2dae56daa29380f0898420800a46216be83c9d0a4c07894267227a8200a12555b3c8827020a0118808cc08ce03c003c1c0f0aad7d02df03b590924859926912d9512310b5f40f180791079303c9d1e1c059955550b7e0200212514c2088c60463811900ed80eee48890f2e03df2166554ec1fb11f9e07ea03bc81f640ef4079e07eb83aec0f9807da16baa61182002247d09208428020e040a8310813342678319e0862225709a601e35243404c205270b58d140e0a0607afa1ee50c420c674839a133425d489e709c30400502b0b549137c0419020521098084812ac44cf02f1d0bfc0c4f0603a325d1d541884099a5eda080084e14212821d90834082f0b16212550be0061e05f72162918ce8c7b05c383158217287b946e3037dc0e0c0e17072f01cf00948ac030bb30400569622a5c0a9a120d46d721a101a8c0d761696856ed667c9450200410015a462ccf4262013140a020522065bab3a8270c1001196e855a055b015e90a020d76435e25e0d0d080d0f06d701b482f7218da1ffe0efa03d103eec26a68501579304005680a1568156c07c802be235d90d080dae090681404196e919f4bdc978382002b391098804c503ccacf3888606948527014980f0c8f2f4280813891a8c941a1a8f2ced42a6848351b5c868406a304e2865ba140409c48d46435221a101a1e0dae03692b1e87ff8b33c1df40f9f166c22afc0af88d764342036b8241a050148852cd502808aee95e7419f819fc054d58a111350da106f606fd2c1e8280accc82e2018f8336c10010928acab423102318118e04640232824d80e9a076c077383bb81dee0efe03c101008125c247b424481308595884311658233ec152e078445272bf992210aee815ee8ad62ffb186358670494465bab14d086215ae1649a1878157e057a49a9a10e410de2bbf4683a14a014ac0684034601aa40d7c06d00633a4ba80b1caf9609288cb7562a2293c0a5005290295029580eb00774079b01f241f3c07d203ea824bc19761353421d021bc1a0e8685434521e290d080686068b026180d2206d0036a0355c0d980bc742ff0b1b1140c07b6426c115b8b2fa33ec152e0faf45bf8293815ac057a42af02af80c8208de0ff385bf14754ac2b07bf211d0191e092742d2a934d175c065149cb2bc926a72c36454b8b0f962241001196e8cc655e4836b90db086840687835d81b2c057c55fe0af794e182f1d2f088d7b468b01a99298c2afc0af88d7646bda1a101a2c0d07035325d695e7235d929421af20b7892120b92507a1bbc86f046df837180df40def4b6307264727236fc0dc20dbe037d037b9609436fc1b8c06e406df037bc0de24e960b7896c658303d9a092a865c452b814b02ac41c244cee8a6e022684f1848fab040248410053434125608008494446b011b0899c17200c8816960a82045605d3012e10b60865149f304a442a09658824aa127414dc82c608008494423e113082b002f1d0ada102a0800849444630231c08c8046504970af803b5432dd0cb8861c061f8331919cc1410530ca19a5153e0bae03220672824a21878205c90ae4254844a83c222dfc48a82444153aa5f54187ea7d2092a865c45c7a9a595ea04d4d5e946fb10c3a5f360800857c4bce0af795432bc78200215f115ee8abf02b02baf8be6a30fd5e2ca9f853862f1e196e8d0e498525ee11a1e0c4e2fb7057c42bd24d4d26148bff2f710cb746bb21af12f068684068781b241b5c06d2031b218795bf42b5d5d6c8159121c2b5881941001092a84a4422b015042cb008bb425c2227908f0082e256b1b1909490400424a23ffc080c080e022081108110c08870222024dc0e980750075783ad81d7c0760476301d980a02adf227e08460422b136682e9015080ca233ea0b905f160d648d66434201a180da006ca06d7963285e3a31388becab1d08622b0a04c30ac0c56908cfb054781528241a876846d7236bd0db0868403430343c0d520d57036003658178eab4b15afa4d41140c04ea43aa226f827b440951b8c06e206f781c801ccc2b54452701d39087423551d750495554e83ae908742b4343a7237792b8e205641331164462782b582c84ad01155c10065562051e559a410e80e9c95e123812ac415940ace90874074e559696fc875d21da12676228846e30acb4c6fc1d5156600bc7558486c9826c018a0270218d6140c135043aa2ac384a467a2a196e8aa7158e02f1d0d928d9643420343c0da006d8031b25ee431ac2edd0bfc2b0b03a7210e81d74902546e30399817be856408fb215a4189e45ca0a64227f431013c38527076882f82b05834201b40827c2939151c815904bc261855fc876842df02dfc1d74843a0e9d061e15750abc80c6c86d1434301aa855e613501571a34183b4413344ebc33ec0a94120d5571a36b926a08684035484ec88b2242b9157e06be4d9f21a101b5c4836176e902546e301b880e400e6605efaab3d241a876846d721a100d7c2ad308570aa7475d429380e9c843a11a08eba831b21b450d0c0d7e085703ae926da855e0b11052255750c3e026693f288b22aaf9187e06364368260153cbc6c844f2e71c61b8c06e254872aa84906a36b91b5e86d8434201a181a1e0d46035f01b001b2c09c644e3aaaa454cc2f1e0b7caa7617ceaa2e55282a9f46a321a910d080d0f036481b482cbe2f1e138c84da2ffb2279099d88a2480f410050e8a947946e3010f80878452e551406364368a1b490d0c0d0f06bf01a90138e85f60b110be704e3a35192cc81a925502063648afa1b490bec45aa17cc0be7089c057c953da2ffc0c0043620c6a9783036922bdd1a1e0c062213063648cfa1b410da48684068781b240d480bc7460309c6831b218d553e60620033b13868603018002c841251196eaa50449b81d9454b40636431aaa7cc0c405e3e0da086d243420343c1afe06c9035202f1d138c86004fb90cb755068a85518de0638031c818e80cc22a1d151002719138e84cc54830401443baa1e8200212510c420636436821b450da4868403430343c1a0e0d2f06a701b080d2406aa034b01af00d8811140205213940850042a02d482bdd4a1891240246216d011be84a8029884ec83522343c8e5421ec20b4265c14bc09c7503f8a17820022719138e84d924a311cb43682a75088842d9c1f5e87cd5277a3719165c100109288cb7446381190126c078114fca1b250d948d96434201a181a1e06d006b301b600c6c86354310232585e3aa7cd0da48d0f0352253192771045865ba18d90c6a862003000313891d42edd16ce07fe43f8293bd533c86540e4ea3038191e503209288cb745e3a31380c0009c646a321a910d080d0f06d7035b8198c852802948a9e820021b410da4868406878341c0d4809c644e3a26d8928c1a9023444452187c04cd21ef0636431aa30f8839c10010d9286cc4342034581a8c0d7603450271915ee994b251b107305e3a18d509b083120cb4a9af196d065a54d58cb683108b0e85dba19710ca20ca644990bb7432e219180c880bdf4328066982eca2e980ba404a44334a4f040c88442e176e8e6603a081969196c8ca6208f065103220669836821b490d080d0f036481a90fafc12510d928d9643420343c0d6c06990892117a832e2a3bd198e290607cb81fa41e760779075d01f641fac05011497a2c980b30295b14b688950477e0cb74364836b8198c8c3f031b21b491a1ea2ae0c18296402ac214b814dc053507afa1f090c42a4160cb88718438d237180dcc07410398019690cf46c260cb8853a054f8150819ec07b9462b0a5010c18065a473fa1d010e828dbf0370837180e0a0e87038401ce432ac89ce0da503d7d0c42063449a486d0824a2817d213c2733031aa12710da08da6445301a100d120d4e06ab035bc09f08a9e429904e4824a21971204a91f306e301d04521805584ae6014e819ec067c03dca19690bb489ae03060397d4da00c560372012710de208a60230a13e5089a0d5646aba3d7d0d0806860593849680da0422a092a8a6e029a812b82a9491f808c3059951f5126e44cb81b251b2c8684068781aa40da00d4f0adca315831a412552676228846e301c600e580e5e085e2176912be05d2416328604593045900b32059807cb81fa41e76077903ec83f585166860c145ea31580c6007b94937232dd0cb886c946cb21a101a1e06b6034c81b60449491240663219a80cd28e8746df837781c1e0e2f039c039fc196ca8c5053b8a9e862f014b80a64053002ac21f094e128c8e0c490cb74280849b90d928d9643420343c0da006d808be8634828088950416a86d0436921a101a1e06c903522612865ba1978197c0cbf0673032e850a6286045930459144fc16643ed416641e76077903ec818a450ee287143060140424dc86c94365236590d080686068781ad80da00dba034c818d144949124030e0188434b48a9e543783d7d192e052e03dca19690e8087414370837180e1006f013849410824a214f84ffe849c434ca4470937414044dac6cb2092886c94365236590d080686068781ad80da00d57034c8353c153c863448bc049c9372a37180dc4070d0713039980e8227c14200a2edd0ab80aba08fd87da8200a2edd4ff88559055d02aec1d6c0eee03ce010400b2a0494431489ca45066924346cb2343c0d32049c429f017404e608e7f43a0a36fc1b8c0de703940395849b4a8310bad27ff0280a82885130243816be8c971391a19e122408dba43430685831aa5ee03658a5bf036821b450da48da6464b81a100d0c0d0f0344834981a9c06ac035901b241b3c06dc0358035f80d480d6f054f214b8500e055853b201ee109ca0a7e0f5626c8832e238bd0e308dbf06e303a1c0e821c540cd30cb742a3019d4d96432dd4fac853a02a302a3814f60cee0677814f84fb08b2613f78184031ac1001092886d0436921a101a1e068e0697835fc0d2c27dc024e22318118e08070befa1231114e0aef0b250400424a22218088816464f9427ce0ab127a41372a37180dc4070d0713039980e829f06092a865c429c0257c8cb419711c5e871a46df81b981d0e07300334a2e5c5db41005176e865c4ae7053344de2866945cb814e0176c872d43972397d1b7e06e1037201bf80e9006f10258272ec08c091be491202f7d085809bb02828329c51fc2c980800849453c621018101c04420443011100c52279703080140431ac1b410da286840343035fc0d920d7e02c822b58178e861e215d27894308014052b0418400800a76513bfa1310098a0501021d0138928d01a920c5227330280810e80c6a97b8036821b450da48da6434201a181a1e0689036481ad40d480d6f04e3a27193ebe0a9e4533a13a4099a226539c506294eb10494465ba27fc2080909e0d9621b41093886740342011e8114c490608008494440782318118e046402328100824b824844280816600b680b671277218d51dec85f0055f81878464486d14369217241b8c06860687837dc1cbc073a03a281d240d1a0d7e06c701a5848ec12320a981124491b863583060490d0cb486ca464b81a181b7419e20a981124434ca96fd1a1e0d962487067853902450836e410010928867846dd236ed0dbc86860687834580d0a069803568359c1a7c049c423d0259d146e848c526da21380a08846c0815059907afa11344bec13c60d4a91fc091906290df6018d50da4a6d14a75065c42e482ed90e5a872e46df81b841d0e07480334a14e00c881cbb2173065c48f9853340cd28b97029c02ed90ab0872d4a37036fc0e2c2a1e279c19721a8c86a44352a1a101a1e0689035601ac81adc0d2e126da2a79091885080a091bec031aa638544ae06d248d0a5d68697a1a650d080d0f06a3034381b2c984a2b9c470208028bb747ff89a110ab80abb07cb03ee80fbc87e103f2017a80f708fb743f3234184c24078c5352a37181bde0e4f04932249d09020472024aa197109488dfa437303a380cd2864402e405a2824aa197118bc0df70383039780e7807450316019a54d28257d43e0a325c0a6c19390e4684a4824a29a2c09cc0f5e52440638434b4049c4252a677824aa9865174c04a445cb8113408e47eca0cb88fff13388997d199e066803fc298484bfaa5d64afe24d4c0b321faa092a8df7070b812910a82045613f7065c47ff81998199c07fa43f8a98481e4c8ffe4683058791cfe8e8646df81b981b7c06fa037c994287ff8992d4cb487d0468307d8832e23ffc4ca28d06034083f980fdc86694f202613930907aa10fe48fee0793a790080343ffc4c822643130903fd91fdc0f27502b25bc824aa98f432e412550cb8a6321310a295c0a5807ce42ac21c611b8c0def130903c59124e88e73b790401424aa19711ffe05c102e103f990fda85d94396a39791b7e0dc606df037bc4c24103d1e3d260f130a298484bfa878852eb24d4c44c61e3649b485412821070d03880141850fc3ffc1e3ea25704e329758b1642edd1ffe0489102b097f50be025fe12eb21fb926a61d8403f422f7d194c18ff0c6f263a4cb8c17c12fd46384178e9a5a4b8b224352e9a325c0c9c97d609f422ee0cb8a5d649a9897613c80066952e0082904bd4a4880f85082e44f50400424aa82901ebe87c2453782678362a04e14252228b809b20df7420523718083010b9463d850d83dd289907e741001138c91a244f5049452d6869684af4849c452f82a79129c094f0253026780a1c85f202fa058a826d01001146e8c07421488fe829b25758697a94050d0892164b582243480323a1d0e8a8e8e46df837180dcc06f606fd09494493c20f845dc14f00c9c0629393d0aae12be014f0196e8629031aa1b410da486840687834980d5806b206bf836b80db806a412c62963d4b2286740ee707719133c142b4503026b83df4690d0b9c93964a781a4345cf07f292c4094f034868b9e4afb0cb742d3095f50ce81dce0ee322818140e07be43daa26b8968c69692bd41001081094c208008504126da1465085023fa176e865c4ec207900347a06694493219140dec8dee437ca36fc0dc206e603860387c1d0c0506065b272742708287e08008494455b02adc0eec0629031aa1b410d080d2f06bf812710ba02c7a0a44142b465ba35190d488684068781ac80da413fd0a330d06080323e3d1d0e87454747236fc1b8c06e6037b01b881bf42526124f064e0fe51409410906d0436921a101a1e0d07036481a9026a60bc7426d09c6820021251118c08c70232011940804092e12772932d241467c024ac12552c3268562080915328a70a7e104181561124c91010e3122cb46e3037bc0e828b6a0ba01a474453018042c941310098a138608008ab6055b83ed90c520b9e31670fff057b22bdd157c2dba173c040042b70301d0b24884e114f0b9e49f70d2f434ca1a101a1e06d006cb1634862701930d21c19711bfe870046df81b841c5e072d03a20156121cc17660ca8604208008494440781020118e04640c70a4e684bd048c926f13b1832e27900315620b24334a37bd0b905f820da086840359014f028d412550cb88df7072f01d14094891b50bb306f646f7236fc0dc20e47072702cdc2d2436fc73fc17c00a020784465ba92684952077144cf08f790d0806b206d7092b8208aa4b60286a1ac10d0c06d1031aa92a897143ffc0be40640031b21b491a1e23f4036205b88821214c00da293b04921248f196f0bb7432e25fb108e80927437b21be51b7e06e6039883a1c1d0c0bdf432807c88e4ec2a3c0a94120d46d7236bd0d08068606af835984710a483142d0544029e0331920848c7e0368a4ec0286430f809a00a5e27e506d0207d0501490505f50a19247a03b5260a00a48236c42cc81de524b89196305024440291090f03c2412550cb88fff062f01765174c05d20252219a50a70066a032202e380ce4858a4312a273cb77c1da948c2a45f454ba2918246a2a5848f41a510d2c8d2e43420343c0d1206c90369035e8daa41255450c197248a48b2648a124441227814891b649135488c1e120ed485241224249700b321de6123c9118207d24430291243c854ba39f82912441855f9161881f21b491a1e06a4035e237b91de85ff50be0243602ce08e1521841ac91acc8684034301b401b5e8f86176e8cb751fea59780c3c0636436821b450da4868403430343c1a9c06c2035501ac00d48142b52012325c481e0bdf4398a76101b7e0ef6437b02d3d124e8b9e023a03319214c1dc60ca0051a44d7014e80a880edf4a19056e40ee28ede46478140825245042080284954c7f8637931d28e960ef2a3da11ed85fb00ee2a3de4342036b847c286d1436921a181a1e068d0358035f81b1c06a40286a2859138e85f202fa031f814bc16ed021c811282c5418d520840629208b0d5f036804918286c325d1ea41b091b0c8684034301b401b5e5fda47a08ca6077b215a82d442edd18bc0bdf4398a76101b7e0ef6437b01cb40e6c0e7f05a7a249d184e05ce065b216842ecc1a100da082d60bfc05dc11d621a100d6406c21153060413260194006e302499124e8df70c8783bd90adc5f8e0da018080c6b19300200a12553020994006e302499124e8df7343104a4447f8416854781528241aa29143c2236b91b5e86d8434201a181a1e0d4606af835d81acc0d9611c582f1d0a3086020a35237b11c2828580ee297ec464b851a84cb02678099a0771476f211d0191e05340493a486c289410c4138e899602fb02678099a057c03b8a3b790ef284740647814d0451891b80a25230904c308b2d1b8c06e206f781c801ccc074111ac2483545228784436c229381a1e22da46cb010c446442f1e4676a3510c31a29685dba896846821dd20b030bb742f802f7d0f088526052701dc50ed4899e11a181de54682843108b3891e892e0459cbfac100526daa25a02b2816010ae2105a0f088cb7518d28b080ef2a2da42188165046440bc74364a1b291b2c868403430343c0da00d66036c018d90c6a8c3f0822a339c19dc146a0be010b9463d8323c0ee2899e0286a81fc4e3c1da94618091e434a234b90d080689036481a94178e89c742f802678214442e60862125c1144077982ff08bed097204c202aa0415128f48df7434a237180d0807844c0821ac915342edd458222cb46e301b881bde0720073301d0417bea2e3517681de52fe21e120ac80784432308968195e8581464b810c409b412bc2fcd22d643c228b080ef2a2b44342035180da022d80493a11c8b15c10c40b288ad60ed4a2cf492e024790d288684115a078483bca1e110c8c225a196d0495432e237dc1cbc0745085e217690b9005c94509228c4547120d5148a1e111b5e8a4e0343035981b0c22b711418ef6824aa8ab832e44cb04e3412550cb886b2036108a941deca2a60c08237181bee0e5e03a2842f12866176a192e60960ad822810b51049549a404cec451089274493237181bee0e5e085e21769095a04b609490b2730c50adf02b802f7d0acc105a0a9c228e241b11421b5d0dae48a1147a8200a21e810fc105a1b8c0e6603a0a26285cb01728218812920adc1824464b9815912d0580831004ec826d026f8178e86400a1d04d9081504014979010f0087c105a080088fa048fa1a511a5c868403448341c0d9206a504e32136409b449ca099c099e0205226d85e3c15d40b3256aa176ea25a0c6f232d90b008581430482fe85efc4a185dbc29d8135c5f8a08008866021b040a8df6230fcbe6c10010d989291468b02198086c4a6617be8c870cd3049447cb81de41d7412720b3247ce092a9ada446f2097111922c9821e48dc60371037bc124e8926511a812552b8e055849be1405824aa12d4414a12920f080faf03ff03fe80f54076803f281fb141ba07f2424aa87890a940a9702a681538241a8dae436c21b690d080d0f068b034d81a8c06d00687036580d34221250f4a4e5424ac10050928a1ea42588586509388dc606eb81bc00e020706070b81c540e300e5e039e01561415421f003df211582cb004b8445da176526fc0480044702e1c0b9009565092a11a4112e404a18ac0c67430f01884178e84d821290495425221be91b7e06f60493a11d03ebe3e3e080284955088086e0094886fa46fb237dd0df88dbf0370837180dc80dde037b038bc0de80e16037103838124e892642ac2239c204604164d22821180858050110dd81ef92142117442b0015a818ac178309a98af684fba139909dc22ee08028494465ba12c42c328dc606eb81bc00e020706070b81c540e300e5e039e03a5c0ab0852e10c1227fc0a00054c03df21ed52cb0045609bf050410bb288bb467302e1c111c089702770105913f68dbe4313036fc0dec09274234886240c648c3f10718cc6824a21b410da286840343034bc1a6e470e080084945055015a8428a07be484f0449d18ac049c436821b450d0806860364836781b5c06aa06bf036dc42b007b543108112409da8a7610afa2e1c0b14841d02fb045d1252a991604db8c07905786c650bb28f8f43350173809a0771a18bc14104537814d019cc0ba70d8ca3e3d40be8b87061f819b518fc0bc742ff018b419f48c97026c0c078200a2edd2cb0045602eca4df8097088bb42e401200424a889702770105913ee89fb4372a13580c4c06080373018d51cce06d045efa1a100be006c906cf036b8322c0c07178f040145dba139840f6089e429ca27dd13f68927441f818200dec8dee46df81b840e180731070f8141817be864a0a23049549ca81005092a84a4437d237d91bee8dfa46df81b841b8c06e606ef01bd80e5a0e2e072b81b881d1c092744932239c204604164423010b041ca08bb503f08188111c0a8743df2176519cc11744893a2e1c40be85600368a30fc8db427fc40fc1efa1b5c86da4342034581a6c069a23870401424aa19713b081e400c55882c90dec8def46df837180df40dff039401d281cbc10f2425221204174c139402eca12e10b9020c30cd3110a0da520be022a022d8082c88e741750bb7432a833e9181e16c2176e8bdf4567967c862782b582c9418d90c6a8c3f3643103d080320620ab104ee0ab11b19429b1a7b820c040a82120109451bc166021e496e848e024420cb0c572437d412550b3218df48e025ba11b8c06e206f784e8d2b8e0dde49be10f3841b840a82cc843c91b8c06e206f781c80124e89264200a125511ce1619020b2129110be06fa457f236fc0b40519234801256092a8480053f113e850b24ec06a3c19710a8420622713065c423a081cd2c32a06a46e3019c40e2a14e6092a84a4437d237d91b7e06e1071381cb41cae819e092a84b60bf01619832e211d00a728cc702e4122d8c80065c8d3621720d3dc32dd198c8dae4b2f21a100da0597e0cb88cdf03388b47824aa32dd093a04a50f90a19f819fc0a9702a687dcd4024078407d781ff81ff407aa03b401f94198c8dae436c21a101a1e0d46068703658406207ec5019a37bd1b8c071802cc86ad836101562124e85992b9d05750fba280553c801e8f100c815613ebe0f8f42388249d0dec8dee46df81b840e180e1f09a98271d138c8996093a828793bf01efa092a84ac04af812b8fd9411c80b921eba124f1f744fcc07ea03fac04720493a1bd91bdc8def437ca36fc0dc20dc6037301bb00e140e470743838dc1c9c07480378039781d0c0b370fefa1255176e865c42e482d190c88064602eca65590cd28bdf454f812b836401f79067b87b2832d414311abe86b0434201a181a0e06c906a39f5f85dba1971393a065845efa7de421301d4a0a2f06698f2007a3c08e4065c4493a1bd91bdc8def437ca36fc0dc20dc60373036f80dd80728037f01d200de00e5e074304f040ab09fba45cb819a53a4c8906398d0401432e2176532ac867c0e5d873c4304673c2124e8dee46f7a1b841b8c06fe072f04f0425842e7c0ad42c7a092a865c4398a1cc93b080dbf037081bd81c5e072d072b86410493c1df80ee2944d49f990458fc3a1cc50e648e664733a36fc0dc20dc6037301bd81c5e072d072b837dc0dca09274c8609268d4fa1bd91bde86f94c7fa36fc1b8c06e6074381c601cbc0e860fbc87ce42ac412550cb8895f029c047102ecc6ad8e0d43ffc1fde07f903b003be80f440f9f07dd83fd9241a8dae436c21a101a1e0d460687036583e640f8742391f5e8fa38400820023ffc124e86f646f7237bd0df086f946df81b841b8c06e40373036f80e620e8706e701bc00e300721074307d040fd0945a09a982f1d138c89c744db1458824aa197131fe9f3902ac214e0095c1ef30cd30bb7432e233d80cd29b8605efa1910e4ec11c40a6a0927437b237b91bde86f946df81b841b8c06e603860387c0e300e860db2855883228669824aa19713d868a9f02560257c0a7004ae0d900249d0dec8dee46f7a1be10df28dbf0370837180dc806e606df01bb00e140e47072b01cc41d0e074a06e701bf81c6e0e4e073d01bc01c8c0e5e039083a180cd29ee74f7ba1664d5b43ffc3de63fda1b0e96640d89040145dba63fd0ca00bdf4309032d917f40bfb021102bfd3be4105a3dc493c1062f011850b04166a166e1ed607ff83fd9176e85d405a3a191817be91000328065a82fc8cb6832e26ad90bb2867a067b82edd168c8b474f2e22fe80cb499404607013f008028598045da15a1102c22be39b49d900f5387aa13d60047202e48249d26d086f646f7236fc0dc20e47037f038dc1c9c0e7a059b964082cc86b840ab09e15353f0cb74d9621938193c59aa1ffe3fda1ffe05a60ec2079003cda89060f47815611fec9e9442380249d1bdc86e1037f019713cfc9cf1067b0669832e276f83c70866945cb9e3b838c276f11b8c047006f78927865ba331922b44fd60c6c86d04368a1a100d0c0d4e08ab236dc215e13923ce685420edf211c0124e86f646f7a36fc1b8c06ec03781e458f1c211c0124e8dee437081bf8f22424990dec8dee46f7a36fc0dc20dc606df01ba00dd80716037f039380e9006f0038c0796c2ac411c8b2041005176e865c42390792919ec066942e6012c13bce0bdf432b018280c120a87444b06fb820b410053c8885420edf22058112c73020cb886694f1c2173091b43a1d31b48dbf048301bd849341005120c05ad39390401432e2773c124c86f646f7237bd0df08dbf0370837180dc80dbe037401c300e2207160394039580e680e87037f038dc1c9c0e7a03a4039781cde04164334a19a83c281e0307ff81fe4f0341664d84432dd1ffe0616061703fbd36109df74593015d40c6486d242ce0343c0d8816da1ffe1e0147cfa6c210b3277de176e9de50efb811c80b981de705efa15c80baa16c214fc141a172e1b0842eca77c408e412c2085c22ee092a89570b20216a83bce164d4324816950ce4858c0ad1111b032405a587ff815d40ae005b042ce011c80b9805b642582361d0d8886840687836b80da40cb74663214043ba217560ac82f7e2c088b2627631c9208030400465ba2ad8156e07c807df01f8828b62c7a196e86c906d701b70178e8cc646270638433c4197119ec76e608028e2f481587188200a19713b400926437b237bd1b7e0dc606df01ca00de00718072303978082c8558433e016c1085c05700d8483178117684604227059a8200a1255120c041646df21b811b7e06e106ef01bd81c5e06ed0493a156112ae054239810fff0e6c03fbc0ff20760077d01e881f3e0fbb02808747c3a7c75ee0e628e664733a36fc1b8c06e6037b037dc0dca650a080284954eac872653ad89cec473fa1d051d0c8dbf06e301b981b7c06f0037c9d5f8200a1255176e9d5b0eae82f7d0e628e6746df81b981bbc06f603728249d37fc249a190e1c380cb11be70ca01a9f824aa75491d0c86e6037c8249d12ae6fee1ffe1d4b4328075150cb4861102ca87e88d4fa19711bde994046e3033d8872c3ffc0ca01a2302ac211c82fd81d27124f049547ff812b4124e86f646f7237bd0df28dbf0370837180dcc070c07438387c0de007180743015613a0c9d08459306d9436f23e1e176e865c467b019f03280865a430305b082380249d0dec8dee46f7a1be51b7e06e106e301b980e1807310743837380dfc0e1f03a401bc00e300e8602ac27410246c849544af0461832e21730334c1255176e865c47ff82c9836ca0f874dbc819a539e80bdf4643872ed196c895e02fd1217832e2727519bc48da172e48da176e89264e328602837b472bce4ec12511a5e06c2024e22e7c2d4c127114ee146a1b7c9a270dc10400431b25f340da4935302052343c099845a636c49c174200a72d5102c04700493a1bd91bdc8def46df81b841b8c06ec074381bf80de0071802ac272fd092a865c46638150832ac895e045788bb832e219a5172e11be09610c87084c067285dba329c0cb48c0e147f065c4e20072c5198e6a8e38a69ca638cb06443933056a02d421b091b0c86840343035d80d0a5eee0cb89c944811a241c1b8c072c072f01d1491fc2e78d21c42d45dbc10590bb290a31b7d065c4334a11c81d0e97e4124f04014e48224183156105a08029c7442161c80832e211c4124e86f646f7236fc0dc2070c07438387c0a0c066943228510824aa71c0124e84ad04ab822ed1bbc86f146df81b901cac0e5f245b0401420b2453424446c8431ac19710dec8def46df837181cac0e87072f123f820022678099c40ca0cb88926437b237bd0df28dbf06e301b981cac0e87072f03a180cd28b9702eca1759194c06440cb10bb745efa6f690e62873247332399d172e0dbf0370837180dcc06f603968395c1bee06e50493a692049342edd0bc81c290ded2321c172e1c380d2b86588df3842600ce4922c0747a1d210e928dbf0370837180df40e7b06f70682c37d2249e092a865c46638698119ec067a02ac21c610e348dc60373037bc0e600927425685d98d708156136106a7e0802849547ff83fbc0ff20760077d01e881f3e0fbb028086ff40ab08e2f438c21c651b7e0dc60372036f81bde06f10493a249908e0095737f9047237951bed082d0401473fa1d051d0c8dbf06e301b981b7c06f0037c81059220622ee0cdc13ca08aa10c237b61006196e8d0e4bc697b884932643c657410051cfe8e8646df81b981b7c0e7b037c81059124c890602410cae821608bb8200a19710cd28e8743a221d151b7e06e106e301bd80e7c06e2081186041124c9823195d0bb7432e23ffc124e86f646f721be10df28dbf037081b900dcc070c038b01cc41d0e06fe070f81c841d0c1bab4593016540fd098ff467b019a5370c0bdf4304818142c0419711ffe1b6507c3a6de40cd2866a07ff86e3d14fc0f7648388173009609b9b0dcc07e885dba63fd370c49c21ffe13530226846f90f6288460310845d10ac0457e0cb88a8744f306e2119bc0658464b9b2c825822238dc24321c0c2432da1ffe044d03d8a2978132e062109fca13b509ca913f0d531a3b3659065c47ff833980a840cf607bb263fc0a42107103f424d4c135c09c646a321a910d080d0f0364836b80da441f6191e05104901850682390249d0dec8dee46f7a36fc0dc20dc6074381bf80e301b550ab11b3c0b1307aa36a717ce0c6d0fff03c203ebc0ffc0ff643f286c21164c1b4334db049545dba3178172e095e0d9da4da84efc197113fe050003df26cd03dac18d90b10915d0da30495432e22e5c12bc06694278a15084e741508089a48620de00709038c022ed13be84fa0ab10494465ba6c840c6a86d04342034bc1b5c06dc024e2696866345a8465bc125509580a6e0493a13990dec8dbf0e0b065c472f01d14218817660cb89a670d3da69b119bc19620dec072d073f8249d0bb285a10cb10c270cb505c90bb31ae80cb90927490d851085dba197135fa8bde0332058792c38961134af0401424aa2edd35de849d087924df11b8c0a9f0d6d237bc09900bd60d4f0926832e26b5035b41ab24d7081561353e86f646f7a41391b7e0dc6033e03a1c9e6c12550e30871a46e301b981bde07302c0b1ab60879258701b8c0def0b1589278200a1255176e865c426401328103e1ab3454f86ad8094890f24b0e01be91bf48dc6032c236fc0dcc06f506f78389819be072d074702499147c066942ed21748244412550958095f26d11aa6024aa129121e4961c037d237180cb08dbf06f781cb4124e85a1176d1aa345cb857389b446a811b8c05c932ad0def02390927824aa1971096804b60d4b2337c0ce217e10cb10c5e0d43a37181bde07410493a19610b4205d94396a36fc0e140e760a15227dc316c197118bc0e17039e01d141d2e09f70334a18b467d410050dc40def277904954d39237181bde0926425a812d80ab093730bb30495438c039780ab0896f0bb3059932f71a6a46e31619832e21c600e8a501e092a87414743237180dcc0718037c9606824aa604132800dc60493a12b4cab414f8d23c3a1d344e1d12092a8e7f43a0a3a191b7e0dc60373036f80df40e56072f01be4124e892642568643c916c174033c431fca2a4100510bc12220c6a8678490206d086df01be82732129208029a31092b065c47ff8325c314018f00d06a333c1d8c07f84c949a14824082418094886fa46fba36fc1b8c06f6037104a1020b436fc0dc2072d072b922d8200a12551c5e871846df837181b7c06fa06f78249d124c88e7020b223fc08e4129232988bfe030085e0c2bf885990bdd87ea8ceaa6760d04c249d33dc249a1ffe1a0547f3234187f743ffc34028f4646830f568ced067b51a0c10064743a1d151d1c8dbf06e301b980dec06e206fd0249d124c990f0c8b07f289cc811c42524676c24ac3ffc1fec865c47ff81a0419fe06694743a1d151d1c8dbf06e301b980dec06e206fd0249d3232249a322e408e1ffe05bc33670fff03fd234187ff42edd196e865c47ff866d917bc066603fd266e4338e0bc74364a1a100da0624e338a161e1ffd0e7f4743236fc0dcc0dbe037d01be4124e89264c87832783f8c14d050fc2df816fe17dc1faf19b047ff866c816f63fda16fc0b7f32f70495432e23ffc331a85c102e103af80f420fe64c94817650e5a8e5e46df837181b7c0def0493a100108028fee4c08263780bfc0fcf45e3a239c0d928416429101a10108c0d4606bb0652c205432dd1ffe197f43a803d19325218e10663219a83304195a0f3d194c464f0632879fc3ffc32e40ff64cbd194c8bee07ec865ba5f700c9a0c9e066321fb10fe4866a3195192532db0dc60493a24991bee643e325219674ca6217f8328e93bb302119500cb18249d329a650232b4195f32990dc6037113a382ff03278326019400ca08fce8ca622ff80c0217832f77065c438c039780e8a0558486705d986fba3718302085fe0c8b18c08200221bc0af8841d138f05fe064f064c03280075e4493a643c49342edd0dec86f946df81b980e620e86301b065c424082e98124c85d9437ca33780dcc0e860cb10bb746df21b951b7e06e6073f8399cc06c1a292f708d1605ff125d87ff8637931d20dc606fb81c600e580e5e0c7f8249d124c990c0c87864583f741200c65c32dd31c20c9e066322f1d187e11b40d930401424aa2418c66c1005092a865c4c7d0105911fe09060252212b4095805d942ac219f02eb41be531f286e6030883a1832d4239c493c2edd0dec86f946df81b980e620e8605efa184832d436b90db08684068781b401b2c13870c6b0bb746df21b951b7e06e6073f8399c250c196a0c9c064d31810599204b07410c082184432d429d827cc1005092a8e8743a2a3a391b7e0dc6037301bd80dc40dfa0493a2499082c8481023804a4824aa19710b3211c04a6685ba12b9c0669424081748a17432dd178e98af4364a339c9fa412510a60100d463f8145414ee050c4237049c831aa1b410d080d7f163d0bc7464fa45a036542b5c57bc12551b7c86e246df837180dec0df70493a249908e4048109490cb7429001554149c05250c4802f1d0d928d9643420343c0da006d8031b218d519ce5ffa08008cb7432e23ffc17fc0602031aa1b410da4868406878341c1a9c0d5606d701a901eac076807f703fec1ffc0ff647c7a1934193c04e144e3233190fe484ce04cb84d4c0cd405ba0205213900fd8884702cc8533413de066943df217482b58176a149c1e120ed498454c2aa2ff80c040635436821b490d080d0f035901a582fbe1462178e86c9436521e110d080686029301a501abe0d6603b8a51e92fbe091e4a1ba26f8bf141e110a4c07714c1c82f1d0d9286ca434201a180d280d660bef851a865ba1368146c86b246b321a100d0c069406af81b401b5e147a431b218d50a920c4e0890850c8683078482cc8371880f41368bf3415b82d44241820b412550cb88df7038081c601cbc07450334a15080ba4108802ac24f0425242d390f0885ce0c08243142ed42edd1ccc074105efa19690bf0196217be8dbf0e631803031b21b410d0806c925c706290bff21b611a1e0d9625c7117d196f0bc74364a36590d080d0f036801b602f7818da0a400a4e03b52497048f429380ed4925c026d119a826d0c078647811d00cb08927474321b9837cc14710a8a28da1b7e1bda193c16a2148c14620e8290c50bb305450547147a844708bb83b417da836c0cc687fd17b582be22bdd15ae483a14ee12721b5c86d843420343c1aec06d006cb059a031ac341d1a1c8684068781b40265a18da0db006cc2c630a6f0ce50d76435e25e0d0d080d0f0364836b80da458c62f7418d626a62bde196e8c3f28b70d074bca0d0e89718c6782ce05df02f3617a30bd5848340c6c919f436822b58888436b90db086840687835d81b2c0af7456b0bc78bcea48351b5c868406bb02afc2be42afc8afc15848fd45e2c187e061e05e3a5e400d928d9643420343c0da006d82efb0cb745e3a36591a1e06d828b70cb74bc2a313817fe0af748bf8d768bc182b5857bc35d90d7886840687836b80da4120d0c6b04004b7505d69241a8dae46d7a1b610d0806860687835d80d7c06d00360034381b2c176305e3a313c15ac0c6742bd22c1c08345a66108e102a0800861e055f8319d0af4858e021301621105e102a08008494465ba3ffc2e30172a031b21b410da286d246d321a100d0c0d0f03448341c1afe06c906cf036b81afc0d8e035e035bc198c86290b9a02f1d157e057a421301029105e058a45c725bb4129e053c153d0400465ba2b580af4841a02052211c084a0592433a0c07820025c81189e063543692343c0d780ad602bd21068b52c32dd2cbc061e066322f1d0d928684036813b18b7f830fc08008cb7431b21b410da286d2434201a181a1e0d070364835f80d9c06bc05e3a2afc0af484260205220bc0832058a466b8bee8627818d52b5a1b42203c91c046e3011c80dc40def0a0f15e1824a229dc14ec049c42728112427641251129c112a09288fff02550b8e854b81520b73440792202249a080096b9441781068083216cb031aa1b410da286d2434201a181a1e06c906bf01b380daa06bc02bd22b58178e861e065ba2fb90b148cd7029086428627818a42d7e06364368a1b490d0c0d0f06bf01af00af4858e0b1116bd030f0bc7865ba36591a1e06d822fb16b646bb2599035e410012d50057a4213010291a0e8d0e434521a101a1e0d16036801b600d9858ca15dc0abf0b4ba32dd187e0b070b4fa313c0c5259aa08008635436821a101a0e0d7f02052211c2c8410010c6c86d04368a1a100d0c0d0706bf81b241b3c0dae036a836dc08148bc7442381094189e0c07465ba16410b248b06033a033190cda8521190d040145dba249d0dec8dee46f7a36fc0dc20dc606df01cc41b9c0714038c0105917be8558488b04228b2f0cc682920f2782be2491457bc2f1d189c331a0d080d0f0364836b80da458ca189e18d61b5c86d843420343c0da00d9621f3049545dba3178174e096e0a0801398a0142edd0cb88c76031e0b478200a2edd18bc041645efa14140c2816430543a26ec51fc26e8086089f6182f040145dba2d1d168c8bfa0b1b812c108400b160ad1065c466f814d464b42f1d189c18d60c6a8cb743148313c198c9042178f04da178f04954b0c812910df48dfa46df81b980e5a0e8e05db2587c2ed4189867d4579432e42edd2c261972092a8e7f4b0890f38200a1b881bde09264493a23fc81d431d818ee1962092a87414743237180dcc0e5e037c81769096c249a2758331a195c196226de249a205a249e092a895704af0249d176c90c51bdf05c9176d0dc60e83049545dba17b00bda0ffb43c8a341816fe101e46e301b881bde09264493a4e8d2b9c0dde4378a36fc0dc806fa072f84db8252417200b420669433d065889d18926824aa2edd179e0bd607ab23c391a0c05bc0812a47011b8c047206f78507823ae09264230212d02524125512ae51220cb89479086795b486df837789d1c125523808926425604e8d0cb886f1487221b900ce244121b7c06fa2011055a055b057a82002125109da89d6422104e589f60156124a08719422a81b90a24c35d9226a4d4e0e5a900f28dd040145dba409523e614cd06e301b881c4c071e039001c901c9e0e66073f01d042ab695854a8d01005176e865c4334a15080ab08a6e08720118108c293f0422a8277809dc04c8026502f3c17ac14f10f3d0495432e255d52ae8066942a10156123d40535025221be91b7e072d02ed219e8191e19622ac0952a0200a2edd18bc05c8032202ed90e5c8e5f4a3721b840dc8040c05e7837580e72074803788189428bc47de092a865c4334a15082aa61562092a865c4a8f054b40cd2854202ac255142a94872e472fa1b840dc807140378814e5095c1186092a8bb642ed2257c174e5432092a91ea029a8129121c806fa48f1811851b7e0b37037501cb4176c840145dba2e3c113c840c041f010800b48864a05efa4db43f643d58a3dc18300b024466092a85ca05db21cb51cbe8dbf037201be80de204604230a115889641005176e89cf0a8ba542d131e04c929cf065c4334a15080ab085342a0d06e102640132417ac0e16073b91f98a4104a48a3704fc1176c8dde481994638200a2edd2934898f0264013240994081f05e782f580f3c879545bb040951b8c0e26038f039f80e8214f11ead14e729b5065c4683047cc299a14e70334a53680a8414c0051f14c6824aa29bc0b9013ec05db21cb50e5c8dbf037081be80e1004a4422689df824aa19710cd2854202e9015610bb48a6e0396a43901b7e0460437d13b48743a3a391b7e06e606ef01cb41bf4406e0ae811f64563852d80cb08cae432e215080cf2067a027e2176921461c2a0cb88a7e0329140d824aa31780c880b3f05db21cb50e5c8e5f46df81b840dc806fa038401ce40de2062402302118509e08456025704a483420343c0d9206d2031b218d50c3c4b8e28f210060a4a22dd816ee1fb211f428de092a865c4812a47cc28fc0dc60334a1b880a84146e02ac22ed90bb4895f05d384390094893f0037d214e51b7e389e16ec1f66204a8dc60371051b89ffc50ec3b543a1d0e8a8e8e46df837180dcc0dde0371037e89d5c343c0d3244920e5a8e5f46df81b900df406f12757062906879404856382e3c2c6c1cb45db412550cb88b97033884fb0252414e0a0a41a101b5c0629198d135304cf09c78267040a83420353809c84ff20b8819b6196e8d5606d7033190c540a7b09f10400424a2231808c814320de21182095a139b08c304720a0f0480423041cc51b7e1cda27fc8ddf488421b84172c044e27890400424a22318118e123a0a920917142d05da45db22e9895441001092888c602320a1682522176921461bea0a0213860cb88e8703a513e889f821bc5283c86e402e4910489aea2e988b84407922744fc20de290e443720172088241a100d0c141343580297c11ac285a172e19ca09288d2f03591403832e21c600e8a13cf0ab1070d07130141451f436fc1c5e15620cd28a860ab110f31c5f06d20c6b1331093909fb44fba1820316417205db44fe0200c339c31ac32dd1aac0dae273b062127e504604230a11548cbc36b922a618d6273c36ba0c6c918013ad0401423024da408aa105a0a82045602ac24dc4230433e8334c32dd26a284e146a32351d0d08068606ab036b80d54139c0663214c8997419710dec8def46df837181bfe0e87038c012e10ab08ba70537866983a2846d485e412551b7c86e246df837181c5e10bc44af8558837f04b08355240dc31b412550cb8895f029c047602ecc40e8493c37186fbc10050ab085340273027ed085a13f208ac12920a6c19a60d0c351e0c5218d60d0c1ac20802885e021604fe861f86368200a125508c08461422a811588dd42499124e84014230211850858083e082d06841abf0cc6431510958378a466c5db41005124c8927447f900b84b7812550cb884b50543024990dec8def46df837181d0e0e5e0334a17202ecc2ff85e3c331921502f1e0bf42f7e1ebe85340f8506d0489489ef84230416847f822b825c4125521e48dc606f782499096c04b502ed215610e6086e60e350719437206f1825a8558825b05da85dba2bf90c0c16060bf81892112e1186124e91012179049546df21b891b7e0dc606ef037dc08c2844d09490495432e21b8922e08dc602e9037dc0e8a10bc48da84a48200221bc96b4281c3ca4281c7534281c76f44af028c4281c3d641001086404350815110f24dd06f646f7a1be51b7e0dc6037301cc41d0e0e5e0743128b85c3858a831084ec83000bc7871f21c810e428dbf06e301b900e620e87072f01d08945c11e814ee14620c202bda0c40275a0db048360c0018d6080084014306049b90d9286cc4342034580d28068a0205220b8082c92cb42d8816f80b72091f447d0fce8683a34390d1486840687834581a8c06d0036c01b30138e920d05e3a2f9c31b4341d1a1c868a43420343c1a2c06d0036c01b30241a43e61c5e8718438d236fc1b8c06e6039883a1c0e820730251708df09190c2e18cf09c6487a8c6785dba1b95259686e60309018441cce2f7e09e804cd13ad0cb746632188013ac8c6642668313c5e3c339c28d410010bc2076503c084a6108148a7604d701a15259e86861acd043408150400468384ab90848102a099a138625860cb7431c018e828cc11f824e436f90dc4917046df837181cfe074508e410bc88cc86b285030281c7abc28183c441001081492ab0d0b06b246b321a100d0c0d460365049b84e3410291a0e8d0e43420343c0d280699226906ac03590141028c41a181aae456e099a41ce094885d2236b06841b0f0cb74683a34390d080d0f035b01b400d3206d8089204834940c122828d41a28205428187bd428187bbc28187b7c49f8200444a46a3423dc2054371885cc1b2524da8684046b919e8215040a88fe06a585dba16f8176c85da48e4218440c242f7e16fe08e6124f0dbf1bf70a9e4633214c888ec341c235c102a1a5e869943420343c1a8c0d0e04e32100109b0108005e3a46882054329c5efc30f85e3c1838912c12510d928d9643420343c0d280699249304004433010d808149174434521838183e0d1603660bc7821d076a821d078a865ba1b251b2c8684068781b400db0104008c190ad8266040a82ac238bd0e328dbf0372046f80de2118609389124047b091f82f9063685f302ffc5e3c30780c1a2f1e0d3a259e18ac1eda0cd28b97245b11000cb50dbf039b0c2784e3233192262351a22a634be112c12c2176e865c43290329c0cd28bdf43a2a3718733417582ecc19711b7c86e246df837181d1e074522f70c1f178f065c485e22ed91b8c072d485ca36fc0c8a0e870cd3107e1bdd0b7f02df078d88da84b082fc8422824aa19710948896e05d3811790cd285ca113d056008150cb7433f107486d721b610d080d0f06a3044510998271e0d081b720cb0851d0a2104954252237d90dc206ed115f06891a5d05be23ed0ad70815062c09f9119b0de3089e08c31025457f23718390438bd0e32871a46df81b900dcc06fa037881cc080dc1255093a0456023021bc521c886e42385065c437d237e91b7e06e6071781cb41d1c055842ed214d80ba419a618bc06fa46fd236fc0dcc072d039b039fc1d1c05da45db2309c8e44188431b418840da418da0cb88cb6432d233780cf419a612ac12720e3205360ab10927488090258200a12551b7c06fa020b22258252436f91b7e387a22ba162a172e19a622a618da12f62a7a115e117a092884bc04bb049c8200232dd1aac06c905e3a41cc0c30114009f10cb7430b030b863342cec5634267c4e3c343c35241724252443f031b41a5024842dd80aca2bfa0dc8397e2294247a0d080d46138d044c082d0bb64852066982ed22e98252412550cb88a7f02a0012910cd28dfa43730e8e820021314098c0e9f08922315821541a620c40331a09da8c66481b86aa8342036b8187e331a0d0845060ce419a609388a7a153d1125045304f8861f866d889c8a9e820024284205418d5207216421b7c86e246df837180e5a074520910d0f035209c7834306d6869721a240d4a271e1ffe0eba42cc876082ca818780af890fb0c6d06861afd047609490c5613dd0cb74315041cd2150331a1aac06c9083984f8834206d0824a232dd0a520a5613dd1124092106e0437086f483710416869721a240d4a271a080089d744eb220d80a9212420d081a521a8c271e109c27ba0d08353a09488558486306fa823d049c86e306e2827a89c686bda34580d4c271e0d08341e2248247e08148479093906841b5d040a447b011a824e41a186d7c11382524343c0da4449e0d08355a0d0c361a18ac05940c6b04e809c9049444bb812e824e433586634100110ce086e0815062a198d0d0f1b2d0bb745fb9117830807ec888686d285fd067284d38269829cc10011a1c06a40840040a85e3a1a10364c2a5c31ac343c34b41a103594311c3394343c0d48271a0de290e44372017281cbe2eda0858249a0968117a1b8c37be176e860503020cfa842b8460857ba1b491a1e1af2207c2f1e0a90271e138e863643522343c369440cc252412550cb88df7038c039780e8a10bc42522176912de0ba702ac219c4334c1c602ac412550cb88dde4378a36fc0dc806fa07438397c0948866945d385da857ba27191af68d160d4d0495432e219e8218619a61b8c1bc20a8419a60cf819a6092a865c45d3825bc0cd285584743a36fc717c371872f42e9c334c3a1d1d1c8dbf0373037781bf410b3117f0e5e03a2840185db42edd1ccc074105efa19610c0a32da12dc129209288a9e4259048c8299066d855f8588865ba410020e818da0d0c0d5713dd0d96468786d882980a168643066d8743a36fc396c323c3b8c32dd1a0e909b20e30cb74697a419d0d0806160617100e85dba2fbc17ec32da14f627ba20800635483c22a3c1b5e86d9434301a241aae06a8206d0daf0820107d824082a1825c41001200a12521d1c19a618ce84f8431084e484d789c68370872e83708e1f865ba41e1185c107348210cc6865ba319d0c6a8616067f0cc6865ba30b882c432dd1a0e8d0e434521a101a1e0d16036801b600d984176196e8d2f434ca1a690d080d0f068b01b401b2c06da08200331919fc1042031aa18a05e3c12511ffe0f9f0939049544bf0130025241251208c32de18ac18d60dec8def46df837181d0e0e5e080305da83230bdf8330849c824a232dd126c331a19fc061d0c6d067e03150635830f063684932249d120c08e7082d06d043420d7f834306d1827209ee8229040a86ef236fc37d42f1d081486cc468b068a830f0b0e82568bb6830f0c6786df837181b7c0def020b2241849341d14200c407a080286e206f7810590904249a0de00df7072f0118508c0849542ed22ed912dc095e09490d7f434206be8493a10590dec8dbf1b7d06d018cf053002908a9e847304168310014c8276c129108a8105a200219720814849c46872343c34cc1a000d0419a6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19203 23298 == neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19203 23298 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 65, 77, 79, 90, 99, 113, 120, 145, 168, 193, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b45 b49 b56 b60 b72 b84 b96 b103 b106
