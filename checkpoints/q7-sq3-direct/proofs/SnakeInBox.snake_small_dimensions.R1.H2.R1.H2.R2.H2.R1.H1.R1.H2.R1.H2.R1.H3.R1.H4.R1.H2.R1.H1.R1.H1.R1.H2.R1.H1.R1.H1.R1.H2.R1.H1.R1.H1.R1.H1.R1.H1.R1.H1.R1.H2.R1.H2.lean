import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 84122371432583) (leaf 92918464454791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 100615985488007)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023593) (leaf 94300641405253634983526424))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 128107668906121)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 122609573945543) (leaf 131405666967751))) (.fork (leaf 131406606508239) (.fork (leaf 122609439695047) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 51132995510293))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 52232641470535)))) (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701855) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 141303956283625) (leaf 136905641238745)))) (.fork (.fork (leaf 141303956185305) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4325689))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4473299) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4456937)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x61c6454303ad80eec0f3a03cf01f540fb80fbf3106214500a2a05160517028bc0acc53a44493a19a9af4c61c6454701e780fac07e03106214500a2a0a2e02b301ee91ebed84102d902d9816ce0fb643eca3ebd08d808be0473237dd0df88dfa43790379c0dea073930f4238b80e22128e9f3b61c6454303ad80eec0f3a03cf01f540fb80fbf30ed166c9c3ee61c6454303ad80eec0f3a03cf01f540fb80fbfb1bf61c645b301f65c3e484490f1b61c643c6a2e9caf4c61c643ae03bbc0f3c07d603f037e88200a249d0cd4e1c64547815200eb80eef03cf01f580de207190417a27195b455e98c38c8a86075b01d701dde0f3a03cf01f580fb80fbf03f0156e90f1a8b6605b381f651f5e8ba70224b7e88200a2f7dc30a882e04c38263c099004c9026501d481d4e076e076f83cec1e7e0f4e07a783d5c0f580410020882fdc17f6607f2da5225e835e287884350a35190d48868c068f81a480dc406da06ed81508c3388449022416ca879755e98c32685b205b381e85501c53cc079726b4debb586241e5c851c30c6230f841a6618b0f4335a3930f280e1de7bb508d69900686b460a37926704014493b8521104c0414044b8227c08a0094f074f03a981d6e075e03b303b581dae081f0250981fcc2d0886e30b7211243a841d8116ce55ba19539629108901d56c2ba55ba03a821508c2bc8ba730b02275aa0bd5e98a84c1d56b45f68de0b640b6605b383b1d0ec4876043a822f7daf4c098605d3811c91bee8dfa57f921bc80dea0589039c8393c754a1806c28a8ef603f45b6c85ef219a5af4c610142fb02fb8191e06480325019b819bc076903c201e180ffc610b3097a25f80b68572b4437032eebc2d84610aca1af143ca21a851a8c868c068f81b441a3c611e443718444554a844903f8a2d9d93841508b47c07f1506b01fd9c01e1fea0ff4e00f03fb22d985acee1113086879483ca2aa95089206250fe305422d1f2184abd3014500a2a0a2e02b301f011edcda7c2c2081506947d837cc1f08a2e02b3181fdbcfa078107fd97f787ef583c10b640b6602da03b681e4c07916ff78790ac55979f4c1d6079203c658dd820022f79af4c040d026201314098c0751076d83b780f3807a5b0eb04014493b82b908ec047a047b012980e9c0ede077701de80f020f0e303f95e98130c60bb42d902d9816ce0efb43be211240a840ba7048f21c051c0e8704437901bd81bde073903a401ca01d1eeadeab7405423059982d40ef8d972a5770ba72c95db548437011240890077c596b87718335232ec0a84609c467381da80f0a0f5607df03f5c1ff6607f02371827516cc0ff670078feeaadd543d823702618c0fc85d503b281e000f4c0fb707e7181fcc10889d6304522d9816ce0fdf422482e9eda9556e8c10e8ba7b6a90fdf6d17a21b996bc1ed5aba8da7c05b3956ead1bc159ad7bd6fccc0745ff245b3981d50acc5af743d281f9b021c100117bcd7a6302821314098c0751076d81e700f4a04040407964f50f2caa9104bd8158435e2851c0350a1a890d18068e034a81b200d3206b4043d0af10c0a88c3e2c2784558797c2c990af207a270078f47b01f981240ee0075407af01ed0ab7568c2124ce0433022a24ee95dd5e989a0b5756124c866942eb02ebaeb1d5e981d74077807d381f9aff842f79af4c09d605171803912f604be056381594550c602945f783ae81f4e07e62acb22d9eadd4100117bce012300f21310098a0751076d81e7013b6a4ba35e3601c70080ebfb00a216c816cc0b6707d703f6d0fdcdd22b993559565500fae83d283f7916cf2a820b6d7fbebaf857a62ed397ffdc010d970ab2d59bd2feb166681dee5ff342d902d980fdcdfaa1fb704006ffe2205acded65c01f5c07e1077b97fcd0b640b6603f7379687edd5e9a9664a1e0b1f61ecaab841ec20b405f55429d01594157e05622feea1d900f4a07e607fd03fec0f24dbf307ef22d9c55bb3026b4f81ed2bfa2875a03ce03e9c0fbc0fbe03c622618b7e65d9747d722d9ec414100117bcd7a62fdf22b9815ce057505f783ae80ef00fd607eb81014081005f42ae101ec10f1cdf54ab2d5fba43b481da8bcaa3a7eaf4c5faf2fd5a3d58b27adda7690e81e5914ee053c2fbe0f0fabd30323c0f288986bcc30cbb2fd097e89bf4c4f58b7a1058e2df9b704d18ae3dbebcfb528aaf4c09d6053b814f0bed8df7c03ca83c59b47cde95022288329088006f146f321bd11bdcade643790379c0dea0def02cc82cbc0b2c0df7038601c581c7e073c070f01cf81c1c071403a5039dc2fc17bba17be866a44c301124b7e68ba703260193435788fa6424413e9d9f4485690379038e8537d5e98b45ede7e44c30a9b90de28de6437a21bc81bce06f50384838fc1c2e0e0e03a51670916ce07ce43e321fc82fc00a377fcd5d76bea70b67a5a70cbb2f3397a410b1c5ece2fa621e56f4ac1e500f1c040045ef35e98be7284c40262813181db6079c03d283d580808080f05f3164f5a43a52140f2d5ee62f88a100517be866a432015e98192e064c02fe033981ede8541028e0315c08943da20919b3b18a8724e9c06fba1bf109e8866543790379c15b40e5e03a1038b8117c1d084235010d4138c0b3744f7831fc7b34281eb4f85f0c456d829fc7b457b42af4c5a3e422288329088006f146f321bd11bdc86f206f381bd41bde0df7038601c581c7e073c070f01cf81c1c071403a5039dc2fc010732f780b79aef9c2cbc0b2c09276bd3028dc117c24136f70a235c7e4412a213ac0a371ed117b480f2b7afe17be866a6bd317b4d117c0a9e15368a9c80ae2a4e84300a273c1a1e0d0e0c3d57a665650a7f03ca95e98bd8b4b1e0800840a03b5169f0bd2a0a371ed117afd14ff4b0a088a20ca422001bc50de40df77b4957a62d1f21114419484400378a37990de88dee43790379c0dea0def06fb81c300e2c0e3f039e038780e7c074a073b85f8020e65ea516f332b285efa19a9af4c05960597822f86564aa72054f0a9b40ae2a4e84300a343c1a1c0ab76687056e026101300b47c84457b375e7f42b702b78365ade8943b4979f475fc2f79af4c0f1f45b3979f55ace85f6064781e105788ece6bcf80f1f45b3d8ac85ef217a0af4c05f6064781da40f0807f15d99aece5187c0541028e0a01910dc2a775597a1bc50de4073402dd325babd3026180a845e5a464781da4b7e63b3343f8a30f80c4a0f6e5552a80f8493379451276049e03b516fcc1d7e8b672c4adcb885efa19a9baf85e2b422482e9cb7e68c97032601e141eac0fbe07eb8eaa0b6fc5e3e461f0315cbc743dbe0802dc1e459d2160509755e989f3c8df746fd21bc80dea0705070301d1857bc293a033323e991f2c8adf7e3509266ed2a2758bb4e5e1f43ba83e9c125c049a07d72aa1816cec9b6bc3ad9700fc35a2f44370221c10fc2a6e4378a37990de886f206f381bd41bee0709038601c581cfc0744070b838380e285df2180b0d0c4b95c0927477b9774cbb705dfa0567377f4bbc976c612ce0aae0d1ebb2f82a497794bb6289672efa288deef0d5e98146ecaca091a048e2ce122d9c1dee5dd32eee21524bbca5db16ef0a1b51a0c376e2124e84a902542235edaac259c178e2fe64d1e8ca6c2f65772c159cddb145570259c3eee07bc4d1e81468473c1b051b0c868c068f8345c0db006ae0d69dbb18493a12a4177604a8446b976f535a686d8434601b040da80ace42f622a9d62cd76e00bd885e2025e215a5209c1b510dac868c068f8345c0db006aeb7630926449faaa180d428d4643460347c0d580d1e036d5bb183d022d9ec9ed5e98bb408f5603cb34876c9ed5e98bb2e5d896ebfb76650ef00fd7ab855bd045b3cf518493219a5af4c0a8702a2015140a8c077507d383ef8125c049a0336102007af5760d0890287843d801dc016ced0eabafed92b43c283f5ed1bc1ec90f600770b46107a503f303fecb7e60fde45b3d7ee8493219a512f4097b025f01584158e5d6142eb02eb80f4a07e607fd03fec0f2485422df983f7916ce536d55558bd78493219a5ba9c854502a301d680eea079c07d381f781f7c066c03c635e980a845bf3253283eb9b3343d7a17bc86696bd317325ba5485f605f70323c0c900c9603b481e100f2890aa4350a35190d180d1f035c0347841280ba703f8a2d9c654a0f6e55528147065be20a4194f13b1809eab2a004cb029183e54100119765d2242050205850460ebf45b3d78eabd3173890a840ba605d39745cb806aa9107ab01e590a3948860800892645ef2aa18ba1c84c4026283b6c7b26276e124cd7a62add22d9c1dee07e103f9024fd0d428d4643460347c0d580d1e036d16ec4146e123346fba1bf11bf48dfb43790379c0dea06f603828389c1c6c074806ff038b80e5a0e06039105f80b2ead7a6051f941480a3c07ce445f0fc89feac2499b1568f0f03b601e380f2a0b67049fb52891e3e86a146a3370580d180d1f0356034780db45cca2d1f229fc0a7c0f1668290f1784375ba3ae54032ecb97e58ab478783a7c16ce5ca92a513705adfe41508b96c5cb82e5496ff1187c5c1eb81f076a2df9dc008200372b50814081603b516fcc550c0ebf45b3d36dae5496ff1187c5c1e550d0578b90d0bde4334a17d817dc0c8f0324032580ed2078403ca242a90d428d4643460347c0d5806b80364034780a845bf303f8a2d9cb91eaa8680ff57a607b72aa940a3832df1ad8882900924a99c439b0400449322f79b8ea84c4026283b6c1eac0f0f449fa15080d42dbf3034601ab0b79eaa8613b7092645ef35e98ab748b6705eb170b50b025c542a5121db00f1c07952e0b02758127edb6f4350a351910dc044003460347c9d6c869e035601b440db40c1f04efa17e10c10099e9f5704004200a249917be866a422481508b47c8c97032601e141fae5b7e1d54024fd105e86a146a32213c08d4058a03460347c167486ac068f030f818ae040e47b7a83c109b44fa90d14a3e99090c505207cb228dd951c24991e3e8ef703f081508127edbd04350a3519550c068c068f81ab01a3c06dab77f0bdf43352150808925bf3459da325c0c996dfa124c876c03c7333fac788acc4a944a921b47d57a61543163c4b8005c0347ab01e591e1eaa91028e0d6c4a0561246ab748b6703f0dbd0820021028102c4f581d7f04006df92205c0f0a076c6add2150816ce0ef74224da3e82002249917bcd7a6049fa1a851a8c868c068f81ab01a3c06da2deda2fbc1fae0405020401e39ab8455ba42a10403916cf565ab79458f12de7956e916ce54a2543c16f41b47c8f6f462ba92183f954a9abd303d580f2caa91028e39cd820022f7913ac5bc44262013144edd56e916ce5ba90fcd03c7db7620a37194f048cd1bee8dfa437901bd40e0a0e06149d0af780f8cd0520f9d086e15372277913be86f16da701bc8b7381ef2b70e858a2dcd96dbd10dc044910652277913be86f16da701bc80f148df76739040145efa19a9af4c0c97032601e55089205421d54020bd11745b7e051b93e9c46eeabbf07d321200a0a4f66617be866a6dbca325c0c980795422481508166c8728674e21bd815be0e8e0ccd57a62db7a83290de28dee4379037bc0e4c0e770839859aabd31461d15b7464a08028bdf42b9015d815dc0ebb03bc83cf80fa80fcf03f616d6d0acc0f1e6a4d366e516cd6d5ab5ee545b6cdca2d981e3c8ba760110a374827044902a1596fabd301fa00fe8b7e81e4d040045ef226dc09b93ee608028bdf44c38263c099004c903a903a9c0edc0edf079d83cfc1e9e04102d8803cb9b6505b2a69f1216c816cc07a447a321e21501c3b6104c3028dcb626cf9e454f01545eaac1e850c4af64215b6056e056b14f8916cc07a447a3324cd7a5eafb057c6a11887b20853e0d69a19081e6e86d944db01a380d6880e6124ebd2f42503d9284eb16be50b1c05410493a80e00a3804f2470fa1c450de406f50382837e8365a53e242d902d9808e887a447a32235c757212a20f428b67a577040145efa14500a2a0a2e051781580158c5ad444c38263c099004c903a903a9c0edc0edf079d83cfc1e9e0f2e43cc301d8b5b607a145b3962910a81261e0b1c044a0279215b80a8058e145b349338200a249db5848416023b012900e9c0ede077701de81e1c07716d61a11280a82592b45d38edaad23877c8493219a5af4c5aaa42a2815180eb40eb703ba81e701f4e07d407db83ef8125c049a033603d79b4f80fae45b38150466144080b14957a62d5123a981e7c07a607ab01e59a43b637aaf4c5a9942b903ae80ebc0fce07eb81ec1ab816392080289276bd316a1108280897044f811401d3c0ed703aaa3ab90a825a85422514ee50b6408e646fba4b190155691c3b0569d11d76076503b501d510eacda7c02a0da7babd358bfabd303afd16ce587455e20cc2808914a36b08257a6065d9699d0a82054215c481dc01ede07b12c75a2d9ca58e1eca17be866a6d2da2ffc19ce078507b7b6978b48e1fca18ae53b945b33a558200a2f7db49a8576057701de40fd007b16d272315ca7420fc745b353b9ad2387e2abd3169190f0007b5681d963ed16cf4ee6af4c5a3e2d1da1dc11deeb30a240e02d9ec3a55e980b1c503ba32d5a392d1807b2abd3168c2948d66e4b3645a3003b001fc81fbe0cbba9530b67b1f909d60517166f9b454d99a1f5f59c242d902d9816ce05b403f723f6d0ec007f207ef83afc1dee07e202dd167a935a686210623832180c8406d8436ca1b690d18068e068f81b500ddc06f006a301bb01e3e89860493a19a5af4c5975451b822f89f3cafe428d0a37dd0df88dfb45dd82ee89f7605e903790379c0dec10a6466fa1a151c4e0748071701c8812ce06590bf0012a17e441f3ab2ea8a3f029e16795130c3c7e124e85e82bd3028dc117c4f9e57f20fc681bee86fc46fd237ed0f9c86f206f381bd40dec0e27071b01d201bfc0e2e0396838180e6a0722028f05f807e443fd5025421751156c08d702453b28ac4a81d801d7e0ef7a7cb59bc6ccd0ebfacdc966ddb3343bde0fc48b67a93559b22cd823f7d16ce062575830faf45b3d8df827c011b8b334076003f903c7d130c59766bd30fe8535a686da468f83518b34085b6b33d0fdb45b32a6f82d0166681fbe5999b2ed0b67a5db57a6078fb65d5117c0a3704c3041ac08eaafe41fd0a37e968849ad343108311c190c06f5036c21b650db48e06034601a381a3e049155ef01b500ddc0d4f06c78369c1a8c048203e7346728d0d65c03f755e980f8ccc0d1e3f077c451702d9ec4ac1638b28059442ca0a16c816cc596757ba0eda8493a19a9af4c519642ec82ed80ff087f457e2828dcaf4c59514627041cd0e7286f20396022f8af4c08e642d4a11aa75b41005af4c53ea4393239390de40de7037881cb4117c08e642d4a11a8d87d5e980baa0781a07d593db27757a603bd03f3a8cb41d440f394a16b270877145175931abd3146590eca078007db81ed5145d505e08ec074e076f03bb80ef40781a82f092744eb16499094a051cb1df5914454303ad80eec0f3a03ea81f70b1bed7a602d902d9816ce0fb643eca3ebd18ae051c2693cfb8abd3032eca076046e2c7da2d9cb158d8730493219a5af4c58ff4543815100a8a054603ad01dd40f380fa707dbcf6bac6f15fb51d75635aa7733ca6af4c0fdf290f03afc1fbc0fae03f0814709ec28515a523054102a107898493b5e98094c574e0ee358e72c72163850f3d637eb158d89b03ead8df82b903cfc0fab635ab1bad3b9a7c553b9a81d0751a50b0e9f2c68a2758145c549a2c6b01db2a0bd5e980ebc077803bd03f3ab0fd5e98b190857203af01de00ef40fce07eb94af43d855e98b17cd3b9423b03a780ef2078503b823bdd089540ee0802d49a2c57362d9104c075542a08112aa19d5e98b15ed3e3423b01e000f0a05419d1f0770a6cf0760077bd38682c758a482b303a7c1e3c0f0f03c601e480f1156eab0e658972c4d961d00f60079603b801d501ebd4b46130e0752079d83cfec24c28b80f10040045ef35e98b1048572057302b9c0aea0bef075d01d780ef0077a07d383f381fae04050204017d2969c100117bcd7a62976a1310098a04c603a883a981db60ede03ce03cf80f4d49de13ad61c60f4a07e6afdd57a6028e161890eb40eb7077701f501f6e0fbe281b334150a0c05412c170cc28bef41001af4c584d420502058112e074e075d81d940ed4536d695da1504187c051503ab2af106614582e2bd30a13294655e98a50a584942b95847a95da1db29dcc1d780ef0077a07e703f5ca533570aafbe858e05b3960d4b05c898703a901db81e760f3f07a703d5e9dcc2a181d6c0776079d01f540fb80fbfa77357ec422416068b05087ec03ff5813ac10a15c81d760779079f01f501f9f4dcab02685d503b281e000f4c0fb707e75370844b83a781d4c0eb703af01d981dad4ee6afee580a423b01d381dbc0eee03bd01e040f0d4dc2afe2079403c601001aff4840a040b14db541a68620062301b610d1806d405edb238d99f55e98a50a076ca57b0c8f03b501e141eac0fbe07fdd36c83d281f981ff42aaea6db2aafa6db57a603d881ec00f2c0f6f03b801d500f68075507b701dc40f6a0f5ea5a532722be101ec40f600796079703d7c0ee0075403da01ec91eb4875503b881ed41ebc0449106521bc50de886f2037a837dc1c1c1b2d29b822d981eceaa721ecd040142250719410fe04440e24880e01d7e0fde07d781d801f5c0fdf077b81e80105e86f1437a21bc80dea0df7070706cb4a70c8b660f7e81fb948263f6e17be866a42ff02ff80c5a062e062f0317c0cea0676076781da01e0c0f0703d403ee80fd20ff707ff86d4caf208566a77355ba2bc634db50c4b4aee0fe08f2745d3811249a128c3e2a1f5417abb095de908ec07802bbf95d62ba6427580878076c477ba150a8cb55d8913ac043c0df2a345d0d22868c034901b041b6e576c477701e1835a73426aed287fe28c687f18d6995d991f6f4b269a128fae503aa14ea8cb55d4aba64100517be8576057701de41dec07d403f401fb2a2dc2499aea48476024e01e000f0953f257ba86914349036deba6cd6c502c4b066b88d5d18ae84878603f601fc5a0763dba08ec0779077bb40ec3b84100517bed73a42bb02bb81dec07d403f4545b8493b5cc5094c077c43b8a15041db48ba71c0da058ab97a3edeb3d54d9d0a82503b07efd5d5849335c410ec80766077f81e040f4a0f4e03ee01f981f9e0ff707fd03fec125e09360875a1b510d1806a1036c0cb6c0f6887926b8895a4c8534834e9b6c2499ae18893b03b4c44d85ef219a5ad2485f605f70323c0c90064903250325819bc0ed603c201e181eae0fbf03f601ff81ffe05f105f3833685ace8c3e2b61227580c4a07f143ca21508174e518f4dc9a1bd15bcc2c19037a81f290e94053c0bf0149c00fa4d6d82b6ea2f1c120e8bca124ca23e1606824fd46395b5643c488fa054b2b588350a1a890d18068e069b01ab00da806a006c78369c0dc008df42f7287990bb81fee5572831e90a10297a1edc87946b4a2b064ad748bc705edb462d17941001ad50040e6b58a1a300d4210aa45dd8873ab55c34d80d9006d1036a011c198fc2f6e114e0bbb023e2b56858715a7021548bbb02f721b511b5c868c0348036981a742b370b9904004350a1a890d18068e069b0369c2fce237e0fe28896a077040045ef35a19081a0987026201314098c0ea6076d83b780f3949eeacde8a86075b81dd41ddc0f3b07d381f501f6e0fba07df159e49ec63d7a654e32db47d721b610d1806c1103aa14e814ee053ca1b704006b2da103008ec0e9e03b701dd80ef20780078301e140ed8d65e6b3022e9ea8254bb46c403bde0ee08540065dd5d5ab1495898acaa854102a1157c03c4c1005124ed64b44130209c129c55f003a821d55abaf5782ac7cd3e22a4d15038ac8055d729c322e9cac560f27076d52e383352339eb09c2f7d0cd4d6172b1ca1e7aa0754f88a934562b2af8032ecac608f0703b8b575eb06d4b8dabae2b5242ee0841a6fb557c0abaf5826124c84942b0f215c80ebc077a079f81f541f9c07e907ebd2e3ab0d232ecabae55ddabd50bdf43353584517fe06000673819d01e1c543d0f2b53e2065d9575cabbb581ea7c6d60a6af7877ca769d5cd83c115750793419a9a9345602433a819d95a1d5038abfcd38654304d09aafaa1e081e4c85422aea2cb6d0db48d1f06a32a68aaef23b690ef885422af7aa0c596dc1dc557502951102c228d9622c1005124e88260413825380ea0d5df02a101d550ea0a953a86754025ed728b0a5c75151128f017704348d5d26ae5cfb282c70ca9e794d3b4e7b0c3f7d52ab4c7e1a6c8d3a434601a4037d486960f648541a9530c6702ef0ad044348a03f469b234dd0d18068e9d1755c02add52e382d902d9816ce07e447e33485c3f0c100117bc897a04bd812f812fc0ac702b29565515cc0ae702ba81d780ef0077a03ea83f380fd20fd70202810200be8078e4802a1a300d90559a2acd81ec1a07655970fc309d6ab33086e21cf05422acb34a6858fd54143f0c249d0cd4d50344eb155e0aab88a8f02a401dd835e286a146a321a910d180d1f034901b880db40ddb051b86b4c80341e9f5ad183ed90fb2863a03dd211b180a4249d0cd485d905db01e0035e286a146a321a910d180d1f034901b880db40ddb051b86b4c80340c8e5ad181fe10fe8863007bf216d8117c0b56523b2a72aaa4a3b5c0f0a0f0e03caa6bc50d428d4643460347c0d5806e2068f01b6835a6401a06472cd2148e3543a080289276a8606bc50d428d46435221a301a3e0692035601b881a3c06da06ed86b4c80341e9f46472d68c0c74063019a4221b848e2332f2a902227c08a0045103b023ab91d8e85180c94a37dd0df886f206f381c641c5c70f28852550e078fa1e410f22878a68c7a22f80a30046c056b029fc0a7c2f8d0282a3c591e2e8996a0ad343045d3cf4f823b03a781e0c076c42a1154110b1c0449a31f52ed1def54f5423b03a780eec0780078301e140ee0876c42a0011209da64f5a67b10ef78493a6bc51a8c8d1f036d153690eb80eef07dd81f8009440f5f43c6a15000a3804482a6f230f841a60faf45d383ed90b754f9a803407d947db2ca0a7cf553411d9c078203fe03ff81e4c87b54224140eca5763f7ea57654a2543c01005124e8cbb02a1152f8a978847a047b03c1c0ee2877c448f2315c0a380ba7588b0ed729780f6f8200a249da964889f022801da0103e04a103b03509c3aad529d0b40401a461f152a5174e54aa6a1f07b6a81a519683f813d843d94ccbca9488ba79ea33430681dd49b83a803b680f2a0f2703c4a3c7d0a83404e9ec2d0c208028bdf42b9015d815dc0ebe03bc83bd80fac07e803f503f68a8b6897a05638159435e28f1e4350a35190d48868c068f81a480d5806b8037101b681bb6546303d8a11200a8052bb03f12a15c18ae404554bda1c990e508729437901bd81bde0748070383a381c4c17e00249219a1358088f703272b5b8d69900680c8c8c8e5ad1818e86690886e877f545669b934bb41e3c84490fc5541744eb01504a57607e2462b81470a7c6a85704c3016710e4c8e4f439421bc80dea06f60382837e81c0e049142492418916dc1f9675121fe617be866a464b8193297ac1d110e8c86f2037a81bc40e0b3a5e08028927420a0227c08a0094f03b403b5c103e04a103b021d41174e051c04c3016e808e2b5b106fba1bf11bf49019424921bc81bce06f506ff01d197e953425a29452bb03aa83dbc0f6207b603b881ed69664249d0eb80eef03eb03eec0fc004a229f983d7d0f1ad2ed28a78faf8d69a7f540db086da5493a6dc00d180d1f0ffe234b81a6c06d406a301bb0567d00da13ac0541295d83ebd18ae044a03c6a2e9c0b754fa60b6b43521f6c851c04c302dba7f1c1df00fc54dbe1e3d4db208028bdf44c781320099204ca075383b7c0f3c0f4f03d481eb0082053c129e522758a57607a143c421500130c3bcf062b82e9dda843cb90f1089861ec8230f80c4a07a145d394529eba421b8a7760f2e595381e2108921e8613ac52bb4071040145efa14500a2a05160517028bca748898f0264013241d4e0edf03cf03d3c0f308f2e603b14e95a5a280e20a8213caa6d05375078f539f85b78ae7c59bc249d0cd4d38529b822a380a900eef07dd81f801ebe87ba696883ebd0a820401462b87f8d6628209742348387d0de406f10417a2698bf9c1df29b7c1005124e889f022801da01dae0755475734b440ec0c06b42b70315c405408e645b70ec783c694dc80ea14dc20f62d2d138cb536ca6cf07f003f9532482c74c3d83ca83b681e4e0f26a57b52d1a6c70f6f03db01dc40f6b4b4a0802a87829ada10501dae076043aaa261a035c1508a696535029a994c991ede87f2462bd2fd83f401ec5a6981f8a124e84a603b8a1df118af4c721dde07d603f001005124e8bdf4335219000a8453264547015201f76067207d7a3d7d0f748ba7062b826186fd020974ff1acc509bfe0492470fa1c4108d206f206f3880dd0de2074102fc820bd0c726c06a64607f007efd2e3a98f94c71a5c68c570f6d07fc15ad13fb43dac100517be8542297e94c310aec0aee03f12a15c1eee859c44c30393d0dea0dfa0c9487e58200a249da602847a047b03c1c0ee2877c44c302e9c6b62247aa5c687f045d38cd003fcc2f7d0cd48bff032603c381ede87f245d3a02682a114baca1b00f6f695d81fc9174e0c57751d058e0312cc3d843714b9165ae2f6b43f9230f8174ea9fea576a53e08008bde695e94b4915cc0ae702ba81014081005f403d8228b8a5a607e16963a11243c754aa0334d4b410b1d3db2a5988a2e03d92acc6963d4b04a58e50d80f6551510e09b81ea8cb214e80adc0a7f02a1014fa8e2421b8a57c2b310f65514a5ed709d6294cd2ba82c74f29865d81504a566858e2747b40ed112c1e3a08008bde4334b3d8515cc0ae702ba81014081005f403f0b4a6865f886c8436521a301a3e0dd6036b0371c17b685ee4647219191a0c70e6187cec5a0a28051502b201504a512503b294814a18a51e1ef21eecabc419850ca089114522964a909279558071150b1c2ad79541040045ef21034130e04c40262813181d4c0edb076f03ce81e7c07a603d403d580808080f05f3148500f2caa91a4df206c309b0541290f21638a4640f0f423701470130c26bb292c870610da886d5434601a380d980d2f0368149690af2059e65ed39940f450926424a070610da886d643460347c0d300d67034b01ab80d94087a292183239164c8f47690f8cc841e5ec44102bc87a2861f03d1d08ca523903d1215e4931a8641050b0cb3c797d11045796329e15df83cbd56de3ac30a130927428a014541e5eb28215e20cc28911449520320017a008e884714fd9811700b70a03190812bbf10522834a7b38669a81d87a082d902d9816ce0f4743d121e8108942bb902a0cf6884eb028b8a4168b6703d03483508923c3ea31e85421e1f0f0f68e6214e80ac40a7a053b814f01e6c87995cbe01e810c4a32a757b193d98087809264334aa23c4d76064646473474d0da886d5434601a381a7e06cc06d3037581a5e06d003690373819be8651068301a000b3c51dc1d36a17700af20b4742e1212a997b42499512889f7424a02eec0954048502e122c782e6c249917b685ee56c931ff0739684ac13ef50e842a1018940f40d19644370cb9d76301aba0f240789478b282501e2e878c03b601e381d3e0a2e28db811b86878f8fa124c85b41f1f21884188e1ad3464301b610db286da434601a381a3e06d403770353c1b1e0da706a31468517764ec9a33905ec45e308e01152e0c9f19ef092645dd82ee8127ea380432caadca81f1463c0f12bf0c1ecf4e9c194f0aefd7df428b8a30ed18945d3879486d7284113dfc1e515fee1feaa1ae04f828a494585a29a517228bf23a7d5fee3b1aa2f6878e57fb87e4a8bb345dc35e2b345803540410ed951735a182dfa077d4de683c842e9c5048282303c70aa4d8b280d464352228dc1a3e0692036d0376c35a63a7803c8b439c3c854534a2bca8246c41040068aa2205850621ad3051b8d7d40ec28b6f28730ec6a86c21f917e181e3a9f7acfc635a70ba71a1e3ab083c622e9c5fee1f6a769e6b4e08008bde420681310098a098e03a883b6c0f3804040407817d4a1e05137429e03c3d0f328ba7a1c90f0f45d3943900f32d0e90493219a580561c1868742eb300da886d5436b21a300d1c0d1f035081ae81b1c0da606eb0377c1a5e06b9034b01ab813b4887b687ba2af8152e0a960df50337d127ed1030342a29780c820f36458793ed9443205cd4241012d00920b787447b926350b781492195c06590c2683cd944322f9b0bf00333d0e8886f20382882c18b7424990cd28ace452321489193e08fa802f097e02b286bc50d42868c034a81ab1036c30f85ec6276e16dc2bbf0839d0cd9532ab79820e68739473b21bc80dea070107072a6a87cba1e3172f83e1a687934260b640b66283050d1859da2ce90b013af6a19c4ff95f88b34a9f86b42c50a34046c15df93a70117c2f8d194e023997b442fe406fba1bf11bf686f206f381bd81bfe0e16072f039bc0e90074c038681cb41d2e07220bf050788493a19a9146e08be15df8ca789d38329a1ed1048cd5fc809ef06fba1bf11bf686f206f381bd81bfe0e16038f039781cde074803a601c341c5c072d039105f80a10c8acf02a881548153c04a846772f98911ae0bce025e212247d08917e080289274335215c56b3cbf4c5edba12807e4409ae02af220bd1a1e06889f67066a6836a2b3c1574055a1fa6233b97cc485e00653818e067f4249d0cd4857142a881548153c04a846772f989179c0c7e032e06898a8b1ad38839a1ce51cec8e77437901bd41bde0df70707037ba7f741a540d5806b827eaafbd82b082b1c17ac1af14350a1a891a8c868c03470347c0d2a06ac035c01b140da20d76068f01b685f7acfd49f99079245d38bfdc7f7c27580a820c5727f6934d681a53d8d0a2a1ee6146c500a42d914040a02a2c4528151404d9ebd403228f3382617bc86694324019280cdc0cde03b481e100fec879467af0124911ee05dc05bfa1b450da4868c034701a840daa7cea174e0794074f81e480f193fc20a2a0b6e07bdb3e583c8c12452fe53826124cd002449f01d689ec68515195c13fe03dcd3fd01fde07fa0dd303a7c9fea8515195c13fe03c542d987f34a130412e943c9fdd1ba69fe10927595c0ca089f2f01ba0f1c0f0f9da71b2d7577092744a313fa5174e3c9a1e4c85ba028e026189fc68b6e0ff1040145efa42142134082f4378a1bc81c3e07261d56a40fd09e88b3a461dbff984eda100117bc89d70215026ec10f685f8420d4d0e9dfca276d41e00521029013ea82e141b610db48db743460347c0d240d3606a301a45279cbdad75026f96124cc0190cd32b770bf10b3a482ecebd85cba1729120c2c3e08d4bfe21a6c8d3b434601a480db00dd60372ba7882673fe7a7490bde823501220d14c8dbd11ae046a0d1e8d3211bbc37dc0e021025456d8491851bbd5685efa269808c009e64282a271d269c15ba02ac1500130c4f70595c13e29251cb26142cc039dd09e20def080cc06f94260825d1c3e871043790379c0de20df6038c81be475108b2e02ca13ded134c44360802882f44e3011a4086c95844238a8074279c8486050f201b8a3c84d14412e935740bf2ad7987b092e024d019b25af4147275fc19e84d5c3a6d431a143a83ea4d0585b3cccca7ad33d6050f03c7e4160a9bb470725919052414709e653d5e16cf3ca69ea68b6605b38e6d87edd3d349e76cf29078fa2e980ba2a01617bccf29078fa3bdc130c05dc22ca1006d187c32cf03de33cf535e29fd34350a1842010470619c96ccf66b624f29078fa3bdc130c14790248ad7ed187d38269e4e8b66031a93ca41dee291b22ca0f6c99c97393e987a8c3e9ddf4f1e278f93c840f788fdb622087ee85b393bbe78a430fa78e53c4c9e32cf1407edaccb43f753c509e1e4f0b4557818f277242d9e61ec30f89e1a85b2277783f6d0b6c1fba9de64ef00334a3c7d1fb687ee477b8261865be4ec6194f048cd65402b6f03e321f3914ec3fc84d78a1a850d48868c034901bb81bb64d3919bf0aaf031e13b9116ce20d3436c21b650db4868c03470347c1b3e06d1035a0351a63bc3f6d0fdc8ef7196f93b18653c32a015b781f190f9c8bc602a5029d80cb24eb74342b3a30d78c16389d1e85b205b313ac9251cb269073b21bd41c1d3b22120e24fe0a381b2d80170e1f4388a1bc80dea06f10382837ea69b410059d5a2f7e17be858902c5018059d6c1abe0e730bc676bb040145efa16040b00587e146c044a274b07f0c3f7c7e2a65be329e15e593a9909e8858102c0188c8200a2f7d65be329e15e5813d59d380b3742c481628e26c393d571486f50261037e9d5cc37e9d6247f0c3f7c1e5f602ace9183048afe823aa235cfc7c315c9a444e889c25400c0d4506cc03680167a739c19a56beace36272589a740bb805ee436a236b90d180690068b834fc0d420da6036c037581bbe0d3a066fb38e6738c2f79180d38ea124c8bde63fe1393d0c6a0632051b017e1183e32f766fb89f010aac093f42410121562ac2b3704278112865704e5745d381e293eee284c3d0f4e5450580b114248c1e291e2e8791500490154c94c2f7956820645671ba52485ef219a519ac05de063387da40bdcab41036a21b550d18068e036601b600da0059e02fc218105a34ccf50c78cb860c092636080089264477023bc08f220870334a1db1174e4e1b15328a6ec0bb80ee742f7338400da8bb1c45bfa1a3015f60c9f06d303758407e8cdf45e327c0888821888187e06d8434601b500bdc8bdb42ef333ea705334d477d41b450da4868c0347037580daaa1d69c03380a080284f5427a22698134e08671024882f9d3b42aaa69c2225a6fc41c051c0e86f2037b01bc40e720712418705ba9be9055851e7092650d5093f8493219a58b284d4813db0444054c8cd96051b070610da886d5434601a381a2e06980350835380d6c0da606df837581bbe06a6035c81b180da406de06ef136a49b9a8bc705e3024fd19be8a96047d134d0193e9846124c8bde66dba2a5c193e1f73101fa18440c244dc1049fa23e9308c10016e1625c013e021039120e08fb051d81709107e14960800892645ef219a519bea8564603134d09a608645449fa23ec0d000d076db3092645ef219a517760bba049fa6fa819beb33d142b2156051e632b80603082c00c8aa80d2696ad6c4a0b41001124c8bde4334b354c9ab286d4436aa1b591b5c8daf434601a381a3e069003490345c0d3006a1035501ad80d740da606ef834bc0d4c06b906bf01b180da406de06ef035e81a7406c426ae024fd731040361bc3a9efc118c04b602072d8949abe1bb745dd0337d50aca8f3060301814180e3b1d6f290400441b820ec23842eec9a6827be50ad0bdb42f7294f817760bba0f941fee86eb2376d0d1806920697034d80da806a405eda17b9177700da662e1c18436a21b5537fe068c03470a9910d4206b6036c0377c0d4c0d66035ccd3285dd4d37a69a8790864fb3428d96bac4851b330c85dd823ea6984a6185232a41e17bc8604060385c28334a31e91a0e0680025c2970023341c990e5286f206f781bc5d43c249912f4097b025f011289a1a093f4350a1a300da806e2268a014709a27342a525485dc05eba7e1118ce2b413e7306500a4d076c428e085643bf5013c3c8470615ec635f50dd1c08a8493219a5150c0a8702a2015140a8c0eb703ba81e701e760fa707dd01f781f7c092e024d019b099a8051c267522d9816ce326603ec23eb90a82cc320a824ce5461f0315c987a3eba99b8897a03c62aac481008ba70a3c813d10b1cc60a99b0858e261eaab2663cc3eb9089407da50ac878c84bf016d00a824ccb6667222583c643eb9559330f60c4930f6996a0fae462b81e31174e2a6514dd83e19146c404e1ad883e5d09228a76024102b390d82868c035d014b914be84da40c3040042c7130f5187c06241069a3118386a86d8436ca36dd08c40541034601a380d240d36036081b200da206d40373035d80d220ace45edb30f957ba07da4453028d8809c0f97453b01e311f0c8651263f01039109e08570463810b40858053243dca1641195c057825b8a271c0c7c1faa427a2329d5a5410010af8041c02c822e1c2e04ed19130c1e32080089265418a25e812f604be02b09310598884c5c049fa11d811dc0479074f01db80eec0780078301e140ed88541028e0112041a00efa5cc9877e820022499112e044c022681138113c074e03a903ad80eca0ecf03b5082585532051c0763331200ec285dc42bb444115e581d5955be13d2124c8ebb03bc893f849321d500ee024fe57ba11c2124ccaa0429d015900aca0abf02b113025112e093b024f01d380ea40eb6075d81d941d9e076a0334aed200ec2cc1344371307c97de486d0647219190bdc867997db0bde4334ab5f017b68bc61ffb83239181c063105932337d46b01b2298180754429e03a7d1d5e8ec644c34c01851b0ca0873983b1a0800892665f5223b811de0479024e024ea600428ddfcc4ed2097ea4bef032322f79506205f846139044d0d1806d480934bef0647231980c62361251ac361d8371300a437242f795aeac0cc215709264334b2d0097b68bae05d7843ad64f486d446d721a300d200da603720c1f83234249917bc866965a1a21b896ba8a8602a2815181d6e0eee079d81f501f6e0fba07df024b80934066c03c632ee96568843c068ba1a4596d6868c034901b881b6e0c8e42fc2161906dc2f791ebccb5e55eea345d0d22868c034901b881b6e0c8e42fc2161841b607d845ef219a90f18cb6b421e0af7508700f5e468ba1a350d22868c034701a481a6c06c1036401b501b7606e2034c81a801b4e0db702f7232390c8c8a3602fc22edc0fb48630031b218e80c280c77060f8c56d163e87b95bcc21215809a05780453082a01f0ccb7144e30236c3f54aafe027a219c0194e055003882379e025c10057ff21032027aa20bd41141c4296bc0f5e595a221dc09d80d174346034b80d640dbb03710116024d4323a130d020208008bde4334b2c1138241ba302f722f6d4d3a0c8e4323294bc0cf20d0612922185081980cdf458fa3759106e068c0207210a416f60b76809309264334b2cd9340c2f790be04b2916be043ac0bdc8bdb4493219a54b328a8602a2815181d6e0eee079d81f501f6e0fba07df024b80934066c62a50669443712c75150c07dc258f10aa94a5eb5970f93a7d80fb4c3199991424990cd2cb074633032390dc486e4434601a401a2e0dae195a043ac9610269d42a2815181d6e0eee079d83ede57741f5135dd2c0d0fa80fcf1d5ec2aaa57421b890dc8868c03480345c1b5c32b40875817b917b6caf3475b83bb81e760fb795e532f8855509264334a15140a8c0fba07df024b80934066c20260f5e85ef232390c8c9f5f0318018c4181c4acb256b90aa90baa078107a712b2514f40a77029e3ff4877703cec1f6e0fba07df01f619592853c03c623e19130c0a37944b0eb703b342aa8200224990cd2caad2155215140a8c0fba07df024b809340f5e43ec228d862a88d17434601a780d9006d4058fa2f6d809a0b8720270d8491f2e841a6c4d09264334a1758175c0baf0875a1b510daa868c0347036980db006d260ff09264334a32ec94f485d502eb02eb8175e076603c083d380fb80fcf07fb83fec17ae86d4436aa36b90d18068e0348036980db006d203720c2050a280515051701ef90f68854119850af101fdec88a422407928493219a594188a860543815100a8a054603ad03adc0eea0eee079d81f501f6e0fba07df024b80934066c027c4a6384bd025fa04041e3117bc8542250da25e812fc0566051b902001ebcca22251792900948aca4603ec3289d15ee086e125c82c9925ae8c8e46cba1a30181e0692068b8357902ec9440fafc2f79946485f85288128f4323436dd80a8869264dd0bde42c3018543e1486c846cba1a300d240d1706af091c44ef418d89456ca2d191d0dbb60418dbe83712c9a9253c2f790bf0af86199486d8a51203e197f301f6a099c0650148d06b8435ca1a300d1c0d17035681b2603fd2854146e0986203f03d79145cc9b6145e0ace4360a36190d180d1f068b81b600d94c99e17bcc77c428a014540a2c0a2e0517815980ac00ac624a3217c093de8eb603ae01dd81dde079e03eb03eec0fc00f5f43dd215049324078d43eca3ed9130d1e8a93b8075403b801ec40f6c0f6f03aa81ed40ee20f2e24c901e251ecc854204c303d9d92243f9824d40f5ba4b9a1508930e0b8602240261893a249c2423b01d389324e16208028bdf42bb02bbc1d76077907bbb26481f8e87e56464a16d8757c88be031c37c9a4ba126e5112e0765076781da80eaca10324450ec6a4c9123c817be866a63d812650911e8c97032683fb91fec9233437e2379c0e382a7107cb22bdc0800a8310e0c219400da886d5436b21a300d1c0d1f068b81ae40d94311f458fa2158299e8836020d052685efb1ec4335415e80c641f2764be925802f7470610bb806d4436aa1a300d1d25de08028bdf44c78132009920ea7076f83d3c0f30844880ef06d4436aa7d550d18068e05df01b300da0059e168d0e9e90390788078f03b6892be857a074f83c9c1e4c079503c521db00ea0054119850af100f22c88a44370eb7859341778faf41504124e8f27079301e540f14875003c82cc2857884865194107ecd92a088d6492b04014493a11a411ac04a864a4226982d67210270d849435f6148554677924c649dc14380a1a04f24388a9b450dea068a0390a48fa49b324e01ebf24960890078d924b492543ae03bbe3e0c100591a02f7e17bc85de0f84a17b90da886d643460347c0db006ca02fc21850f8542f79170c48e3248ba17780bdc86d4436b21a301a3e06d80365017e10b0c7c2a9208c91263eb9219508901d420f62075503b883cb81ecc878947ad23d9d54dc88be04c3011b00b6c2ff40de348e6247a01ec40f6c0f6f03aa81ed40ee20f2e07b321e251ece854204c30fe6091583d6e91e447ae91bd04014493a209c0828089f0228011480ed00ed703b123b1d0a831eca08ec0e9e246f07708200224990898089e242c47a1a43b2150891aa876e03bc81e001e0c07851bccc81c8200a2f7d130c48c9245f2263c099004c907a783d190f30bd030f49066a43f401fa81fb40fc747bba1f95877ebabe463f093146fbc2f7d0cd4c7b0245c901ee447c2f7d0cd48c97032683fb90f828ff65d5f21bf11bce071c153883e593830840045ef21b510daa86d66436a1a300d1c0d1f068b81ad80d7406d8035481ae40d9405f8593f01618163e8837064f81039148c84290215028ed0cb414c657883282244483f991ef4846c90993d560fd9a3ded08d232cf50522313c0e72873a4a052588c0de40de7033204ff42c008e3f038001388b86c3c9c1e4c0f1e03ca81e290f10079042a0911043c8c2f790da886d643460347c0db006ca081305f8822401e450f208f27079303c780f2a078a43c40a9dd0a8206f159852f7682ef0319c38ce17ba0800892663ef31fd89066076c240221130113d20de124eb2821941811c50950845c02ae121011c3ea6d14379031f9c38c1005412ea0a44627818a81ceeb30946f7827194a6c17700af216244e330b4782a1120bd0ea4076e900948062413120a108904824475d81de640241d500ee12012112e0e9e9009040144c31207090088765076781da8902e1d5a08028780078301e140ee4b2cf50818ca0841488c4f031501ce51cee86f206f781be00e120e1f0398037b865721c3e66130eb603bb02f798ff80bdb549381b590bf08d1f02c31f0b8334a7e11178c0bbe066facb602f741005124e8415020b011e811ec0f07078703b990ee28541076d21120130c091e4380a381d0de406f6039c81c4841481ac044d3a053a3c791f590dc486e4434601a401b5d112e08903b6a08008bde4334b1eb047008cdf526c83759190e868c030a01a540d9006d423d082c7d0b2485ee45eda20dc17771ed60f3c07d607dd81f801f6c87d947afa1ee90a8205b6045f011b1cdbc100110f4880e3f0905b674d7062d71090ffe1c5107b582a08e16076d51e9d0d1806d406dd901e85edc2f790db00ddf02fc231da045d071d5394225c0e9c0752075b03aec0eca0ecf03b501d590ea8876147632150408d8444159850904d2264a9de0cd2c69523c28321d0c6ca4d9436f21a040d1c06d517b70669437121b910d18069006eb036b819be868117b70400449322f790cd2c61a465711b4d08120897022601134089c089e03a701d481d6c0ebb03b283b3c0ed408060203012588e3c469745ef219a519ac0cef201c01d858e880c8e4323219e40c680c2702fc21b610db2868c034701a540d9006d41ce9a1ad00dc006e805eba25f80ac20cb645c7816498df031ea17bc866a43712371d0dc8868c068f81a401ace06d80365036b80bf08c27030b030b80b248a160763221b80eac8bba05eba17b90bc4097a02db014680cb4102543aca37dd0ab406f203a405f8019dc8c7e49a50bde42f811c490c620c8e46e321b910d1c069006ef036b8813d144217bc8669637b032390c8c8c0e03400337d1bac8dd7434601a380d2a06c8036a01ad00dc006e8058fa2c99196c8b8f05eda31e912fc05610284a26d843d42f790cd286e246e32371d0dc8868c03470347c0d2006aa06b3837581a7c06d2034b01ab80d940dae066fa1a043f240bdb44bf02bdc163e8b2642e30196410f484e104eda1820099c047e0b8104004493219a58c7884760477023bc08f00479074f01db80eec077903c003c180f0a08070407012540930465944bd025f80ac20ac703b6215088d1a469963572d65c3ebe86e243460375819be868122c70efa63552371d2a311a920cd28c8e4323231980d0024a86c070dc6434701b4815ee0b2642e0221b80ca00ee7451b8fe603bf42f790cd2c6952349864685ef30214334c1b890d1806d806eb017e1195e337e0cd28cd6204d119890dc48dc646e3a1a300d1c0d1f034c0357c1ace06d8069781aa41acc06b9036901a580d5c467642ef20cf822c1029017bc866942fc2309c0c2c0c2e058fa164910f48bba103802dfd13b686781096a27e97578050c13dd0bde46472191918ce06310613817e10db0868c841d0bde4334b1918191c8646529781a00184e464c4318818d00bf0951673a70669466fa8e011bac8c66034636038334a1b890dc8868c0348037581b5c05ee45eda1a04e1d518a48c6686e2437227d010d18069012a509558d5fc2f79191c864652978309c85549ba30633018d075422f6e17bc866944bd86bc53d3e8d46435221a00184e0d1f034907e580db40ddb0df68c8e820022f790b7441252230a17c00c040af722ab1006c8ab6886e22ca032390c8c863003188181818cc0c0f031d10aa912f405610d78a1a850d448d46599501a300d1c0d1f21df81b200da20d5606bb03478654a0b1f442b01039137e041a02e022e380a62442922e71177972520fbb03f00ae1c1ebe87ba47db21f650a383282757d09274335317388b7685d905db03d3c0ff087f461c4222f80b6c0a3704bd02d5948ecf55a08028927441381050113e045002290207c0ec48ec761c4216d8146e08e644bd01bf16fae8de707238b07a20b810018710897a02b082b1c35e286a14351235196654068c03470347c877e06b8036401b440da80d5606bb03478654a0b1f621f02158081c89bf020d017010a4c0b8e0298916481ef68f8f47cfa1e4587403d9e0dc4c43b4d3b040045ef219a5191c86464318018c40c0c0c0f0e0c225e80ac20ac70d78a1a850d448d46599501a300d1c0d1f035c01b200da20d5606bb01b801a3c32a5058fa31e910ac0d060207226fc17ae8418020d02edc0b80852605c7014c48ac20f9e47bd23e391eccc3a00f211233437e2379c1c8e0b07045f2bf292a402c990d90868c0350c43c82002249917bc88970226811380e9c0752075b03aec0eca0ecf03b502018080c453a443702c990d948d97468f81a481b8e0d5e06472303c13be2a990ea90b86224811134146e0669628121b891b8c8dc7434601a381a3e0d6706eb0377c1bbc06ca143aa2c7d12f40ac702c283a7d1d8c854222880337d178c0bd742ee01d85246685b606fba37ed0de406f6072f039bc0e9007220bf0450f85dd27a08335217a019fe0bc60fc9033b981bc8756431d011b00b608bcf42ae21cc85ef232390c8c9f5f0318018c40c0c0c0f031d01d85117c0ec64334a16d8653c44d6436421b251b2e868c034701a481b4c06d806eb01ae41abc253e466fac04812f40ac7067f82f180eac8e9f45ebb11d50a843f9802c283abd0b948b770a4d04014334a2c7d164c85852255a11b008d408d703ab220bd662c0cdf46eb2375d0dd8868c03470347c0d2a06b8035a035b8896c05ee45db912e9130c3a7e0802bd5655f9210997dcc25e80ac20ac71eab221e90a12afb944db026b814760a461d5f04014493a23991bee86fc46fd21bc81bce06f50382839781c8e072d070306cb40b6085e205eba2edc0b588e9f4583a1508084c042517dca25d848f42f790cd286d4436b236b96b2e068c068f81a401d8c876146eb01ab80d9406e4058fa32390c8c858503188303c74ea063a066fa1d5919fe051805efa17a00b6c2bbf045f011b00c0288e646fba1bc80e320e5e0737816c1179e855c0513a1368138e09db0ea90400449322f79887440cc2227a17706b2e1f0a42bc9006d17ae844c044f0ea85168e86141d5506d0a2211111a225c25f8805700be17bc8669436c037581bbf038a0d1806e20647213e201a46e8d2454cb7c5796329e6b57051c028d0f5a8d789c18906a1af18334a335819de0bba215d30e1c3e8026ae0647219190c600634031d1105c87f8c41f215526bc51db48d464352215081a3e0692036d0376c6024e16210dc26814d78a3b691a8c8448068f8d7583b8c100517be898f026483a9c1dbe079e07a783d19146e08be0d6e21c590de407050d969100910dc078842240f0c0797422f835b88e2e46f381bf07aac1e9208008bde61c4225e80ac21af14350a1a891a8c86a4434601a381a3e0692035401ae00d9006d406bb034781adc06da19528376c23848bd742fc2c04864fc086e02f102e180b8a0b87060f81854163e853102bc015f016f40a3b0207281b8109e43b121df90edd1f7607e015c383d7d0f748fb643eca588c146c08be1941011b070d8712e08028bdf457702bbc1f8e8f7743f2a146202250ea11ffc07b547932ae20146ce28a08028927444f811480ec48eae4763a14600b6cdf5e84e60a3721cfa1e551ede87c147cb23e990a8482168730c39007c7a1e451ef68f9f61c98f6787cf23de91f1c8f6643c8214f87ff204e22c013d5642db037dd48be86f2023601c901cbcd5665ec6e9c20800892645ef2225c0898044e044f01d380ea40eb6075d81d941d9e076a0403010188070076161a721b891b8c8dc7437221a300d1c0d1f034801ad80d7406d8035c81a580d940dae02fc217b917ae85c505c3825e812fc0561076321649163e8e9f6048821b810f48b7a02a1028ec33ea207003ab23abd0a30fe620cd28c8e4323218c00cf40678031a018e88614868c034a81ab00d7006c8036a0e74d17ae897a04bf015841d3e8542051b822f8864286d946db21a380d200d7606b781714170e0ec642c922c7d10dc087a45bd0fe601d5e852650382275c0a6228ee124e8bde42f4017e123848614030a821b810f48ec6458fa276d7aac85b602bc026580df8afb946f3812800e5a0e6e02f085ac8493a2f790cd486d806eb017e160240586060f81d591d8c8518216c225e8810c8e9f46fba1bf11bf48dfb42a1022f808d805b603790379c0dea06f6037881c141c2c0e3603a401d305f2a8dfe0396838180e442a6e0bf002ae87f30328202b8a14780aa2387942542ff55c724249d0bd005ee529d21b550dac886e03470347c0d7206ca045f011b00b6c2bbf058fabe3411cc857805bd01bf11bce072d0737016b10bc284b218020141556b63abe856a874e03a903ad81d770aa60cd29f401357032390c8c8678031a10a9d0d1806a10d788bd8e0454225c0ecb0a4a080086c803688e74d0b7c9af142be01a891a8c86a443470347c0d240da70370034780db40ddb0207247090852d82282e4897a04bd812f80ac24273212ea1da83d3e9af14fa001a850d448d46435221a300d1c0d1f034901b200da806a006d381b801a3c06da06ed8470917aeb6085603315685efa19a90c5a0ecf200d07a7d35e29f400350a35190d488c8e43460347c0d2406c8036d0376c146e11c25809021b9aa8c1001124c8bde61041082c35e2844c044f03a7d8070054203b0b08390d1806d806eb017e1183e0ec642db108d91b8c8dc7437221a381a3e0690036901b281b5c0b7f45eba327c1d5ec11342e401649146e086e7f31092745ef219a5191c86464d72818c00cf03012030a02dfd0eac8a37045f0a9c90da4846c06fba1bf11bf4868e03790379c0dea06c9036a81bc45f2a872d070302c7d82268bd7553702ae80af0048202f1024796aa6ad3a0dc43612431a0c8e8350a6bb80d190456080088f720f887a7d35e29f400350a1a891a8c86a4434601a381a3e069203640369c0dc00d1e036d0376c2384b608420d1d1682002249917bc844c044f02018080c0e9f601c015080ec2c1a44241106cc191c8646451b907190d9086c946cba1a300d1c0692069f81ae80db00dd6069f03578090a85f85809011f90c2a075647632297954e4852004ed81d510890ca0a8376868c034f011f9147e4179048f238190dea0dfa1eab0ec6836c03758602411c243ab221b81d8cb84e810d0bde43712371d0d180d1f036c01b280bf0858607632164910dc091e451b88dcdeab50689822c1b8a124e86694335217a0191c8630033c028dc117c4113434601a780da2047e42df228fc0af041790763216d824668df7437e237ed0de40de7037b0389c0e900e2e0396839b80e4417e00677216b10bc284b20d60a15c5157427be55320887043f0a9b90de286f45f5c8ec684932249d17bc8bdf4334a17a00bdcb5f5036a21b550dac8dae46d7a95213746068c03470347c0d2006920437035fc0db006d2035701b900d8805f8464721919183e0630033d019e00c740c77056722dfd0b7c8aa7047b815e074e08ecf03b5012640ec287564763215650a302bbf045f016d808d8060144732be341bee86fc43790379c0e0a0719037c81cb41cdc1b2d0513aea640b58913702f0a12c80ea8bdcb18020eaf8200224990cd288ee0477811e4126e0807024a9030481da8cd605dd1043c822a868c822706d11067b61285ef236980db0127c0b990bde431a06e8c5f50054c0647217b90dc48dc65041225f80d18068e064f8357c1b4c06d8036e034bc0d520d660369017e116fca0cf204d8116013f489fb44f72134109b80618458f09de85ef219a581b886e2437221a300d2006d806eb0377c1b5c05f8466fa31d8178c0bdb42b086858334a191981a82380466fa375d0d1c0da781370bde4334a341818ec05f8436ca1a381b4e2e5e17bc8669436421b290d180d1f036c037581b8e05f857fd8cdf857b902900cd2c0b40647219193ebe0c661b0921a301b4c0dd61b058cdf8334a1b891b8c86e4434601a380d200da606eb0377c0da40dae066fa2df96c16408d50eb0bba064f018c416fe8c8e4a1b86d28334a2b1c19ec17ba50ca2f7a0d9086ca43460347c1b8e0da6036c036fc1bacd82217bc853144dd830bdd61415840bd41a16178c1a1672b40f1e03c403b69d36c25e953941a00184e8e020d180d1f068bb2a5828e407e9238ac9a84eb0aac40a805faa0c5ad5460cd28cd6068312d082792387d0e2086f206f38f2ed1c5c05515f610dee75770475423a222ed5c5c1005124e889f0228011440ed00eae4225011c51bee86fc43790379c0e320739071704a3840548568056b0144109e0140665706cb60db08db7434601a480d22c9c2577280020a59009662ccc47a0a38c5520cd48749663306e21b092191950e894fa18ae167208d805b61d9d3d56823b01db80eec077903c003c180f0a0ef75f86077e86338177927d42499734c24fe0c6caf86526ca1b7918eceaaa0800892642260113446f434d91a74868c0348037581b5ca1d6124c866942a2815180eeb007e0d187ce6125c049a03360c9687af4d7d5802a6bc617740bbb066fa156049fc1a851a8c86a443460347c0d2406e2036d0376de98c1a3837841005124eabb8094723f990e728e76473ba1bc80dea0def06fb838381bdc0474423aa11a811ae5fd60802970517bf06e243460375943ac1d901dfe10eb436a21b591b5e868c068f81a481a2e0d7a03620cad1478c11f82e14249d0cd4bfdc0254223fc08bc0a9f0d63a15c50bc0af4a0cd488d7048702ad80978857145e72bc58200a249d0cd484a8448702ad84b18891e42b8a120519f6067e021285ac8493219a541481ac0427a2a13056de0996026d0b03c0f7887ce43e3215500a9420a84360a1b090d88868c034701a480d4206ba06eb01ae41b5e3fa6049fa23e81776052642f62327d5c0c19a5120e0bc70298aa2802f6413e0146e3f4303d92fe010a7807c65fcc0f6c87edcca78117c2bbf0919a16d81bee86fc46fd237ed5fc806f206f381bd40dec0e27071b039ec0e900e2e038e038180e4417e01fb1a93a9d5d216c816cc2fe407eda7e09653c08be15df837dd0df88dfa46fda1bc81bce06f5037b0389c1c6c0e7b03a4038b80e380e06039105f807e8ebf631fa007c68200a2f7d0cd48a9e02b8ad679135c09af0417a1805162e3f4c5f91023fc147c0a56448f2329c198e06610433833b91a1e187a124e84a85dd0215700c708c7657bc293a03e72fc283e34af1065043db23f05092744eb0fc680f9cbaba42d902d985fc80fdb4fc1222f81bee86fc46fda1bc81bce06f60713838d80e900e2e0391014782fc03f22025422ad8121c057142a9258c8335215440ae2855a055b827bc19dc86383583052c1ed90ef047e2007ee47f323fd87e223eb35fa10ba70f233f0a07f703f6d0f20844905d3aff785efa19a50cd485b61f60a325c0c9805fc03f92f688117c07955f598d0ed174e25584919aae650df88dfa43790379c0dea07190386838b81c0c07461a4b012450ccc848202b502b680a02850544f7a18c00a0c046c1f62218e80c8886e246e3a1b910d180d1f034801a600d420d4e06eb01ab81b0e2fbd5c6c0fb29157c055502ab0708819be8c9f41050926456722a58152e093f4df504b88200a289d10ce8f1a7d5ebeb3078faa9b910fc08870378a1bd10de406f506fb81c300e2c0714656520ca422481bc52ebcf6c6577e123346fba1bf11bf48dfb43790379c0dea06f606ff81c141c2c0e27072f039bc0e90074c038501c341c5c072d074b8393c0e4417e00493a19a9117c3e62078fafa09159e055202a8833b9095088d705e708b3c7d08245f463f23c6863d832ddc3cc19a50cd485715acf22a9c132c3e6e04f781ef1140e89b6031c0276d35b60cee435622b3919fe068c054b9f648200a249d0cd4855c055d012a119dc85e0031c033f912cc865268a109274335217a020e6334a59790eb187ca004a842a8815c56b3cbdb744ff027bd08d80a1e055d394c85efa19a911ae3e4145678154819dc8bce025e224590b140b3742d82160018f618060ae2bdb742ae09ef856d815a015ac0a7f029f015081e4e0f16478ba3c780f2a3db203c82f6c51bee86fc46fd21bc81bce06f503788389c0e3207390386838b81c9e3bc1078fa832816de107303c8a100109f008be1edba27bd0a0c046c1efaa2a5811f40bbb1f048f72d5f7a86d84346034b80d4a04ae420c84598200219a50d5886ad435721a300d1c0d1f06eb034bc0d4c06d206c3012b9159c8459441d815580b848c9f19bf3de117dea24990cd286ac435721a301a3e06a1035d01b601bac093f5ee101554120e0bc70298aec880cb2337e124cbdd51ee5a1ab10d18069803508353871b0093f42aa8241daaec24990db286da43470347c1a8c093f42aa8241c178ef6ea17bc8bdf5ee10276d132c04ce0282a17e118debf5a17bc8bdf426d026ec144e85f8431f01808300c1a641a9e38d80971040145efa281d0a028c6f7b2d0b666beb3dad078faca9d10dcd74616de192b422001114419486f143c8a1bc87b44070c038b32b28713a1c510de406f506fb81bd0419440960880bf9a169c2d7e0f8a0f9617df0f8e826ca1805084cca124a9a1ab21176163908eb040145efa20b8131e04c80264813280edc0f3b079f83d380f520f5703d60104008220bf705fd8f5d90f108ba703d0a2d9c778285651aec1af19e850f4187ac6853a02b2814f014ee078843cd23cdd76c23b701dc78eded0de4070103a2012455298f45e124e878842a1028dc0f48bd4d1db08f4b47ab23d2f76c70a9e1eaa8ed8d0b6c64aa0df88dfa46f381bd41bfc0e060249216e8240c6bc50d428d46435221a301a3e0692037101b681bb63d2e1e9883d197a2608be1e97a6b71153c0630064722d9c0f4284490c95a956156ea06fc5ab9048185b30ed1cf4fcf44ddaf4249d0940066a445d8f4390aa2163902b5014050e2c8e2e43790379c0e0a071e038101d14199e8d0e1e188ca0c092285340abd092743352ecc4121c8332124e871657c6a1bc811ae82de0aa22fb0438b28df4717416e87a0e85420f113d0544c307889dcc0f4083c4411b1dabcf0d478623c521e5ca25ec0ac20ac70d78a1a850d448d4646a3a1a300d1c0d1f034801ab00d6406b8034c81ad01a3c0d6e036d01ac479cc8a3702a8bbe29e6c228fc76de3aad427b01bc8146e3b7b1e5d83cdd0f3089b604ef2eaf0284c100117bc866a432001e69771c0f375e50226d8137409bb03cc210390bf0851a04cf081740f428a9e1e5da1bc81bee0716071b81d00325605024295219f031cc249d0e0a5f8a778207a15e490f254756085b205b301e911e8c8a371dcd8f1750a5485294663015c51c7e8721439121bc80dea06f60382838181bf693e60d4286a246a321a300d1c0d1f0356035d81a3c0d6e051d3bf98493a1280146eef4a0a920ad7056d01544756085b205b301e911e8cbc5d451f8ee380aa00f375e3921bc81bee070103a2064a40922849243cc21208149e09b602aa01999159c8cae0360a4ec4298c249d0cd48705070b01c640e9004a85dac033b911ae079845e7026d80aa804bc4567212080d82868c035b01ae9959c249d755a86f20382812a111ae0474437e2379c4ab08dfe0903097e02da0bdad37ca8d17468f21a450d180d1f034901b880dd80db70323232390c74063018090d6cc0f308f46428c014450e3286f2037f01c040e2c37a009250aa70567815a4784c886e02248ed850f429af145b381a851a8c868c068f834799384100117bc846e1deba2b1c35e286a14351235191a8e86a4434601a381a3e0690034901ab00d6406b8035a035d81a3c0d6e036d01ac41bb63be21df9a28fc76ee0a3a079baefe5137409b604dd810390f3085f842ae0267843b2205d03d0a64a43d24100113bca0f00297291c40852ea92124e866943cd2eab576de06f2027b01c14774084a8467782ad80ab80cdf479ba1e61136c7242124e86400250022ec5f6096390717211d51bce0e7f1de7862c8493aef040f42bbce4250022ec2c72047545b707a48493aeac10b6407a45de10eab50de4070502542235c09741c1b08e93b7777810b6768d7092743d0aeac10b6407a45dcd814a50a548ca703300ee810de40df70380811d132520491425c841890e0c8e0e46f381bd40e000e3e073383998122e855e42dc816200bca2e7a124e866a438281d2049b412a2124e8e37527f071c82b2814f014ee078843cd23cdd76c23b701dc722b3ddbbc249d0cd4bb7b437901c041c6e04914487012a10e0c870846f3837bc1c760e960537219800cb82bc50a5509274382838e8757012a2124e8ab617d0a12a1194e0705529d852a847fba9c82002265c13b6a0d704efa1039083404191d62a27dd147689b613dd0f4645b33ab0843701124654e1e86117c14060c780aaf056721a1540bc1b0608d8ada2124e88be1539237dd2c7286f2025013ce828e3a98836c21b690d180d1f036a035180dd8ecf6765c19a66b66323a124c86694543815100a8a05460497012680cd85faa124c8669556629279d588b5f85b3818941ebc0f6e03cb01ed156bc1fc516ceb59e0d14065c199f32a80f7935971297a2f6d0bdc86e245e31f668493a11d11bee86f20382893515a7419a51b0c06d60567233d82f641a00322c2df90b7c88f703272093868f81b58e0c419a50c4a07b042a08eb1c75c03af6051b070610da886d5436b21a300d1c0d1f069f81aa81ace0da606eb01b480d9432d35d6e0337d17740b7e42df223dc0c9c0c9f103587c48493a14500a2a0516051783dd950981fbe104bacc281c3e86f2038c81f9108d832830f43a12a1138c055c0ac2231f9368c21b865a686c8593a86ca8493219a5178c05ca45cb232b80d00065903410120862ac87cd4270012d00a1832d61eed06c1436221a300d240daf50ff097e3ee11073400309970a452baa080305541e6d087a0b250f2647efaeaf5d54c16d8c9449aed297cccac200428ddd444d661cad41178fc2c243829b42f7d5a1c17e0059d2417449b6333e2ebc397a38309ba31acbb84d837f01c040902124a286e191a74ece1360de2906b43792f9d8839905d820021039299821ee17bc866942fc28e015ad21b6214fc0a9f128a8492822e2ff58d602387d0e228712437901bd40dec070506fd0381c83242f7d17fe0f0e03caa3fd90a38cd066658249e0e720e260200a2f7d09e8ab8209eb0d17468f21a450d180d1f034901b880dd80db706472d6cc32346e8ce0c42f790da8b3214346018c4ca64e9b51e7c395a1e3d3a5c47533a5d85efa23991bee8dfa437901bd41cbc073903888829009e89fb2461b830ec5afce5683a8428dc17bcb9a507878e8350be0060274950bdf43352325c0c980fee47fb21f053df6123355e584594e8441e341e4c0795079381e41747a89d61d20221b84d02acc20a8232821ce6079183c4abdad68d6086e078fa2dbc0f22840145efa17a0577e329e17e82180520e60b9f02c48ca704d3a1c184919a32390c8c86d446fba37e90c62063a034601bc80dea332106df81c641cbc0e6f072781e293eee0c7a42d822cdd19fe058105e7a20bd0ab809ce144f0bde45efae74473a6868c036c037580bf08c1f03c683c980f2a0f2703c821e450f12af6b5a35821b81e3eabbf17e8216d4117c06014839816006538269d1cc8848cd6fae8c8e4323292211bee8dfa5809018e873180cef037901bd40f149f77038701c640e902f95472785f8015740b374513a162816bc04e9432e24d2836a01b89ce7c27580f1ae73a739617ba738ee64a6504330a246706694647219190cf2e63617bc86d4436b236b90d180d1f034801b600d9406e402fc219190c280c77079383c99cd94ca084734ca0866142bc409199f8a83ca81e410f22878a42a08cc2865be2a7250520ca095180886e0b25096e6f0f040045ef2e569098804c5079d01e980f500f5605f3017d40f44b95d1cc2a27585522098607a3aca08919c922c2f749a7417740c8e4323293650cd28cd60683092285edc2499127e84646f0f079657b5a276d10dc053c053b81e651e6c8a9e72f70ba75be3066a44c3022f872cc0f474919a37dd0df88dfb43790379c0dec0e2703a4038b80e4409ef0bf00281d0ae2863857a505060334a9a7438308646436a292290d180cd6470d053a02a00276c3cb4e13560fa886e02a1016e84d3a0c8e4323218c00c7434461bf48e51c170cc09219dc8bcf02f0016c1164e16b208028bdf42c70d1ac383086d4436aa1a300d1c06980350835380db00dd6069781a98602438581c6c0e4a472348576057783f1d0f6287e542db022f8146c09866faf040145efa263c09920ea703cf03d3c1e8c8f2e43d221e61117c0a3602360be34d6e41005124eb90a444f81da01dae07624763a3ab90eaa85b6051b0261808ea8df75940202a8493a2f7d0cd4b8d607b783d990f6c07b507af83d9d1eb488be02db02618146e046c023aabf901bee8dfb437901bd81c2c071903a401d300e4417e01c71012a10ab80a2742b8a154870f28cee432e030e80d0c22cf478d0926425481544127e857145e382a9c0ab404b8448387ae8200210a02334100517be866a42f4028d80ba238a8464b8193419ce0674067303fb91fec87c1594f02618117c05b60919a11b01bee86fc46fd21bc81bce06f5072f039bc1bfc071c072381cb41c0c2a7107cb2e2a85f728bcf04d30d5600b60882f421a091e84932259dc404e28871388fbb03eca3ed9713c1eea0ff807f443fc23df96504098654e5388419410840c6f32388307f323de9650632cf4fc8282910cc4066402ae01ce50e748e7643790379c0dea0e3f03a681d2870f215c6130cd546650421031bccb86682ae024fd70e28bbb054b023e80830be1e124e866a4567815440aa404a8467722f38344c10050de207190417a2718513c1c591c5c86f206f381ce40e20506e124e88be0fd9a48cc1ef684691967a235841488c4f025421ce52c460551567504014493a11e811ec0efb477f23b99130c0a37153928dcc48f41005124eb82e1c0ba227c08a00451040f812840a84383f44370bdac4d02a54e0b74269d0647218c0130c0a370238a1bf11bf48de7037a837f81c5c0e060503a1249153c120608028927420a8105808f408f60252812981e0e0f0e02a10e0680920b81b03b8ad1ad7ba49a74191cb7e90c8d0a366b63086e17b589a054a8ce0086fc48f4f03f401ff01ffc07f442a10e02d10dc2f6b1340a95584c3028dc117c37e807efad1ac0f6ab2821bf307f88493a19a9151c054803cf01f581f7607e003ecadf940a84269d0647218c0146e08be1bf40281d1f5e87165a3581bc81ebe8739105233149ae8377d84c3028dd808416d823ac21b85ed604481ebf040145efadf150aec0aef07e3adf21146c044804c3022f9be7c11d50df88de70396816a90b52863005dba0a3934e832390c6007e542db011d548ec16aa0f62b46b180407e28200a2f7d6f08898f0264013241e8cb79d02a10249d130c0a37045f0de9909e48e1f438821c450e2486f206f381bd40dec07050717037e81c0e1fb34280a1245097292561e5ca69d1a35832390f428630499f05024d6e22a79aafc21b85ed604481e5d0b6f6695210341610400446f211c10850233e124c893f5bc3a9efc118c09bf1bc502b390a6232760a9d05621bc32de14292cd8a0200428e903d429d851dcd7ed0b1c269d064721919688c37445ba5817b90da886d5436b236b91b5e868c03470347c0d200692068b81a841a9c06aa035b01ae81b1c0da6036c037580d4c06a906bf01b180da40dde0357035e81a7406c413ce81001124c86695b192337d1a0c0680068389a606c92b087023e012a8159c840e423822159b43419a517740bbb198b894f919be8d076c93332f02a10249917bc86694647219196e0005ee436a21b551b5e868c034701a481a2e06a106a701ad80d740d7f06d301b601b7e0dd60353035f80d8c06d203620c0486e0e8cd60318819e00cf40c7a430a81850184e371713088dc20127eb70b159d040044932dc20159cb70b049fa156508f808fa0207228e8090814c2124c896f025a85cd855fb6ca8334ad8c919be8d07134c0c21c6d942b3a17740bbb198b8249917bc8669466fa94f91a0c0680063b0341c0da886d546d7a92290d18068e03490303c0c0c0d170350835380d6c0d8e06d301ae41afc06c4049fadb60159c854e5b6d814914d8228ee080088fb12e0040e8334a32390c8ca53e468301a000da886d643460347c0d420d4e06d301a59b2ac1001124c8bde4334ad9dd1774358a02f727d000da886d5436b232390c8c868c03470347c0c620678068b81a841a9c06aa035b01ae81b1c0da6036c037580d4c06a9035c81b180da40dde0357035e80bf08615030a0309c6d2a261102e1224fd15fc883f05e3820dc0b9aa60d4483828ec292c1001124cb68645e38c191127e886e020d023e8081c8a3a04278c3ec130c1abc6c9504004493217356cf6093f52e00241c081c8a3b020d023ed321c100108f808fa0e8b262b8200219a5383086d4436aa1b591b5cb01d034601a381a3e0690068b81a841a9c0da6036c037580da4069603720337d191c864645e301a006caa3632534c099dd0834040e442b010a42e6c249917763085449fa21b812ce25c0021f214f0130c300e1a323349849322f790cd286d446d7292290d18069002f80345c0d420d4e06c70369837d40d3a0372024fd0c8ca7bf0340017354b802c3e17bc85ee4fa0092210daa8c8e4607018180d1c06d20b8508de593d88df853b047e82002103908cc841a020e0470878301e146c281db217bc8c8e4323294f90daaa48a4347030380c0cb68208922ff70efd0669436881b886c068c8e45dd019e05bfc19a51a0c0680172f0bde4647219196024286618f50bde4368836ec0dc40c8e431b21818181c17026b960f271aeead7bc0a820a366be935972c490795078fad4544d02886e6ba71af14f4fa1e54146c06a146a321a910d180d1f034901b200dc406da06ed8d6d4191cb5b302a0b5d39aeaa159435e28f1f43c4a35191a3e0d1e654b0f1f5a35878999410cc29ae6c48cc3c8c9a053830a19c57bb0791491987909ad7a6bc53d3e86a146a321a910c74068c068f81a480d9006e2036d0376c191cb0120318015086b663430451b0d57110dc11c2388b0bde528906698380aca01622cd6a910dc2f6b1340a878905220c39ab881fc00fe4358c03d921508146ed68a68a4323a6b300fdb44c3022f9a67419a90a02850542b8a27bd0c707e8e38308bde4334a1b511b5c868c034801b601bac06e406472944832341500146cd60a0bdc9f40036a232390c8c868c036c03759811c2f790cd2a10319410a0c43830a6bb036a232390c8c868c03f7237583f04a6ae03191adf86f38dfe9a358d454383086d446d721a300d2006d806eb01b90191c86464318018e86024351a42a0028d9aae4118408c01206178e12e2130c14791aa8b55282c605b08493a2698134e0b070240a12c02d64d509a95c2f7d0cd48c5f03faa1fe51efe88be0919a11b01beeaf8d03790281d0e320acf5fd50bdf43352325c0c980fee43e0a3fd9404c88be02360a9c95f1a0df746fd21bc80dea071903a3019990ad40ada0513a13c4282c840c6504351f07f323de9412e846c0627818a84352a09f44e3175d891987ecd1ef6846910baa0979a8883dbc130c0a3702a1351382ee07d01297c3d99117cd43e0fe0b46b0f6d040145efad338383086d4436aa1b591b5c868c03470347c0d200f67436c037580d5206b9036501b900b6c1233594f0bf90191c864646fba1bf11bf48630031d0c0480de40de7037a83d690e3207480386838b81c0c0746023605f800922849255ef0a4e80f5c8f5b453b0d3580cd0b39142a4814150848060d09b30bdf5a4b014155f728acf02430289d186c913e68d624bc0249223dc6928b4c0383104014493a11d520d60df74417a1bc811fc82de0da886d5436b236b91b5e868c03470347c0d20069203f72345c0d4206d806eb01a980d7206c6036901ab80dc806c402db048cd653c0c8e43232bf900df8863018090af7852740de717fe28fe40f8c870d07170d2580a0a8549689f04015a288bdf8200aa9940f8c853c0e0c29aec0da886d5436b236bd68c20c8e432321a300d1c0d1f034901fb95ff89efd03180345c0d4206a6035c81b180da406ae0362048cd5f1a344f437e21524152e0de70282a92290e1a0424030104d9995a2345d1a3cb30843460347c0da89ec20b1c0b6f1997b34a836a21b551b5cb321434601a380d200c9f05dd02a5c0db00dd606ef01b9019eeb0120c8d0c17021204d98493219a5159cb36e02aa89229127eaf6d033c26119418870614d7626ba603b343c07b781ed8146e2fd013db2a8894189ad399a607f28437011246868af6b596b81fc9a18c3dbc50f0a681461f2b2f84bd025ec097c056105638159435e286a14351235190d48868c03470347c0d2406a8035601ae00d9006d4037101ba40ddc0d760378034780db40ddb19d7230f80c8c8c8e431d018c06024340444370cd201ecc8f6747ad216d8117c32e054dd33fc07b323fb80fea0fe659a4291c45fee3f6e679c05ba19ee8100517be8f6747ad216d8117c0542195421bf11bf48de7037a8391c0e5a0e6e07030124967c805ac421283058583c249d0bd00bb7025802f5d0bc28cef3f090bde59a4291c40fdca42302db0ca785fc80542125e0a4e85ff8849143e3212099e54163816de332f19e3334a99b7017e1184e06150a63040145efa19a9192e064c02fe03fd90f82851a0236015082466ab9951b7837e90de406f5038c838180e8c04914333215a84988913e66f20f6f07b323d9d0f6c05b619cda21b808922a6e554781bc50c8c8c8e43790c0481bee0f5a451baa728de0815085358b3914d772aa214002851a07ad2a619422c2f79669408be051b8aa200f6484754323232391bee8dfa48e121bc80dea0748070301d182fc004924334223dc0c9c05264607a0fd8d6981919191cb01219a4221b848e2332f19b383fb866923f6e08008bde43030303c41ae0526447d840e99a60908c0fe407ee4919a15081bee8dfa525e0bff1533806f2037a81245092487c643a401d18090408f70bf00333d0cd08cae0327014c513ae149a146e054240030a375f9f2ff71fcd0bde44efa92b4dc24351946fc6b4e139e187a0a98a22a0a80098658031bf235a70bc647010bde4334a1b511b5c868c034801b601bac255143720337d184c063c159905f88335219d57e9ccb7d0524ae9d7eac10a0232ccca0334c1a30b8341a850d48868c034901b881bb6cc6a4d76323a0cd286d446d721a300d200dd603720cc5866fc3a5c19fc33ba50f4375a0a2a063c0c8d0716471721bc81bce06f1039c81c4054eeae1a0894200055e21b2d8bb084f28334a345d1a3c868c068f81b500dc406ec02f722f6d190e86795703040045ef22b9815ce2c7e0bbc7c32178ca3ce0bb80b4745a3218d4457c10050b100b9f15bb2bfc85fd88726426101bc84a2832d908eb040045ef21310098a0796451709da831a8645889932a8873baaefd1bde0dee54ef0a2e0d69af6b845ba0a291ac06d4851732a682ad013883f8a819a08008bde457302b9c2c84100550981fbe104ba387d0e20871143790379c0dea06f1037c81c280e6432b90417a11a4138c0471500e8580109fc4f3a134c8ffe1c1c9fbe437a839d8947491c5953c28e82974904d117c2a72046b827bc5fcc9ac142a88bec118de13660a34bec616ce06255ed706251238ac9c84c3029f843b211d209e8ac0f09eb06f155de86f4845f329a85db89668200a2f7d365a84c20382a38391c1eab8a037901bd40dec0df7038b01bd00e2a08e6423507c15105e84d802c0818050b122cde08d880761bee9fc3437901ce505241001133ea0fd48d10419116d0bde43f3043ad359017e2147614920d180d1f036b287f83f8a11287b741ab00d90b26a0d2291c640eaaf6b4360a866d238c4a392c3a82ce57bac47e0b640b6605b381f6157703eba18ac128e431401ce52ec206f225b10b860ba9318c18cc83eb916ce31e0426d0139009ca04e203dca14546492078c505805fa912fc31ef648b040145efa1d2138a61d2a17be866a4bf00c7d5174c32310b11813d51c3e8711437901bd40e7207210300a15c5156e0a670677219495a541005159e322c0417a588c8194249d17beb216429a8243809508aa6190ea13580c028739437903a1c0e8806560ccb0bdf427aa387d63e8ab4a437901830e24419a9641404f5470fa1bc81c6c0e3a028f029bd4b188661067db2048200a2f7d09ac04240300a4e4448f4100517be84f5470fa1c410e2486f206f381bd80e720e7a070381805183c8425123d199f62db0927429a81230121c31e251130bdf451f8c5b11c3e86f2039c818050c043171434601af00d8231e140eb04b109510cbb14f70bdf4335213d11c3e87104388a1c490de40de7037a81bd80de20e36071d01ce40e90070a038e03a5c0e420e070d968c7092fc03194432e032e819dc860157d73198828f01e3157bc84014493a19a92fc031ad105b214e156948acf055b82ad8091804880677212a1105e8cfa045f89668493a2f7d0cd4865c065d0198419dc860158cea2b3c0a680ab6048f212a109600c6e19fd092742b8a14d9154ca1da631a1e320aa004d50295229982b8c19a956948ca7067722adc0ae28a4e14dd20b06303040145efa1c151c1c86f2037a8387c0de80e7615b584f5826d1e1e85efac5b90de286f446f721bc80dea0def070f81d100e940e77027a213940c028ba733e90bde436c05fc09b9c2e9c4432af7a17be84f5427a26e6109aa04e52c3d0c5707d72c5511a2e868c036a017b90bb807da43ec2aefd05242f790b0c0c27058fa2dd82e6410010852121657ba20a50f192f6b07af2c2d10bb807d8589c832390dc48dc7437221a301a3e0690068b81b600d940d87188f881d51f5c853a03ed216d4146c2bb8619d0630188f019190dc48dc646e3a1b910d18068e068f81a401a2e06d8036f01b281b0e2075429d01f69623e0fae42da8aee0146c18a2186b078c92d08400986983eb9146c30db08e121b250d948d9643470347c0d200d2f035c81b780d380d8606bd881d50a7430fc43c622f7909f008be031b21818181e30fd453b03e1941488a9e02692b42865db0e3865db0fa8242053285ef213e0117c063643030303c61ca0f97453b01e311f0c8a9e0269014150e2c8e2e43790379c0de20710103284f5829601e3142060a7b50580149511f608b602380aac4ba7c1b6124f6868c058701b202c9413e0617886020c6d0a3603c621500112c0c57400330c107cba2f7d3144221903c62225853762103185e2af790bf209a720650a7603c623e19112c0ba754cb089615328840c53762049162283e1957bc63660bdc86d4436aa36b91b5ea548034601a380d20069207d721b600da406e403620323940ea853a03c622f79112c0ba7062b8a99453760f86453b03e5d4432049257cd823dc2fc0308f184421818181c170a17bc863202fc228d842060c1f0ccfabde827c248a8493225582a7419a54bda867906838cdf83232323960d22f7a4b362f7a124c8bde4334ac1a10bac0bae05d7843ad0da886d546d721a300d1c069006d301b600da406e40323232394b3e96720b740b8613408c0d90800892645ef219a54d7628310e0c22f18178e0646464721b510daa8dae562188ff80d18068e034801a500d3006a106d3036fc1bac1c22035301b180da40d3a049fa337d602425bc42a689ab80c62067813ce831e9119c05c505c3898450c2a043043a3066945edaa49c0da88dae434601a401bac06e403232323960500cdf5357302485ef231d80bf0863205d3a8058334a9ae84d548cdf4319031d96bac1b511b5c868c034801b900c8ca6aa191d0bdf42fe23f595392bdd451342f7937de19a632568b6f5f8b0fee47cb222f816de0a3710ec84758200a2f7d0aec0aee5ffb0bde45efa18c00c62050542fc226bd7eb4bfe87e3cbe083e7431d8323428dc0892ae860b1416c2130c054242f904d8109d06f206fb88e786fba37e90de406f5039c8393d2124ae2857282cea17be866a43170317ce11c1005203a249e0e0aafdf4379011701bee11d608028705470721bc80dea0df7037a011d108d420be183e1806095088bb08eb067656a52d874294048185b78bf1432569b2d4382a38390de406f5039301bd01cecbefa1bee8dfa437901bd40de207390727841ccffd4277d13bc84ce026699be8493a37dd0df886f206f381c141c5c15850951046c11cf0a37045d850185efa19a90e7207480300a195467741ab10d5c868c068f81b601bac0dc735cb0927433522ad8156e83320e880adf0ccd074a474b21bd41bde06f403842de785efa19a90e7207480300a33b90c040cef49b30716471721bc81bce0705037e2b78822c84ae85ef218d90bf095161b770fdb43f72908c0f7887e202db011b0130c241351b7a37dd2262a9ba2ebca9ca26ba37de08028927423d03bed0ef88542051ba55884932ace4334c100117bcaf624262013140f3807a502772b61173d432ec5b1c2f5b429d015080f24078c5b3b2e991757ab67d0800892645ef219a5174e0ba617588b659150c054402a303adc1e7607d407db812680cd80cdb07d72b6b54a90053c053b817b917b687da47cba2edc0bb805e203ec2bc605d9084020d7ea2c380d9086c943652365d0d18068e068f81a480d280698036c01aa40d380dc706af017e10c8c8c8e426f055c0219484ee44fb011c0119c098602182120977ec2f790be00af7059321b210d9286ca46cba1a300d1c0d1f03490345c1a7e0da6036c036fc1b9e0d27069781a701b8e0d5e0323232390c7406305c23040045ef2bb21109e04020d7ea2c380d9086c943652365d0d18068e068f81a480d280698036c034f80d5206d206e701a701b8e0d5e02fc211f80ca206464647213782ae010ca4318013b90f7289f602ad011c0119c05b6028d04668086085c502e0215e05d98247711cf0401422e068f55c2420be08008bde4967817e1206a86c84364a1b291b2e868c03470347c0d240d17036f0371c1abc040e4323232390c2a0636426604ee8875a95207ef4bab50fd0ba960802aeaa44172ea597538ba5d0facba9617be8bff1751217541f6eb65a5d3e8fbe07fdad96974e23cec1e9cb65a5d288a8603ee2d96877701e052c44ba510fa80fcf5b2d2d9f573da1d981fee10eb436a21b591b5c9bb143460347c0d20053c053b81b600d5c06ca037201f210fa0864656f883f79164cae700b252e695b2d0669435621ab90d180d1f036b0371c0bdc8bdb556f0c8e820022f7924868614042f817e10c1213ba080089264334a2a1c0a8c0eb707dd012680cd80cdb16d6a14f014ee0f8647cbab7c41f5cae4e43712371d0d180d1f068b81b600d941afd098d840e820022f790c8c8c8e431d0b7915b5e863002dd095200d1806c943652365d0bdc8bdb468b81a500d300d3f06d301b601b7e0dcf03470347c0d240bb702ee017880fb48d27069781b780d380d5e03ec2b8450be00c77030a818500c6c87b9427721568099809f60207211c0119c098602db014682334043051b7a120854dcace050058de682002100517bc85f8465b031e90c040c660607813b90a1009b7157301039090a045a020c016d8117c269b45bb817310b0a2df4437901bc41cbc082f423505b0872301cb0160e16b25bcc1b931532a41cd0e728e76437901bd40e020e0e10582bde86f726a854c64100117bc8d2e069b01ab00d9006d406dd817b90bb82daf07d72b6e45b7a847055732b72036f605f8445b2303c080404ee4284031e909c286e1468f8d5785ef21b651b6e868e034901b800d220c7a55e8a1420181e13ba130c04490d4fa3139532c2f79183e05f0030a818d909dc89f602380261808926a7e23849afd24f70bde503aa1b051b0c8d8743460347c0d2006d811b181ab80dc824af0bf106d20b81079203c62d968dd8817b917b6866952a50ad9d5ad26faa4d760c8e56c92b628dd8c19a50bdc8bdb433c9f848493224b8125e2d70455f815880a7899de0e720748083997f6835621ab90d180d1f06eb01b581b8e2b3e0c8d0bde436b236b91a3e0690036501b912c242f794a4805f84323264e036c419a5376205ee45eda2efc4aacab67434603418909c249917bc866942fb02fb8191e0648032481928192c066e066f03b580f08078607ab83efc0fd807fe07ff817c417ce0cd7066d0b13d5988acd9169dab50d09282d3c42b101e51174e07f156941b83849321e51594e0ba7049fa1fc557ca86aa59021e5259f62094049321e515a52093f4350a1a300da805ee44c30af940bb807f14839a11240e72939045fb09865a190400436a21b550dac8dae434601a381a3e0690068b836fc1acc06ae036501b90164c9afd03232103918f4883f057b020ec09dca48a450709f78839a11249c94100117762c4302f721b550dac868e068f81b480d940b7f423e0103935fa07fa43f8a11250be4259c0800a094166d214f00f2887ca45e388bc917b68482048301b510dac868c068f8345c0d94098602072b38009228701437901ce420e611a00fe32a6e443f01bc5446e06f20380891f964e879484370b32959aaac660f290794504a0afc048e207f144c3041cd0e7286f2038082f1d18441e5141282c7a16218261843001fea594c853a029e01e510f94acbc44370b19962b41001124caca9165422e9c0fe2ac4315f2817b9435406d5436b224fd0d1c0d1f036901b2816fe9afd43a32ca7157bac569600040083ca2b1f85930a094164ea8614462e0bc7118d0bdb91abac58835701b2813beac8213bd209416408b2350d1806b8036a036ec0dc405ee464728d5d629c24991a2e06a1049fab1891a3e06ae03650277d13bca3a5523a840085d381fc557ca8a5210dc2c68104a0b1dd174e07f15621a4719637a1a300d7006d406dd81b880bdcac52191d09264350824fd54ca07ca511f02a59045cb1984128b18e174e07f1560ca47184c3228f8493236180dac0dc702f721919191c84ad11de8ace82f104bc83ca2261918a414f00f28aa650f950794553281f29463854fe1edc879442a00aa9457de2bf4160e0a9940f948a36585d07014af2ac3d84932345d1a3c868c068f81b50dcd42f7d0e028e074382282490de406f606f781d200e240e8f0bf0013d509e8a53f199f1479027aa13d1132c228f111f0b07c0fe2982b100081f490fec8a7602ee087385234860c0feca8060ff5218503fb2a03c3fd4345d1a3c868c068f81b501a8c05ee45eda2eec178e42aa0802988e17bf0926435d235d90d18068e036a01a88dccc1001090805c80207220dc58fc2db8dd242e9c0fe28bc705eda8bc90da886d6448301a301a3e0d17036512c8856f07ef9058448cd0b6c91de3ec4345e41488739473b21bc80dea0df703808383841600a3657b9092645dd824fd0d42868c03640952d15748d98200c94c020041005124eabd50248a517d090c0431405b218503fb2aefc3fd42adc6774100108e0aae650e10231c36fa18da1c3e8711437901bd40e0a0dfa3eff055019dd0e0e437a81bd01cec2a7741fd0739473b21bc80dea0df707071f7f85b7810050a38044a094721ce51cec8e77437901bd41bde0df70707037b8365a047548452b95862b87718200a28dc08ea8474422e011a0417c2dbc166c87264727a1bc80dea070506fd1f8686fb81d10325685700ccd08ba105f09274839a1ce51cec86f2037a837dc1c1c2372446b84a895c0092782a087b5829f07d1829f07cc8200a2f7d358084f444d398b885e30cdf83932393d0de406f50382837e809509b2d49e91b2d4827099e081d0b6e54d30b6f057f822f81676908c4ded87268200a2f7d0a381ac0427a2139409c871360a3414420cd28cdf46eb21bb10d180d1f037101b6835a624b2064728f0d1c04265829343f7d18ae1ed6115c0bbe0238212b91a6e868e0d4d0bdf42ff02ff80ed0ad0e124e8705070b012f02544387d0e2486f2037b01d201d1c17e00ccb0f0751612b3a0e730bde4322a1840647419a50bdc8bdb45df9bca91e48505825686f34e114100108e0aae644538215c20743018322c1124388a1e2655542ac94623818940fe20fae03f081fc00f420fde07d781e801dee1ad3436c21b650db4868c03470347c0d4a06c1036281b440da806f006a301bb01e3e85421587a14f157c419a555f62a86557e2ac20159c855838750669455f033d819be85e41537a19080d0aaa6e4657184d82b509374bf042f1c2f64abd455ec8a9603e32a6315374abc85674a9b9531808fa0f8d06695573a1a1019be8bbf15372a6300f8ca831464f82d99308c2eec2f6416d046fc100110ae040e4242a13340a5a276a09b414260cf26faa0f4aaaba178e055512e0017354f802c3e124c86695069a1b610db4a92743460347c0da80d460376017b9178e0bc6383d2abe03d923db81ebc07b403aa01dc00f2c2a8845b38a1e836c4aa9455221c45554c82d9c555c2ab01069a1b610d1806d415588aa68e0c411203c6411203c74a0c5069c1f981fbc90eb4d6420d384bd812f8550c2a911551a1e5108903dba124caa9c07af01ed00ea807700df92a88954c8aa6108901db208903a7e551e86da468f835180890078c03c91af183cb21120787c100155109c455069a1014081010e70f1d07b243d820d38623818840c4a07f1075f81e801dee93b254ec07f2431283dbd199c8744437901bc4419c1006419486f1437901d10667411b1209c2a7809a414aa1d7ea99a41a410060ca809af06378c1e9058293a82c40b3a83b281e0035e2a0c6534e2f7e547c078803ca83c9c1e3c0f26078fa1e251db4078d03a803c590a82285b152a2a631059ca94915bca1360cd48a36026902a7809ea8e1f4388a1c49405886f2037a81bd80e900721074705f800cd08571465383438677415080802892745efaa859131e04c8075383b7c0f3c0f4f03d481eb01e5c87a143cd2a038112c09e7470fa1c450e2486f2037a81bd80e0a074803908381c1d1c20b00bf00124509248668447f8293c095084ba051b057185efa19a9170c290814c50a1e054082a05464b819301ede8f964667228d809a40e8e481b04f594a529fb8200a249d113e045103aaa1d61146c04d2054f203394f0a1fd11fbe87b543e4a28d809a404f5470fa1c491c4c86f2037b037bc0de20e0703948261808028491424921200105e8434059d216d43fc41005124e8bdf43352a6b153808a8e02a403eec0fb28faf47c3a28d809a41ff2027aa80cd1c3e87104713211800de40de706f781bc40e720e2e0394820bd0c028502458b016a059d4a2c05376299c03e32a4707c742f7d0ae00ade105821c151c1c86f2037a8387c0e880e76027aa13d1199ea53f0cd10bdf47af81d540f6c0f5b54ce215c041608705470721c210de406f506f781d101ceca4b6528e17e0149a0a4f817be870103a20a4e90cd08e0e438421950194e06f506f7839d90e1c1bd13342a4d20fc48fda03d8a22594bdca46c4d7628310e0c21b510daa868c034701a841bac0dde4fa104014493a2f7d0aec0aee075f03bd80fac07e243f401fa808240bfa03d8a1f1550ae059c439321ca10e5286f2037b037bc0e0a070e03a40381c1d1c0e26105805f80092284924334223fc0a5004a844871ad187efa22583dac1d81112c1d560ee288960ef90f6f444b07f286f7082f868b0329c3344249d094a04a65221074843a523a590de406f506f781c040de80708527506f2038281ce4525804014493a124509248480047f9be285efa1bc51bdc86f206f781d101cee25800cd1070446f7a582828e0856440023f9a0db086da43460347c0da80d463ec70ed7078703fb91ede87f2428e20018d78a6fd947841b510daa868c03470357c1bac0ddf06ef0a1144f743c1c0ee8a0584380a1c110de40def039ca58294302805849322f790cd2854a1461817e10c200645431a0337d51e68abf02ac01558127e8a3b05dd823e80a4489f6095d0bde43081c36853d8ace85ef225ec097c097e02b082b1c35e286a14351235191a8e868c03470347c0d200d2e034f01ac81b3e06d1036a036e80dc406ee03500369c0de006da03588a250515e1ae55466a17a84f8e7e1217bc866945eba2ee819bea84504f70a30c0bf0861049f10bde46030181427e41e200f2a0f27078f03c981e3e8789476d01e340ea0079043c5211280a82051c05b7a852926607f5820022f790cd28ae60573815d4080a040802f9017d0513e0b9645ebaa191090a8659387505ea0fc2218d0191ca079022c027ed512a89970fb80626823f0b7e820022f79098804c6020214898359235990d18068e036aa87f831a0cf78200a387d0e2086f206f381bc4416c86f9027202138417c2f6d178e0bdb42f722f18e1141a300da87062388a04490f65090e0951282a0cd30bde46eb2375d0dd8868c03470347c0dc40da7036d032390c8c8c6602fc2309c0c28173208008bde4573815d42e5430f850ba8ba70f1d285b45d38f0f94138a0c435a6280e50870ba71e3d0bde42fc218d80c20191650980474423aa235808d268f63f7c6cb61bee8dfa437901bd40de207390388a0c385ef29f84334c2e9c0f2a0f27078f03b680f1a0f2603a801e250f22879042a0871140a3805b60fdf07f0c365a40960cd286d8436d21a301a3e06d4037602f6d0bdc8bc63875097a14118a089174e1db2174e3a7e35e28d46468f81b6835a6280e05d381e541e4e0f1e076d01e341e4c075003c4a1e450f2085410e228147140342e9c3c442e9c0f1a0f2603c4a1e450f209c450fe19233875f81f880fc207f003d083f7c0ec00f1f47d783f6d0f400ef703f901df04f548c3e13f5a6bc51a8c8d1f036d06b4c0f648542028e09ebc3f741fb9383086d4434601b6035a607b242a009f0d0a289ebe4fb40645431a0301819be85f845579c3685ef219a50c820610031e017e119be8c0705dd0153067bc249917bc866945e382f18127e8cdf4e11015340c681f730322a18402fc428d809f027b64f5f1bb317bd278d124d0bde4334a15343ee605f853c5218400cf019160db086da43460347c0da81ffc4376253e8d6981ec942061c450fe19f82939a233bc17741f4013ab817b90da8868c036c015093cfc18c4fcc41fb9146e9e16124c8bde4334a28bc0c8c8c8e433d018c40cf005f84613818504f14093f45e381735096804b5107d88df8200224994c2284aa023e1acd84c3016d8117c277d428a828b80f649c454ddb092745ef22f7d0cd485e80323232390c60063102fc2307c18ee07bc4f7e8239d1bee86fc46fda1bc81bce06f6038281ce40e90072d073701c880c0297e0067722ae80ae2855102f0812a10b588bce058324c38200a19a912f4097b025f0159835e29e9f464721a850c7406310346093b10da80a37045f0307c18ee0bd743de27bf40fdc85e202db0239d1bee86f2038c81c901cbc074802d8233b93fca163208028669433529c0912f404be02b306bc53d3e9f840350a35190d48868c068f81a480fdc86d406dd81b880db40ddb02db02f5d191c9ae5066fa2edc0c600636467f818f00c040a37045f07bf411ce8df7437e21bc81bce074807170391c0e5a0cee42d621548160e84260a0b0669535d89af50da8868c0350835381b1c0da606eb0337d19fe0bc61374a14500a2a0a2e03d9271140a80098603f729afd246695e64149066943232341c0c780680063b0908c0fdc87bc42a1019a9130c05b60f7e822f811ce8df746fda1bc80dec070503a401c884d929b2a0cd48e1f4388a1bc80dea0748039085f810e842499124e855a02ae01f39095084a9049fa9700120e96be3dfa04483fff05ee51ea0bdb93449f4085ef219a5191c8646433c818c40cf005ee42fc21b59184e0d1f4d3d0669466b0319c3ed2323a17bc8669436c037584a7c9ae5066fa1b5949148680068f818180dd4197a0dc49c060dc90bde46070303c21041001124c8bde4334a2f180d000c7602fc230380c0c05c2447d823e8081ca5c0127f06e2437221a300d200dae05eda2f18178e708a4b5c05ee4fa001b510dac864643460347c0db006ca4b45092645ef219a54bda05ee4fa001b510daa86d64dd189520191c8646434601a381a3e0d170350835380d5406b6035d036381b4c06d806eb01a980d5206c60369037780d5c0d7a0365028e84b78a64345e302f1c0b8a05c4066fa24fd3ee60c67033c017e14c228615023e014c8219429ee124c8bde5306824fd4c56263a02fc21850184e173608008bde4334a7dcc181c0c0f03030337d0b848680023e01735081c885f0277207a820022f790cd2a61b066fa31d80bf08c0e0607818180b84847c0207210b8090804ee14f704004334a7dcc18ce06781308a11f0081c90ca02420a7b820021709095c883b15fd040045ef219a54bf40cdf4fb9819e00bf08615030a0309c0b9aa5c004838103914f684ee5096810782e142f790cd28680063b018f04b8005f845878303c0b9a8907053da138427741001124c8bde4334a2ee8177605dc12d707e1017b686d4436aa36b93746068c034701a4049148d170350835381b1c0da606eb0349c1a5e0d3a0372017c0127e8cdf4647219190d000c0e060789700081c8b0f02e52173516ee04b402102237c22d41001120c04b8421685cd820022f790cd291c212cf817e118ec0cdf4633819e00b7c8b7f441f0afe858785cd92cc82f6d0da886d646d721a301a3e0690036c01b280dc806464d7e1243898d888682c942f79181c06060b7d05f8430a0309c2e542f790cd28bc605e388ff83f2c05924593232390c8c86140607019e5292419a91c7407480cf78a6f8200a249d08f4257e38310b2646070c8e85efa8249194e065443870bde436a21b591b5c868c068f81a400db00dd6036501b90191c864652b3a319c0c620efb42fc231dc4a740ee643be214612ad42f790cd28cdf431e031d81dcca524428c018c8181c0efb459301df14aaa0eda445f026191bbc375923843b69174e077c52a41c188334a3758392c8aaf19bf068c0350893f85bd8b268334a335924141b510dac8dae43460347c0d2006d8036501b9090a41835020419a50bdc9bcb17b706f21c6f0bde4334a32390c8c8c76030a0337d0b248679109806ca843b1c2785ef219a5191c86464faf8319c4a488c76030a0337d46b0836e17bc866942fc28e010db08d06392f0400449321b890dca868c03490345c0d420d3b49ef20890a53058a0235107783190319cd6fc100117bc86e246e3a1a301a3e0d17036c01ab80d94247104ef292e40bf084de06178103915ec416e0de40de7038281bf127ac826064744188248c32bc342c11c149dc237e095088d708e90400449327f54411884705056022b8d6542f790fc210a64df885f8833521bc50de886f2037a81c580e28074a04f7833b90c70281e144e93820e93061c0c030abb19dd0669466fa18d91bac868c1b7705e609510c6f0c03066a43a401d3101d464ad140c9c3d0df90bdf4335218b418bc0c5f02fd019c4e1c41bc9038c219c513c1005124e86f1038283858105ea2cf095107014fcf0e0691df06a183712371d0d180d1f068b81ab80d94925e17bc86ac0371027790c2a191a17bc9af14f4fa1a850c2a8fde46b0337e08008bde43712371d0d180d1f068b81a840d5c06ca08532817513bc8c2f026f091c882dc81754928277a0aa212a208008bde44cf0182435ba103a124e88d6055d06b082544919c5edc1b5541d836ba0bdc9f40036aa32390d1c06de0c6d09264334a19e419ec0c8e437227e590d200d8706d708c54567416b13fae1bf2164c8592442f820fc207485f4200424990cd28cdf4df5234180d0804ad0bf28646841f8b268334a2f18178e1c224fcb01a30191c8dbb3fad040145efa37dd0df886f206f381bc41c4e07390717020bd13de060142300136018de6b7208028bdf521821bc80de20e27039c820bd486207c003e083dfc0f72077207bb03d691ef48f7b43dc227bc0c028460026c029dc18de1adc47172379c0df80a3748310518478d06f806fb81c040e120716071f81cb00e600736073f01d10146e908a20e62cea0a301ef2482007c003dc81dc81eec0f5a47bd23ded0f708a77120a070613762886e4823097a02db022f8473c2618919c100517bea3c846f3837980e0c0e56039d01d24105ea0b011e988fb90b1c23f50300a1360110e56ca0d9086ca43460347c384484be0a780a770f85068c035609de85efa19a90c800c97032602fd80c58333a0b7423e747fb23fb90fe4846002da88e785efa17a00c0297e0026c015c50aa4055102f088f681fb69b9302c1110d85830118018de0b5742d6216d859fc2eecfc24100517be866a43168317c0fea9b010230012490842281a0de41c5a1c3c071a4789070e038c813a4513c2f79181e063104efa8d8d0d181ab208008bde4334a19e4476684c403d50277d19bea3580d590bde4334a8e9013bc86ac434601a841b7e0dd6066fa2f9c124c9c2545570c7a91bc87f185ef21854141e239e04efa8e1c3564249917bc8c0f11c588e58384a86a24347233082002155409c286aa46ab21a300d1c0dbb034681039099854fe124ca38544b78723d0d180dbf18f509265050a1b010d1c06a2384b0bde4d7a8669868f86da83790379c0e9007202fcd09860224a31485b7811240924847550440e06823a22ce935446cb60802906b023a237dd1bf486f2037a81c141c0c04914cb981220417c2f790cd286d806eb0337d40eaa0c746c32303c1a3e06ae13bf068c1bad0bde4334a17d817dc0648032481928192c066e066f03b581f7e07ec03ff017c417ce0cd7066d01fe946562332085521a850d44868c034701ab00d7c06c106cf81b88466009df44ef21919159ca1184621232d50db1b83837001ab41b8c86b6430c231a37070926424a02f1c462e0400517922f6d120c06d450dd2839c0d180d1710cd040e84f78a0784cb8152852341b551b5ca0e741d9092650db025bc5edc87280feca292461f2306835601b041b7606e204efa2b39191c84fa0c6d0491424122f2917881fc520e68739437901c0409228482117988788215486a1435121a300d1c06c503688363c1b4e87be178e20b917b70400449328b35178e0bdb436a21b551b5c8daf434601a380d20069203550359c1b4c0dbf036f01b900d880b9742e5232390c8c84b504838217809680636463d22b3941ce04f90270050982430236825e4100108028927515183db941488739473b239dd0de406f506f781c041c1c0dee02492124511ee0482115721a301a2e06a106d3042a90b9884a90587012a1081c848634ad0400436401b440b248b2645bfa2c380af80bbb02072401c8554100145288bbb085521a851a8c868c068f81ab00d900d1e04efa1649164c883f443505ee50e721ba83fd28a3c450a881e178e0bdb436a21a301b4c0b9742410241c0922a2190fa52235455f088f8448c07d242aa01f0144d087014703a1bc80dec06f1039c81c4841860f6e4312886e80bdc8bbb085521a850d44868c034701b880dc00c7a0c8d040042492124511ee0482112a21a300da20b7f42e022eec0af810aa4351235190d1c0d1f06d383478443417320d4206aa035d036981b7e10aa42982173118f40bbb058707d00137e86250c8d221902492124511ee048804870291c446e1f2a0d7086b9434601a380d4206d50dc190aa8200a6664493c100143928bbb085521a850d448d46434601a381a3e06c8036881b501aec0da7068f02f6d441a07d2510c81249092288f70241017010b98857c0587040e85efa1c050e0886f206f781ce40e900e8f0bf00333d33e80cba0c030400452fa12100b90040e42be059085efa1fc50b6a21e2085521a850d44868c034701b140da20d8f06d3887bd0e028e07437901bd80e720728059d22ced0b1205800c03040042492124511ee048202e02173115fc8402161f040042e6214c110be2c3e177605ee436aa1a380d8c06d205bfa16f908f82bfa124e8df746fd21bc80dea0705070306e6c254411f0207415c50aa433ba438e249a11ee872e0aa415c6148e1f2a43501fea124ca1c450d5042a912ac83b642b82b3a415e18060800847050560237d0b44040e4463831e8322c36bd436c069203620ace836a21b591b5c868c068f81a401b7e06ae0372027790c8c8a0f18f51c640d43217539b305dc10be086083f8c36b85ed41001124ca0ac046fa25b8118c0bda420721b510d18345e0800a18d434701ae41afc054e50550277d0a488d5e441f01a481b2e8622080086ad03648277d107e0449059307f1827c217485d381fc50bb80579106285ee8200285f00fe2843940b30a3705b706e9920e68c4e0a2fa11a8d12c5029052428dc42b00f6e4224085640fe2a167434701b240daa0dc6064728360593424990d4406cd0368042a90b3c0bbe10ae02b3912ae0579168f06c44349036bc2f742db8de1410014256868c068b81a840d980dbf085521678177c213b056721b091b0c8d8743470347c0d2006d0035701b9013be89de4323231e9136e040e441f820e85a3c249912ae0a96105321a380d5206d005a3a84b413be86ae468f81b582f741628417c1001107e134608008926435401ab00d7c06c106cf81b440dc409df44ef22b390c8ca118085522ef8152c0956107884d1820021a891a8c8d4743470347c0d2006e0068f0367818f4859e04db81039107e083a105522ef85a3c22b835f611c20d2034ea1c1c86f5037a039d840ca20a43f7d0400441b099f820021b511b5c868c0348035381a7404b8446f210a4df8420fc2e0c100113bc883613b720bc0bdd068e034801b780dc80636191d06d646d7236bd1a3e0690034901ab80dc806c404efa323909f42b3a0d9006d4058fa16842f746b10200417700af216fa0d181a863fb22f7a110e087e105f05dc02bc8b7e8222021fc417c12a1405e33ba080284450220082f903aa6b4cc4241b55417416fa08028bdf428c813d509e889c704e31c4d85bfa1b550d1c1b4a0da8a0ab172f070509510e36071d0147853741005111e0886105f1bcf124f066a474783a58ff44115423841a306d341330099a153a14ec054a159d06d50bdd09862fd5104f17bf1f40191d06f1105f09ba04db85598200a2f7d20b284f5440f018a828be18064106169622ca71ca1d3e85400ea905420f2904924380a1c110de40def03a403a3cbfb46f9446fc23e8523c120087846f0c38e41bd46fd41db1112c1dc209c404d22c011ace1b8d06694371237190d18068e06eb0377819ee337e0a6429ee08008bde4573015d05a3424990cd28a8702a20ace83a40cee864f82a5c523c2a5c291421ec4ed432e8ccfc2a7809a404f5452ba81883884146502541005088c0441105f0de70e3904f44657202c8a2f928e83460ddf82002277d13b6842a043b840e8200a249d08f408f602480eda85efa1c051c0e86f2037b01ce40e24060144e384f4827104f485efa1bc51bdc984d4379037bc1c3e0e77027a230e8300c2f790bf08626436c21a306dd41a2467741550286411283d0c10052c462033481917f1827aa6ee4280c1cc90dea1c461d2c8def0e11201d09510e1f4fd1071286fd27ec90dea09c7374f0bdf43352325c38c087c14667227181d1c903609e91b2d045d84718200a249d117604a84382a1c191c1c86f206f381bd41c3e071a037a020bd138c1c7313cd0de7070b84bc85efa37dd1bf486f2037a81ce40e90074633ed0b6f374d1fc3325707b2445f07f0c238c1b503fdc17ba08028bdf482e82ced1674860142c082c58417c31bc134e04f54ddc850285ef219a51b7606e20322a3018feb433b92fc00cb7199f0aba021a8a278493a19a9151e054807afa7f0c3dec89c6027a27090288431180c4017e21bce1cb60cf218da35a699b837cb0bde42b086bc50d4286a246a3a1a300d1c0690037101ad00d621de2427b17eb829ca7e4c70fc37e93f649d08437a81398dd3c2f7d0e0a8e0e4fbf21bc80dea0e1f073b013d509e889a7253708be388d0bdf46fba37e90de406f5039c81c443f2e18060cd484f4470fa1bc80e3207480513a2ae867741bc80dec074807471847837901bd40e0a0dfa3f3305421e3f1f823f150c9e19ef09a709eb06e24fa021a30e1141bc871d418f0155e285e3f18249e124e88be045d81fd00fb212a20ff00fb607f321fb9365a64ae16de11d6124c9c080cd30fdb47ef83ebc365a48ce08028705470721bc80dea0e1f037a1c548f7ea2e9c0f14846c0f230bde431887368647425ec097c1005434601a540d90087a0b210669437127d010d1805de06eb0cdf8d788bdb834601b50df5c34185edc18c8f7bc19a50a2a056605eda341818f48cdf437021a386ebc100117bc86d4436aa1b590d18068e068f81b300db00d2f036801b280b3c05f84319031180af405a4459321064457c1b890dc8868c034801a841b5c1af10bdd0bde46cf81b500bdc85660d78a35191a8e8d1f034801b681b3c05f842cf018c8168c8604191d068c37d51f2205eda17b9177c05de3e350bde436a236b90d180690036c01b903e1c17e2124c8bde4334a6fa90d1806e20f87017e10db48d1f06a301bb0df3431180c64321e177c6faa0d940579163f05de0633817b9358c321e124e866a423602db808ea856c0280a15204f7c1fb908d81ef20ae01b2d4332a711c382c311864741005124e8bdf433527a1d191e0c9703260193419ce067403b501e141eac0fbe07eb83fec0bf80ce60e3f071bc105e84f5427a21bc51bcc86f44269013680de40de7037a83e590e880e17070f01c681c760725072f83a181c1c0e570332a797c365a056a0238a11d1114c08be045d813f8167c0fee42542259c0cd28ff645b701fc93d1e8a264271018e80b5c0fa6425e229d809041e9c431007a7c3d3086d446d721a300d2006ba06eb01b900c8c8c8742b00319c0a62865819bf05660d78a7858323478603d2a868c036a02f6d0bdc8bc638870926435081b30127e859e05df1e1f8493a190018fe04ea4537a122812ec058c0b63040145efa748c38fc1cd94417a1bc51bcc86f446f721bc81bce06f506f781bf80e020e1f071f81d101c7c0e5f039c038381cae074a073b813d509e89c720b11a1348134e04da061b81394183e0c3a061d8791c3cb285b205b30239908e888be03ec9b2d8493a79503c7487d50f2887e48493a3efc0ff497e00d96811c5117c08bb028002cf80950857144bb85b18493a3ce82fc01b2d0238a22f811760500059f012a10ae2897702d88f478f1a222f811cc847142db03ed8d96c249d0cd48b3e0ede078550ce0067202a903458365a06654238a15c5194c08bb02af2120412ee04ba048f016c43c8c721c2f7424990cd28a8702a28151830f6638635e29de24c9c06a18493a19a93bae1e0f475b0774c7634249d0cd485e80eae877643c048cff06772251c1f6c9d0145e7a17443c6c2f790cd29dc60ef1077a40bf09ded4e80a2d7d16dc05e205eda1b510d180dd6066fa18c40c8a8c87428a831183de43ded1fcc8515031906458334a1b610db4868c068f81b500dd876f617bc85660d78a19150c8c8d4646030347c0db417e23aea1dce3a9d0927433521dd80efc8cee4d968740508e28bce320106694ee3076c50c620cdf4ec1a376d387e6bc60cd286e2437221a300d2006a106eb036b835e21d2c19bf09264334a1758175c05d803ee03f9d17ae9b2d0e43a2298238c75393aba1da743b921df90a2a0b5f45b703239188c3bde17bc9d9744bd025ec0acc1af14238a32390d4288a60623018100d181d8646cf8710c2d342f793b069d2c436a21b550d18068e0366036fc0da0059e0e93a1454191c8c460302070981fcc8fdb45b70b5f8334a337d1bac8dd7434601a380da806e005eda749d0bc405150e7e875c47f3419a919fe063c03dd0cee8493219a519be8dd646eba37690d18068e034801b500d6806e0035882f6d0bdc9d27427b0710d12de096e0a1309264334a2a18150e054402a2815180eea092e024d019b00fb49b2d05afa2db8bf54249917bc866942fc21b610db286da434601a381a3e06d4034c81ad01aec06e006a301ac03a6e854402a2815180934146d0f7304f602002749d0a2a1af94e96225ec0ac21af14284a2038232c2f6d0bdc85e202ef073f47f3419a90f740c7a467f8cee8200a249d0cd485da05db074551c3e86f20378820bd08b8047144c30f268214840e8200a2f7d09ea84f44b11a2698186e0c3b0417a37991bce0e5f02d887f88200a37dd1bf486f2037a81bc40e22715217be9cf10e7ea30dc27a4100517be9cec4e78813d509e889a6061d820bd0b628de646f38e5f832001c4139ce8de703a0863985efa588c0c0284f54a1d87398200a387d0e20871143790379c0dea06f10717037e8105e845c04d31c4b86038cf78200a2f7d38fc082f4378a37990de886f206f381bd41bee0701070f81d101cbe0e57027aa13d138e409960b11a134809b404e5060f830e8186e0c3b0c26a333d199c8a86075b01dd81e7407d503ee03efc0f748f8743e6215c00c9c051502aa029d808e284744453022f80b6407d9459f0722439348ac70d78a1e350d4284924346023dc0d70149a391c85de0e4b21a30e47c19a51abe0d6706eb013d819be863c0a1506d417b70bda4e43a1b510b3c868c0d9905e202d88fb685ef21b510daa868c034701b600da005f8431905a58493a19a908b809a6027aa1c4138de8de70547015201c5c140609fc144209ea84f444e396238200a387d0e2286f2037a81bc40e0a0dfa38c705a54d6706d5822507e28c6285ee8417a6cb408b811c608028bdf43352325c0c980cce43a223a390de406f6037881c4835fc20be0de406f5070f81bd01cec04f54417a1358300c14150ad811c608941df20e7218060de41d12365a11c6089404481e3f09264334a1778177c6fe20d241a92138c20be1bce38ba140e8acf144d0bba19bf067919bf07f045b79c1d83088685820022f790c400c4602fc21b611b6e868c0349034d80d2208de446fa10640870103a0bbc2d1a177624fe28761c66144c3dfe124c8669435083758365c24fe36c208be37e90dfa4248a1bd4703424990cd285ee45eda2eece04c6f951a2e8d1e4348a1a301a3e0692037101bb01b6e6b9617740bc705e31bf8834601a401b5c1b8302f722ee837d42f6e0da88dae434601a400db00dd603721bcc849fa337d0d4886921bb71bda051b9be1849fa401836d41064207431dc0c7805f843188cdf85e38bdb8493219a50d420dd60dbe093f8200221bc0874103a269220be37929bad0d96a2d590e0a86f20e59135a365b0aff02d521cb50e5c8de706f781bf00e301b9c42b602b78503c25fc098212a21a0e2b3a22206b9617740d0619bf0475437e2379c1c5c072d07371b8286f38702862b9ba68334a4440191c8646465fa32f90cf0068019bf0e2e46f3871085ef21709180e05f84309018442e6c1b510d1806d80d699b9082f401308365a85e14382a1bc839b41c4427a42e9c130c1085360906d446d721a300d2006d806eb01b90d72c28dc23ac23fc24943518370624fe080284f5427a2135009c820be0802888e0221082f85ef21b591b5c8d1f034801ab80dc809de44efa32390c8c8615060785f885dd85ee82f4016a916ac9ac1057f85e1822a040e82f20cdf85ef234d80d5806e20238232390c8c8c6604fb017e10c2a13ba08008926436c21b691b6e868c068f81a481a6c0d4603488237d08e08454022b1aca8200a1128088004450417a1bc50de4070c038b022f8146e0a064503a2a7826cc1005124e85b205b302d9c0ff287f543f826cf0365a08be051b86cb1088004450d87020bd11ce86f1446b81bc809508716358304014382a1c191c1c86f206f381bd40e580e5f037a06c18105e846a02c50b5f85df8cdf8d9009278493a6c7908d4058a05afa39791cbe86f206f3837dc0e0c102542600130825441005124e9b0e0812a130009841a3d025421c151c1c86f2037a81cb00de805aa42c0882f8200a37dd0df886f206f381bc40e5a082f42c0822e82d54100520d6109a105f0401421101090d6e4269827ac10e4161c164a1a749ac50bdd0bde4334a31dc0c7805f8466fa1b691a3e1bb2124c897b025f093f8350a35190d48868c068f81a480dc406da06ed82f790cd28c8e4323231980c6805f8463b0cdf842f905b8d6a0a068360a36190d180d1f036c01ab835a6276e15ae141217bc862132ef04f544f3a146427541a383684237908e08428081d093f4463040e8c6286d8854f8966837221a406d74276d0854277e0aa215c60aa2281e0a3813d61b5c2f6e167686f20e4d04014493a2f7d0cd48c970326019341f2c8fa64d58012453334124a08028701438121c110de40de706f781bc40e380e8f0417a199909000ada14ad17a620e70def073b90738200a24990cd28a8702a2015140a8c075a075b81dd41ddc079c079d83e9c0fa80fba03ef03ef8093419760d042685c1ebc8a2e0d1d869ed14ee0f974839a1ce51cec8e77437901bd41bde0701332f1a3a4200a2f7d09041a550d1f21bc80e2c1a610417a1bd11bdc86f506f7838381cee060143050305c34c40f974d2c01ee50a34116420d70a3731ff1073473b2517d0dea051a070701ee532e60f9744db0662429741060417c1005124e8bdf4380a1c091c0c86f206f381bd40de20705039c81be41bf4082f4300a1170182e0c160427223f809508a3721e3073920e70401480f892788b89a398c169073851b8249d344a85950d14a121820e68739473b21bc80dea0df703808383808e2904009250491421b21c050de437da08028bdf4838211d10de40dfa439c81bd40c028e0607278305809228434166d0927428e04d14251c8739473b2517d0de406f503808383809229171024306400238c6711109e1a0307af21470a3d42f7d145c19ee07cba122009228701438221bc81bde073903a403a3c33e8180609b84dca0cd497e003342333d0ca4065c19dd0bde453b86754092284820cf0a1884188e05f8436ca1a381aec19e00a5d19dd44db01ee50a3465b20800852e435d235d90d18068e035601a34ca742f7d0e028e07438221bc80dec0def039c81d200e500e8f0300a2f7d2fc0066843060459059dc100517be8a370a2f81805336c65ba08008bde44dd826e80bf0840e46dba1a48348c1bc51bcc86f44835a1bc81bce06f505b701c040e4c0744039281d2809228bdf4c26a5f800cd0860c02ce217382c6c1bd40e945f8217be8dee4cca037bc1cee1806121c08ff0240101d8707037b832e620be0cd486f1437a261350de406f5032e01d100e940cee43290668820022f790d748d7646bba1a300d1c0d1f035601b640d3406b50284a142908ca8428063b82779188e17e209b40a370c72196b8493a12450924890e047f04a88417a459084d44590842c1e3132968df746fd21bc80dea06f1038281c900e720e060727841cc174e04014493a2f7d092284924433820bd21348425047f02db80b3884a8461d8243c2c6c27793228276e0db017e208028bdf4c8b0649c326e85f9061d8459008ea98814378a41ad0de405d2072301c98166e8847045f0584834606e288b20249d08e884754c40a37990de88de7037a838781c1c190109d10b6f045f047585b7011b023a42f7d186c191e0c912305c300c2f7d323c060143051919873ba517d1bde059806f7188185efa1805182c644e08028432231b0836081d09274c7c21bc51bcc86f443790379c0dea0701038b038781c1c04e94274263fd0b300474423aa2358117612a2124e84914249224380950895e04af85058200a6205105e85980c7421bc80e0a070e027424ff4221a8491424921be9282a86f51c5f0701038b01245282a124a13ac187b062b861f431b098dc07c321348c45429d80f18982b1f2f0a761f2f040145efa6304313618c34c62237dd1bf486f2037a81bc40e720e4f0300a13580c1c082f421a8459059bc1a3036a46270b11c4064206462160c04188a4200a2f7d316a8df7437901bc40e720601427302698417c100517be91dd0c50a271c09cc0c3a03dca59e9108c082f4378a1bd10de406f503a201d282fc00ccf45d3878c85efa18051cee8def06f7188588b8918d820022f79183e09c70272817e10f728f97436ca1a380d3206b406bb1837826a813500c0284e6105f1019027aa387d0de406f108b2188186c3a32390d201b9208028474423aa10c8bf8c100530ee249e08028927461f061910a2a07b944e30271c2c461019027aa387d0e2086f206f381bc40e0a0e2e0417a117008e288d6028696328c0481ee5308c985c43c625fc83056134809eb040145efa1e312fe40ba70c15860c909ea8f974273030e814ec0f86426a020bd0de286f4437901bd40e88074a0bf00ccf85ef260a5180e060503c6210012fe4182b027aa3e5d3068868c034c0359c0d74050942972215c232c1ae0148c44ba08028bdf4c032180510ce073949c80491827201394c0345fc10d180dba03c626055222086d9434701a640d680d760284a1f6908c40b6e023a237dd203286f2039c946d85ef21899183e06100308860190a1484e4035aa3e5d1a3e0d7714bd09c604e381e3108028bdf4bf902e9c09ea945f0300a13580c1a082f4378a1bd10de406f503a201d282fc019a2105e88b70951045c0a030ba728f3045c105f0bde46b381b600bf086100613050a87d722d9c2e9e1e3210ae17322fc015c60dc88ace43480d878254223589e7419a91a2c5d8a17be851503dca5e91138c09c70b1185e9508b8162a0493a2f7d0c8005e80238a11d508d808d6028685ec50de40705039501ce409508b3f0300a15440a028e2e4717a1c611bce06f506f781c400e6206fa0397013d50b70860a060b0213909602d5e124e8bdf470f81c5809ea8a064280a18280aa2060142542406873b440dc200c5e042f3c04f2427a2269c189e5d86080289274335219000bd00e1f4388a1bc80dea06f1038281c640e900dfa039081cc8105e84690238a11d12b0888be045d816e1095093ce463f0157013fe5b2a124e866a4320017a0134c045c02792387d0e20871143790379c0dea070503a4038b81bf407210399011c508ea846c046b016e1095085510280a14150a1c063802b8a1a2867742f7d0c0295e62ebb06f21bef092745efa18052c46873a473b211a41bce06f50238a1c681c1c08bb027f13cb85ef252192c3684da0b81a30f80c400c4602fc21b610db2868c034701b200da80699035a035d82e66851502b3015900f728bdb4883a13880b920a5e1f2f172003dca2718138e16230200a13d520640e1f438821c45105e86f206f381bd40e0a06f90385037e8b29c10010a1284620232a10b4085007da42c8215e40fb085b6023a237dd1bf486f2037a81ce40e22146d09eb0927450f823580ae284a8448b8257c48f41b886474135009aa587e0802892745efa59a82d76899604d3013481f0c96c844e381398186e0c3b027281ee5105e8f974378a37990de88a7603790379c0dea0df70380838fc0e600e5f07070395c0e94167a445f022ec0a000b3e025425b4d08c404b90284a24791ace88f7034601ae02914249d0cd4864002f4011d10b7085b145e7025dc19dc8d160ae304004b11a213c138c04e4099aa1ee51f2e94cf453b010680a4491f40d7116a04453022f808b807d84b3681ee526e45aca287820be17bc96a802fc215e80c640c8e46e321a380bb806d00b4d0400436c21b650d18068e036401a640d6851822d2096980238a59e80f7289c7028682358b3042f7d1bee8dfa437901bd40e7207110a0d04f58200a2f7d2cda07b94b3d237dd0df88dfa43790379c0dea06f1071381ce41c5c07110417a27bc09ea84e6050321828300c11c508ea84620284a359d0d68868c034701b880db206464647248e83ed41005138c09c7206f0401428a81ee5138c09c70b11858c111ac050d081ba11702c721652027aa387d0e20871143790379c0dea0705037c81c280e6456ca17be9645437901be00e1207160398028192b64860a0707218050dea39da124e8bdf438281ce40950860142a8830580a02910d4717a1bd437d4249d1bee86fc43790379c0e0a0e2e025421544280c100517be90320417a117008e28df746fd21bc80dea07390388902b82ee05ee8200a2f7d134c09a70417a18051bdc8def1cef04004200a52dc2bd4851502b3015900f72960044d30269c09a40f864a8a84cd5299e841a0a8b843b9105e86b8423481a3026340471445f04f243ec41005124e864002f4013c91c3e87104388a1bc81bce06f50378837d80e0a0719037c81c281bf407320ad9020bd08d256ee2ae495a343460345caf2437dd0de41ce60800840145efa5745132c09a604d3813481f0c9515099aa1039083415170417a45c42a5c0601460f953e8200a249d0c8005e802792387d0e20871143790379c0dea06f106fb01c140e3206f90385037e80e6415b20417a45c408e284744ac2222ec117c04a842dc2121816b610da080289274320017a008b8110d4238a11d5084a046c046b016e109508b4f02a889668200a249d0d7006d406dd81b880c8c8c8e431d018c009f0157f02792387d0e20871143790379c0dea06f1038281c641c5c0dfa0ac2245c411ac082f4254211700aa21416124e84714513a22ec0ab812a208008bde44cb02698134e04d207c325454266a94cf420d043b92a8414960f72956f2ac109be26e50927422e0269809e48e1f438821c450de40de7037a81c141c4e0e2e06fd027bca474100108028bde45efa53b5132c150a04d3813481f0c9515099aa533d083408370a8b820bd22e2151f0a97018052a7c868c035c01b501b7606e2087721495191c85650303017b90bb818da17bc869806b381b600bf08c4f08b80194008e28525427f022f80d7287d84347037189c7c249d0e728e76437901bd41bee06fe03808383808e288bb025421218123c8ba609030bde49b9231dc185e0646458fa371d1a3e1b2a2a222f7e0d181b6208028bdf4427820bd0de28dee4379037bc1c3e0e77082704f482002100517bc8bdf4a1d231980c6a14f004fba53cd109e04020417a510808b08dee4697237bc0d180e77036c01805183e17e208009335420c94cf85ef21ac929ac359a080284f2470fa1c410e2286f206f381bd40de20df60382838581c4e073903a4038b81bf407320417a27bc22e204714a650474834601a380db00dc602fc219190c2a4dca0800840e443d2345d0d181a56124e8bdf4335219000bd008bb045f012a10b708486021b22c5c16b40601425e22aec159e0cee4637050282002100517bc8c3e03100311809e885f8470fa1c410e2286d8436d236dd0de40de7037a81a301a3e0692037881c141c4e0e2e06fd0367c0d9c06910a4a820bd109e13354207220dc9014524c134c524608b8119a08e3092744f7811700a02847142a8812a111ae1f6a13ee84fc431a845885ef25185187c06200623017e10db2868e034c81ad01aec1478027a24d70a29c136828e6884f04e30119489cc2f7d28a6145f027aa51b426b21ee608008bdf428a8142508ca885704d3813480c028f8642728510c7cbc4fb0a1b45064284c1005124e8739473b239dd0de406f506f7837dc0e020e0e06f714478200a249d1c3e8711438921bc80dea06f6037881c141bf40e070417a12450924842227fd0a760a5d040145efa1358182e082f427a21bc50de4387e09f88c8e46b321a386e34100517be91040a050506d134c09a70269020bd0c028f864378a1bc80e02049142492120811ee13ed426d013941f2e8a760297243b90d74868c0d71105017bf0c36205504654216810a02c941208248c249d08b808fe0238a28190972050d0254227bd1c1e86f60e2b04014493a1ce51cec8e77437901bd41bde0df70380838381bdc43de11fc43ca08028bdf4380a1c091c0c86f206f381bd40de20705039c81be41bf4082f4300a3058886c313c27a4249d17be884f09ae04ef4277c851503dca271808d204f2427a211c5134e08bb027f04f390de407010248a12180950870647072379c0dea071a073b014490c321806124e8705038c812a10ab81442080085dc02f721b510daa868c03470345c0d72040e447d90ee88b893b08200a2f7d1bee8dfa437901bd40e720e060248a219c09e491af09e9068c0d750bdf423a211c5114c136d09c0813c909e88c170200222f809fc04d203ec23e19271e86e246e321b910d18068e03480345c0d720dae02072177011f605ee42b290ee824921ce50de41c0617bc8bdf4647219190c64063a02fc2307c18ee060143dca1ce90a248de70e35040145ef22f7d09b4086704e301398092287b94380a1bc80e7206014301017e118ee0646428521b890d18359e080086d8436d236dd0d180d1f03490367c0d9c0691020721f690b3c05b603ec22bd888fc1bc838cc387d209a86f20e0b09a704e386018493a271808d204f44238a4a3911760739473b21bc80dea0701070701245090c12a21f2e8a76026a8f868200a37dd1bf49019437901bd40de20739070301c44251c04914249213d108480867105f11780962214540a2c056603dca4c7516cc0b6708eea1f690fb08fae46fba37e9117c1019437901bd4134c07390388844dc251c13d2174e12f81f5d127f17bd0df746fd21bc80dea06f106fb01c640e72071102002100517be8d17034c01aa81ace06ba020721060105e917042348271809e489a70300a307c0c32061a04df8289d086c855a02411105820021005259e12d743460345c081c841802be02c990d9286ca43470347c1a4e0d2f036b017b90bb807d8422d022f8240012d946fba37e90de406f5037881c44249c20be23de11d61c3e13ca0d900dbb037102c9923840579057b818d8643c10010db08db7434601a480d9006910593215f020741bc80e724a3a080092b2420c010391a2e8691434601a480d9006e206db84ad80c8c924322e50b6708eea3eb9134c406608028bdf491da37dd1bf486f2037a81bc40e7207110727820bd253485b205b381f691f5c858a080ca4a38166e84f4430701398300c100517be928b07d72406522c8128e027a210d409cc0b374307060185efa31580c50180608008bde493d849a40c8c86e246e3a1a301a3e0d17036501039164c8592457d016182fc410010db08db7434601a480d6406c806dd81b880d220b26464721039107e0af6057d020ec13ee18da08008bde45efa490d0d9086c9436521a300d1c0d1f068b81a601ace0d2706978371c081c91704647215f0249a05f8460f831dc0c0287b9460b8271827942f7917be86020607831980c640601422d030d8226013ca08008bde45932164924640614020722be82fc44774912c2f790b6c046c03ec21ee50c640c770bf105b6204b0bde468ba1a450d180692036401b881b6e05924323232390c280c0e0bf1040048f7247fc22e2047448b203eb92424857c02072345d0d22868c034901b200dc40db708e1064683710646820022c990d9086c9434601a381a2e06cc069381b40081c91710238a2298240004f243ed21678896c26588984100509b4043204e3011d10f72916407d7247c4164c86c8434601a601ace455a0af207d842db07da8200a20bd0de28de6437a237b90de40de7037a837bc0e020e1f039301c000e4a0e0e073b91d982d902d980fb490250fb1040048d9810391a2e868d4348a1a300d1c0692036401b880d680db7032323239237a84da08e103eb90ba01164023aa462823a42f79164c8592457b818502fc42f7917be84f442792305c0c028c1f0314017e121963eba17be91ab48d7013c9182e413a17be84f1061b1032827aa13d1132c04da08cc811d508e2846208cf845901f5c857c164d06c843460359c0a1207b9423607da84530464c1f5c857c059324630364c17402300118743460359c2314116408e9068e069391308231046180a121ee61a4c44c2124e88d602710245c0950895e123d0bdf42bc015f80fb08b6f081282cdd1876163608008c3e088f010390830115505d38fae823507da8200a37dd1bf49162437901bd40a2a06f1038881ee5105e89c609e90b6e0fb505dc17af040146fba37e90de406f5037881c44105e84f444e3013680f7284650a130bde45b381880188c05f8436c21b650db4868c03470347c1a4c0d9f034c81ad00d9c057c02cf01f6908ca112d027aa13d1132c04da089822298226e07b9428a85098200a11b0138c04714417a37dd0de41bc6084088fb02690f868200a387d0e2286f2037a81bc41bf4082f4235011d108e285b6045301f610bb82d1e17bc8d17468f21a450d180d1f034901b201a8c0db705d3840d4214c8c460bf10bde461f818882fc4249d08b8084e4238a23f811ac12a209b404e202970f978200a249d1c3e8711438921bc80dea06f6037881c141bf40e070826812450924882f447f01170095084b908e30de7037c884e84cb013480a443e1a124c866942eb02eb85ed4100117bc8448022484039145c10a30862010391a2e8d1e4348a1a301a3e0692035401ab00d9006e206a3036dc214c90aa05b3818940c8c8c8e48652303859342f790bf086150277227790a78134608008bde422401124201c90a302072345d1a3c869143460347c0d2406c80371035181b6e10a645b3818940c8c8c8e4633042a80bf086140b2509264334a19b819bc24fe124c8fde07d7093f820022f7915cc0ae707d381f85200a905b434606c88200a423c09248e064703a1bd40dec0dfa0394011d5108e2cee080284220212811d520ea2cee124e8475423a2117808d012a20802907a0248a38191c0e86f5037b037e80e50047444330b3a8200a10c408680474459d237e90dea393e17be8629062706018200a37dc0e020474421884918378a1bd10de406f506fb81c041c1c049142492249d08ea847444af012e425442dbc0b002cee16ce06250b23040145efa40fd0de406f1038281ce4105e904d027aa18a8189e1806080289274388a1c490dea06f606fd0381c0922849242188121808e2895e0951040143808387c092284f542792313c10ce1032105f06f60e250ba70814a18807d742f7d0de28dee4379037bc1c3e0e77027aa18a8300c2e9c1f5c8b6702c305928200a249d08e8847542350235c1174045e0417a12a10de886f51c1d0bdf46fba37e90de406f5039c81c4409ea84f2461b03158300c1001124c8f5e03d801ed0081c893f468f2347c6a341001124c8d170350810390fcc24fe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21058 25153 == pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21058 25153 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124)) (b12 : f 12 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 65, 78, 85, 87, 88, 97, 106, 113, 128, 145, 173, 193, 249] := by
    by_contra hno
    have : (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b32 b39 b42 b43 b44 b48 b53 b56 b64 b72 b86 b96 b124
