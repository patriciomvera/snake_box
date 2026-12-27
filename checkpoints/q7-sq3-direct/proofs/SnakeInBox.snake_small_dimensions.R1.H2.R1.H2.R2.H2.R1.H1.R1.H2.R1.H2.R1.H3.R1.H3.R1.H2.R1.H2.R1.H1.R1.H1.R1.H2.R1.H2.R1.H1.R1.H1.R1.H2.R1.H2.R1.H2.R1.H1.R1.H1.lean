import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 97316510998665)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47830836371463) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653)))) (.fork (.fork (leaf 31337759301641) (leaf 31337759285257)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61027123585063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 135802505322675) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953542185) (leaf 35737953443865)))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286625992909299906))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 61029271330887) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 70926084186193)))) (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 151729562420147570182111414))) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456441)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8523833451) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4227389) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4440491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2a123ffcc77489a6039803a7c0f020f1b478f83c9b16fc12790a848fff31d7a2378094c0e5a074f01d911d9c076ac5bf0fff31c2214a40e70073a03ac83c180f8207c207cb03e5d1f340f9b07cf81f40c71207c4432e1358409a4638c4553947990b50639419ac18e4c3b84163ab2e58e41119e0469acdf278e65fb235d87e981f1aa3cc85a81fd352cb82ba016b8b3a8d88026c207c6b197a16a0c7008e5fc6370fff31bc239e80e8c8748074b816b8c5381cfa1ffe636f43ae01d951d9e0ed602d703aed0bf5479ac532054247ff98da11f6e87de03f062df82a123ffcc66c6362430c98b7c7fd415091ffe634d07fb81d141f6c0a17314e183610fc8992c435222d6c0b60066003fa23f7d1dde86710523847b2769c1509c5ea0542717018adc16be633971a201de314e58a710a848b8f431a22fec0bfc0bff03ff01728172e0a17c2cb11c430ec216b87e7c3ffc17f40fba07ff01ff1c53805ae0fcd05c847ff98b9cc63c8bae05d78176017f4074903b403ee81ffc07fc716981de5c5385d3e0fcd631c478d6299b18ca1e141e4f89f61ffe630d43ae01d951d9e0ed6316983a6d09a2629c075da1971c4743ffcc6020ff707fd03ed81f6e62d30777b8a701ffe59e1422407e48200b8bdd104e0e7a074b968c1c5f085fa2ed7873eb16f072e82a138bd11f7d8b7e0a8485c87174a17640c3207fe050b983610bf40fcf6ed7e2e888e261d8b16f0ef682a123ffc0894072c072f81d151d1e0e96050be1d882a123ffcc5a68e7a03ae01e140fb20fb647dd03ef8142f8626c52c852202aa01554c4fa591a1bdd18a648356854242e4218d5c5788bae05d782fe80c840a17306c217e80fcce10f0593e27482a138adcc57087e0c54d62b5c54b054243e962a682a1217210c6a85742cea2df291adc8d6f071f98a6918740c3b03ff12b30142f8362142f873a0a84e2a003f283f3c142f84820a84e29c43ff0285f0f341509142f84ee2389873a0a8487f9050be1eb88e202e3d0c688fff313e98a20c5128bfa05fd817f817fe07480767e27cb143e0d883fce1eb87ff98a11c5021d961ffe628043fe21973136c3ffcc4da865cc4ed0790ae1707ce07dd81ff80b940b9730b28ff787fd83edf0fb41fb19f78b7ca43f8a1ae9a78e0d7681c905c8431aa3ffcc47a8baf05fd019040c84074903b4031ec0ff8e0d842fb1843cc4b805fa0fcd05424523864b109a40b27312a03fad9da61fc6c4a20c6643160f7e871fa1c850e448d6f06bb01af01adc06c5070b81b241c3c0dfb1be50171915fc901c45bf12b90143612e3257705c870f5988b50bb2074c076b81ff842d0e0d8471fa35bc1adc622e42ba0df2acea417e87e7c1005127c8fff30fda105411ce0474023a825680eca8ecf040f82558c1b085f602fd03aedc21e054245938134838460a470c9623ab9c41e8d7629e301d899da61d821c340e1e039281719ace08e3f46b7836e81bb40e0e30ff218b0411e8520451fa15c014f413a60b80ac8a03150a3f87ff987c41fee0fb7306c217e80a848fff03f22291ecf641005c3b088272d18217e82fdd876a1ffe0744076383fbd1fed8762171e863447ff82fec0bfc0bff03a403b3c0f9c05ca05cb9857c7fbc1d20b3d81cfac39c8e87076301e300fb207da03fc01fe8c1b085fabf11040070de2205c1cbc074e03c101e101e3c07922ecf81e19c37e076c42a12291eef842d78b3a8865cc1af0b8f431a3865d1734061a061b030dc0e94076903e883efcc33a0fce432e186840ef484d105af814a0163c566302fd11ff54f24cbf646bb147a87bfd336008843321217bd1e782ba019700b5c59d442690cfae255c1001c3128409039c81cf01d1c60d842fd039ed0cb805ae2cea213486b7312ae171e863470a62173017f605fe05ff81d980f9c0fbb02e502e5cc2ca07784268985b50ae8065c05af814a0163c05fa23feb31a59af04bf646bb147a83df41f9516bc59d457d1a1ae91aec072508034793b0af81f950b5c59d44593936107ebc197008c804d2058f017e808840616619b21aa91aac8d5742d4032ec197c06600340819f0904e4935aa0b614543ac03e181f0e60d842fd176ac3e2d84e90ae8613b420022e3d0ab2055a055b015700bf584220bf583620800849e70902205811be0470075b83ae9c1b0e12a074d22d78b3a8865c0294155543ab464b11a8c85ae065d9675119b404361899a2c9cbb5b2036c23a85592eca0fa7b087384401f4c587042d4059b50a84992c45ad0291c0d488fc6675d87e2b08659fbabd8992cb06c23e990b5c59d44593936103ea43e990a84865c3076a16a016b40b5f03eb21dc9c1e4859004cb011009afc97ed434923499197c0660069b019a86fb6119a09a407d442a122c98148ef9da0a8484640269183800ee48a47022117aad29da86b0465d81a44163c15e60a50556242a881ee10fa88b2608c9211a61765835306ac14a0aaaa3bfe08c9833e0802893e4209025780e6173ae0802893e42a123ffcc0788cae02a50153029da86b04359232ec0cc00cda067b01a44197e06a43050a105411bc095b039603a7c0eca8768076b81348c15e85a802d710cdae8bd81c41d76d9cb421b1203c332209da44eda1d5566860eae4753b5cb8143767eac0e08574291e90cd90b5060744269182510c6a8641032103a3c1d9d5ebec124be569803063570461822518fe064003b557af875b83e1c0fb55e8e0800849e7038a237c08e007580763181d909240528058f159684ebcddd625fb32a881aec070503844d77874d2644024b43ffc0e8a0764058f56f087ff981880ff80ffb03a281d901e360fb707f781f91ba56e06342d45d2faabb59ec82690de70c0a08739039e03a1c1d1e0e96092e839edbb5e5dad02d70396d0e84d9d443a0216aaeb5c1721c0968baf0767167e03f358118c09085aeba2f59f043f05d1883ac03adc1d8c076a075d216b8164e5daf2ed6965022eec10010a848fff300d2102811bc0758075b83b180ec88ece03b501348c0520eba4593976bcbdc68a471d35054242ba10cd9bd5685a8032e01488a99a854e0523829181d34875643aa346453af41005127c8fff2ff32105412b4095b074f81d950ed00ed7026917ffd0ae851e642d401970c000566846cfa35d89aaa600266c18ebe83b1216a43b042d5c3b043aed164e5daf074da16b8b234054245239764d0cb81c232ff60b5b41d7c87606ff4a16a81aec53c50ec50e2646bb03af90ec0cd8302d5076282e4218d51ffe5fb245d702ebc0c820642078f81740174e07fc426917f480fcc8b272f71a16b80a848a47bd6b057428f3216a00cb85fcc42930f7e82a137f21148e2350bdc7077951a817b8d0a848612052303df90f68dfb446b7835b80da433c01bf432a880da086bc0717817f0bf66319aa97c862cbd73093e431aa3ffcbf0e85b102d903a1c0f1807da07f7a3fd809a45f8842ba147990b50065c02e22386d1c3c8e1f46b7835d80d780d6e06cf81b28bf285f93459307ea82930f7aafc483bb9163c33c0049d224edb3d61cc165fb8143879d42d5c7ef574787e3c15091ffe5efd2f71a1488bef68784078db767c0f0cddaf0523876c82a137c2909a45f72439e0e76c1cf6ddaf05238e5b8200a15090b90df0d2e8bb76290b505f60455d82af81f0e07e003eab0c0d148e0d76077321c22a73424f90a8486356fa52296c0a5c07d2032e0291c148c077147b7a3d6dbe9a33c003e4216a40f94862c4637519d03e5216a43e4415090cb85f4465f9a85a1bdd838fe127c854242e434d21148e0a4602a701544be4884692f93b0c0d23240d76076f23b7d0e0a0708039094b990b2a42725fc4818b064ec848e194d02e7c5c3612c20ee8b3c04e9f2790af8f81dd10f608f7668c8a790a181adfb81aec0d9f038281c200e425f155cc310bb13ce417211dbc8edf697334c6964ec862c02f8c93282ba01509148f767a1ffe0ffb03a281f301f6e557242ba015091ffe5eff42d85123acf0b7686ed3c3ffc0b1c4c012f55a1488bdce5ef407fd81f32ee1c1348164e0b2603f0b76290b5007d5032e5ee886b78291c1adc33c01ded0fdbacaf0fff078db767c164e1e1abdbc5eda43a701e081e3f7a460800880f039c83a3ef48d7b591d6e0f8703ef5e91aef717b4d1d9d77b60b90863547ff97aadbb268bae032101ff109a4065c2f5bb7b01bd7e077959e021ae91aec07ec5c0bdeb9af5f22d5c3f8c1de50a50211a428717a5079f41fc50b523fae0fccdeb303bca11228f2d47956f9486ba46bb01fb1702e07f142d50febaee9977b4bd4c89a6072fdda887ff97a450e72078207c303e1c0f9887d22ec9a1348bbde865c02d417a4d0a503ec1428703cbd163d2fde0ee28b570f910fff2f4303fec0e8a0f1b07db03edcaae4dd9342ba016a2e1141348bcee8559039e01e100fc05d936ef7a19700b500b1e25fb81e650a1c45adaa0b05c8431ab796918740c3b079303ef80ba205d42ec9a19700b504bf36f2f03f3dbcc8852819e02404aa5f43bd916ac0fee430903f6d97b8e05e6f948d6e46b7838fdd9fc1001bc9a8408020493005bb26be5642ba176b4bb5e0742472da16a83a041001171ede0b42ad02ad8156e05ce040701970bc7e85a805af816b87cd61dcabc780fa65bdfd9ec82ba02c78bc620aef50cab78d46f7f55060a1c1afb43cc2183a6be578740ee484421be92706597fe8c07034a286550c0c0cc7060f01e610fa88cfb0d7d95cbd13b6855004db35068294154d10aa21afb48f8230780d54a195065d815e51a5e043603ea216299b4c05ba13b2a4109cc3577c8a55c5a5e6d26977bd0cb80b1e2eff92fdc1e6c850e20c0d4239bf7177ed092433c0934149ec421b177d50a4c0edf45ab8f77a4bd125cc92e55cbe0ae85def5bcd5daaae8c216a2ec9c1001093c8fff020502058094a0e9e03ac03adc0ec8876a2ec9a13480cb805a803af2dfb85e823aeb075d348f9bbac8b571d7f0e9a59e0274f93af43ffc0b1c4c012ee7288c43b257731134d76a21ffe5dc966a807ccaee3a134aee0c3ffc1ff60f1b07db03edc512155ca164e0b262957176f00fa9764e0b5007d4032e01f54bb620fdb13213268108d455624294077487ed9595932142d78089167520b584c45b3a90f86b3f7057402d759ec83c2d70b87ff81d940f980eef4294016c2abf41509148f708a0ae948f60b90865c02d7176510bb22168477b367511c7e90125f475d1fb3f70fff2ebea15d0bb025d8d68f3076587ff97629a3cc1d921ffe570b2ec101ff01ff607cc07db83fbeab9531720cec10011ffe080f2d2a074587ff975950e580e5f039c81cf01d0e0745474783a581cf6cc01432e016b80b1c59d46ab18396d09a455836622814980e84ae950e81093e47ff974a0ae165d176ea8a256812b60765432e016b8baa6c1ff2d3a168ccb74c04d22e1d8760874da1345c4743ffcba988fb743ef01f82e8fc17211ffe5d3c45d701ff10b5c5d3f4249107fcb4e85a332dd3173a83f8c1de508904c2ba3cb063547ff974bd18fe0ffb432e016b8b3a8dd2c077b214a05f46d65242d15d1e2cfd974ad092574421ffe5d1c42940eef87ff823780eb00ec603b223b380ed40eba42d751e782d757fd87ff967ec7f7c3ffcb3d8d9ee02d70eefabfed87887ff81f911f4e07e607e383aec1f9f695ab4663b5820ff969d0b74c0fff2e81a3e1c0f9887d22d2f30cd80b5d676a0b90863547ff973c50bb20c3a061d83fed0cb8433607e7a16b8b3a8b7ca46b721f011ade05266f190fff2e7716a12e7643ffc09a45ce31fbf0749b461063547ff9710cb9c6864203fe2134ae1dc3ffcb8940ffb03b281f301f6e55726e1db0cd8131c0aaf054f015480aa8055604cf10699735641ba0369236991b4e86d446b781ae41aec06bc035f036580dc40e3f06cd01b981bb606ba0374038980dc237ca16b69678516b607f46e332b43110f60439065d21979197e8cbb065f0198019b40cf60340019a00cea0698035a81a581ef6dc9c03d43306913be5af0079da30781facd8450c2b0b8f42e4218d10c6a8fff04fd171ec1ecedc8305dba17700c480b9e4318a18980c540c864643818e5182e4c17056f02dd8471a0460163706354d25a315ca0ae86314e662311c183e321a080285c847ff8144411ec0482050f824bd120e1a4b028f22edd138e09cf04eba20b9136c09b702b303ced08aa10961ffe44ce1d10941d80f508f7b56d923369b8b68cbb066fdbdd82002172119b48cdb466f232ec197c06621707a19e019f4042602010276da0ae09bf4d25acb3a19b01348b876875a07c3967690b5c1f161ffe0ec703ed03fbd0ff20ff62d2f30cdacfdc17211ffe43362de9970a9175c0baf03b401ff10fcc8feb4593816b80cb807ec68f2b5691c0bc3ffcb83e0ffb03b283edc0fc887f445ad96751086c41abaca104016dee210541dae0ebb4593816b80cb859d4421b1703183669aac2ac3823d808f0047a024cae8ee38a41001171e8ea7450d96fd11974865e465fa6c5519760cbe0330033bc19ec067a03388276d13b491ec042b1133875d82d9e1f2a09bfadf3a337d38308cbb0757233d80a4c0a7a24078276937fe07556b97595a88f6113380ea4dbdd03aaa14d0149e1bff02ac229e8757506a6407c17210cb85a8442ec83f3d164e05ae2cea2ebec7edc2cdc1ffe43362de6a1da0b5ae1ff2080084016dd736b4d082a0ed7075da2c9c0cb805ae174ab67510a4c04360dff8e884a0ec5b740753a6c840ea48a7a1dc6015610a68040c43aaa121811ec480f4d26313387ff83fec0eca0fb703f236c280f508a1bb74906a64815c4cdadd1216390b7c17211ffe35a81c0196db41e76db74421b0b431989c0cba432f232fd0cc2ad6d065d832f80cc00662067b034380cf406710343047b0b5040f7b64042758814f405e90faf22edd14bc5b7d07b3a23d9942c18d50a6c053503120321939cc862a06bb01c84318ce884899c91ec466fa70611976572e253d093e47ff96d296f94c1ab06b721ae10d748d7747bda35bc0d720d76035e029e81bce0ddb06d3874e90dd205584ed00326c14bc0a6e029a012c1143e0f6744bb028fd11ec5a634483969a88f643ffc989c41a216b6967593a2c8d7606c7a1b290e420d6f035e01b481bd65b30466fa19c51976066007bda33d8197e0526053d0b430b6467d7a1ffe11ec1cd596c885a1839cf60d583ded19bc8a7a033107d7919f40534aae9093e42a123ffc19748661465d819881a1c068607bda149814f41da00faf218c514bc0a6e029a030f8153484b047b3a763412ed698e1ffe09fa1f0533da4324684361686221ec0872058e065d21979197e8cc6465d832f80cc00cc70340019d40ce206a608f616bc01e76850eb5dd586e46135a6087ff83ced183c0fd6430aa8a6508b00c0706c7a1b211ade06b906df01bf81b8c070103850277c0b0209f742c2a29bc14dc16e2b5a687da03fc83fdacfe41721b58c5a5e459396b257c1484362d41a2ebc0b5d4796b55211ec1684dab882e4218d50bb20c3a061d831f81f9e865c02d70ba55b3c685261be53594831956979164e5a8442e4218d5175e06000300830180b5c5aac421b51e59d108e73d34996796171e85c8431aa337d0ce08671465d832f80cc00cef067b01a680d50067a065f81a905a181c186407827695bb8572e04dfa17780c2a8c162d4596a110c000c06af1b05c8431aa30ec0c3c0fcf432e016baba9d69790b5d1ff60a84c4ce5686232e90cc28cbb0331034380d0c1d6219a1a23d8136e0a5f0a2506b043592359d1976066006638336819ec0cbf033939d3866fa19c519760660066d032fc5a18c4ce98a24c581686480f971833c6a8ef41509b4a80fa703f303f1c1e1c0e7b050b961c14c856936833a85424286016409802044123e94c1d82d4169251f3451e60f8911c42d1883ae80fca0e7b0b36a1248b47404d22d1f02d687e341509166e065c0523bde882a1226580fc4cd7f69a5253b52e4e47560a848996acab0464866d0401449f23ffc104c08270225012b81cb4073a03a321d201d2e074c2d0f216a0b43e8574a3cd05ae0e7d0542450b9685d0b1c0b1e039f3684eccf439fdb41a073e6cea210d80a84844803972291c6f7559420cb804d22d0001cb90a504eee219b22c980e828e6f42d483a1998d1360e0a8484420523932d83a0c3f1d0b5d61e214f448240ea5093e42d7167c112bc074903a6167516f755946b3b459dcaf5f057402d815946cea41509148e0a46077723d9920203dea0a848a47af1b58786cea0fcf87ff81ff01ff60fef2ce587e483fc83fdac3c43ffc0f988f9e03e958f483648369ce64c18d51ffe59cb432001d301dae0ffb45938134a5f9c3ffcb0fc59c4439d01d641f2ed0500f8d0b8f431a23ffcb33c8b9a05cd81868186c0c3703a503a5c1dac07d107fd213480cb8556303bd3310c0fecacf803f931ff50bec33eb0e118e04d15fc8aff46bb015a8157e0e1e085e2171916ce05ba219e0b2e87ff966610e900ecf07fbb41407ebc15091ffe5936465701528152e14ed435821ac919760660067b032fc0d485985439c839d80eb458f40f99593c6cac965c4b2fc873002690de69adc41348b29a59782cbba3968445d558a08954abe0802893e6bae2226c6f74587d08dd08de039603a7c0eb804d20c96165990a4c0a4f02941204474dd621537fe4367168603a9d13b689da640783ab9ae5c0755453d073883a941558154e593f2ca7223780e58075c2c42a64b086ce0a1b1d4f594c473d58a38200a24f932585946444d8113ac52d41401cfc58706378ae1ac7024480d1d350730074f94140787c3ffc0e8a074603b201d941e3762b2b1da11c40200a24f9b258889b0227012b86f74587d08d90fff2c78164980ec80765078dd8ad8200a24f9b1f088e60473811d012b40e9f03ae025581d7cd91942930eae832e164541d3684d1b10b054245238e04db0fa0d760378037a81c340e1e03928134808dc9c23085e217190ec0cd8302da816080ec4ac8a057fa72200b54055842fb02fdc3b32c14e5d2b50502c7a03c3c0fa963c60eb0078207c3587883af585e87ff81cb0a55e1d161ffe050a02ab02ab8154e58e2422501cb00e72074563a50e7e8200a24f91ffe58b7446f012b012b40e9f03ae01d95103e095602a136215148e38136c3e8708c1aec0d8e070d03878217885c6450d814381d4e8752475f21d819b0608c702e021d89183c08d7464d816a80b040aff42fb0f829a3bcb4321ffe58a22c5821cc00f040f1b63a50f0f87ff962ac0e8c07cc07db51388200a24f9b148889b0227012b8b0fa235eb0f0d0500fa90400424f23ffc08140816046f811c81cb4075803b22c120702438134e1183a690ec28d76085e330f116ce0ebf42fb064b10b540aff46a322afc1976069a165f093e47ff825680eca9c3a99930fff05938f978593a89086c7a1b251ade0d760723d573ac3823f1db0e65872282807eaac38a16443f55367abdad6181b0d01f1686dc06154307111245a18547bafd105426c312291c164e57b05bdcd65183b8a11228f255ebc4c8605426c0621248b04e0a470269160f5086c584642fb064b10cb80d464352232ec0cc00cda033881f8586068d7603909610d154f60aab0856112180e87520cb83db1aa0d050e050d81e690f4ad587ad6353a142fb064b10cb80d46435221a99197606600663833680ce20cc6168601f8586068d7603908f6c418cc87ba431653d982a12291cb03004d2261e264b10cb850540352219800ce211ec262181fa1a78e1fa6086c04d226c21604cb01b1ff63258b7ca66228e0000fd2d7b70fd138006f9504d22c0101f851dceb7ee032e014a0aac4855119e04957abffb560408901dd2a0a04c5b0ee9040142e423ffc15740abb02af02af81f0e07da07dba20781f4ed7ea0773213442f2c5243422402ab89d24cb2809a55f620a84863461b713da4298a3ef9430aa33d919ee860e065d832f80c728d4603408299a8bcc24f90c6a87d56614b0c0d1aec0dfa038402be90bec065c2378aeb901f5c85aa03ec3318c6ef80c8642da82e391c36870e46b781ae40da40701025822c1d16fc046905a3a317eb29ceb4508f064aa127c863542d8816ca6d047658352540647c741509195c054a0a76a1ac10d648cbb0330033d80d220cbf0352017210c6ad75c45d702ebc0c0006010301030180ba00ba7063b831ec3258577e42c715e35086c1c46026901f999f4a1fb23322480f04eda27690f548f7e43da226d8138e572e053d03cf914340534085984faab7801f9909a40b272bb7a10d86f94999104eda27690d7487aa6b97035d81436de2aaec0ad0c21b39203c13b689da43d523df90f68b3432b970286c14f40f3e567b1ce283bca14a04234b9750fd905c8431ab5ce10bb20c3b030f01348ae900ef64c960b43086ce480f04ed23d5d0f80b34304e38f3056ebe85a20a502168471fa39191ade0d7b06b701b480da233c025f9adfa0164e07b647e7a64b14ea464b0ae58ad0c21b39203c13b689da59a195cb836435bae0800cc5a171f040045c7b5c8109a41c4614ea0276d13b4999119a19550598b46c8609a421282aa0a1544143657191321d7138200a172115740abb040f1490c77355c3daca236741cc8077483d2a3b9d3322843692b1040142e423ffc082c09af026c0136409b4073103a803c1c1e34078e43c881e50081c041005d301758ade285a82b79816b8a3cc3c3a0bf405ae1e1d4bf8addf1c46a5b34629032e15ba90a1404d2aa8305426b6783c390bf456d9452383b6909a2136d23feb5b6d1aec4bf6078ba16a43c54375c0ddd50ce09a454bb42870286c0ef88efb458f0429431de1c4672d707886616235d81b2e0d9f06eb81bb81bec0dfa039081348a976854e02a895a75086c56770dadb5a7908900eda6ac395ac50bec192c463321e010c580f176769878a9f7ca53149ed2436e067b233dd29da0c1e065d832f80c2a867e06a301a040c0a060628bcb071423da749e0a1c1df236b68c1e028701df1acee567f076d359d80c648c67451b018980bec0efe6336826dc8cf846af05c7a18550f008605031602e791e2e84e5056f0275d0bdc924819ed0780451f218b01e2e8ae7057f217d8a8c31ff68db8150aace40aff457f3366c573c18b8147c1e0236a042f24f1c9d3e25fb2cf001aec08d746cfd1538200a24f911cc08e71ff30e9ba66c135e08ffa87f66b2e82d583bd414a2aa154aeda4823e3e1d34852826bc275ea6bc2790a0c0d2d68523821feab4c4132aa0cc7ac6b7410d80802893e47ff956b51136044e044f012b80e600e7a03a32206c0952065c2b202164473fd58f808901cba0a848634431ab58450bec2d6d4388a38991ade0d7606c78386c1c7e07250269023690a1c05c645c72286c1ccc85ba039a25314ab0e4f691f7cb0db829da0cf6467ba32ec197c0d46035a01a04a2f28a860533018e51936060e0328a32190c4c90120c6a87416adeb579dabf687114713235bc1aec0dee06fb81c001c360e3f0392831990c520c86432483118abc654679b4155f8114c235daad7c172165be8c560723a2edd1ade0c4605e7817941bee070003848386c15f4858402d0816e45c343a190b54534a1d10d5e0831aa19240c9016160a84d5ca44c7047b10992547b066fa64a80e688a1b065d864b011b48cf606c7a1b25901e0d6f06bb01cd90e220e47aacf2d090c960f8281cde873442690286c11b48d8f4364a35bc1aec0e47aaf9473546bb01b24ab5e0e8642d514d2809a408da450d81cd1ab0e50765684992c82691360c73fc18d51ffe55a2432e032d80cb207cc064321c951aec06ba6f95093e431ab5601ab0a84922ac1a296c0a5c09571be52111009a40d6e435c28a891ade06b906f3836681b760ddb1bc4a286c1ede8c570316013a4ac8415090a9951eeab0684480ee30b2702692e1a82c8cd8487ff81f32abed55c07bdd55edbe54389aaabc3ffc0d748d7603928e00e54d41498149f2046901e3d9e7006e04e1ffe51d00fc92fa36aaaa1ae9153e0aa60557035da8ec55590163f4f0a149e473569cfa298858fb87e829437c185c7a18d1aa828b9a05cd81868186c0c37030e01d280ed355268e6aad034531063557d1ac3d91adc86ba5151235bc1aec062a071f81c944898321a6f520fce47ed22c9899b0531d19e342e9a6bc2792820022e3daa14550642ac81568156c0ab7073b81e140f8207dc040701509142e04641bd483e990bf407d442a122c986fdc531d03b92291c088455242a860f4782a13096d7f3e1d2d48cb82c786f9e8a5e054d815e50cb043804348a34991ade0cbb03300386c199e0d2f03470355c0b8c85ba677f0b1e060f276c84d301e040f0837a9a55d11c40200a1721a59654cd455d02aec157c073c02e901754a9a847fd6a7621f55164c472b46bb01c201c7407211d7203eb90b5407d862b207b98773353a01f4e8448985305742a7154dd83dcb48fc0fb085a91f5d061203eab0c0d1aec0e2e0bf907d56181a35d80e420c6643dca18b00fb0d2411f5d05f62a6711cad1aec0dfa057d4c0582fd32ca8200a1721a84689af026c0136409b40e5f074f01e40081c041005d30175897f152ee0c240716071fa403a395a35d80d740d9706cd8367c0dd00dd7037701be01c4c0e3e039095129092454a70787217e88ffa8b570f150574049f21509148e54914a76a1ac10d648cbb0330033d8197e06a40c9610d9c1df68780453d152410a3c89860260b843aa2e548f853d16baaa3aa1e21a8e847fd449f21e010f1485aa078ba18b018cc8a3e454d829ec227c04b0595c216d8115e057c7da905424547047b1099232d30c96199daa30217d832588c6646a321a910d4c8cbb03300331c19b406710663047b2a32c16840ad22bea0f00862c078bb4b5d0b541e2aa6b80efb43c42e1f62f0c10d85a188cba46632b3d83b5c0cbb066381aa80d4c192c239f21e218c3832b6077da465c45327962127c8eda6a1ea11201274893b503e14a84120cc6ce0248a72650983177a1e1c85fa09b682c78a866542b421b07119214a52aa1df7093e42a1229180f008efe63af812c111fd1d7692e652de24bd01df192e40efb43c421161d0154d20a73a858e2395a35d80d740d9f038281c201c4c07212a069503ca8200ee759e0024e91276a07ca5570492a81930c92a0637b09bd48e7b9bd4815091d7407e5052394ff1086c2d0c465fa33190cc00cc7035901a9829da192ca56153e8430a053b58ffa86b04359232ec0cc007ba467b032fc0d481991240783d7d891487e1661a2fe7ca7a52482a7ca1dae29bfd2b083f0b4f613258d36446a321a9119760660066d019c47f3e4c6329d007e2a3feafe7c9240cc631970a1ee9127c85c843160c9d984e485f10247012c1227c8a9b0a219d36a769992c871301c848e6ad2ba4531049e443f8e17808cc84655c2e0e1a829da53ae4c96235190d488cbb03300199819b406712619241180964dfe60800849e5c6b125cc8ffe8cf6467ba33e919760cbe03310333819bd475292a91ff66ff6e74a0b90c6f30c6b37a9073d83ae80fca5391532111cada63a8d7602fb01ae867814ce60a848ee7452394d6d086c53804392a35d80d7407e145930fe7c98c607e247e32dfec34b91ff6a6fa1f861c4c0721a6c906356181a2c986fdc2f4106bb01c84a6c847fd64b994c100f4abf9f08cb874b51536438046b78386c171c85c642da81f89190c85be6ff705f60c962cb84a69a0fc65d68a64a908f01f8a92e745b60fc2c48a6181a2c987da23f2e21220eaa51aec05c643cd21c84266885f673590e2603908cb86490415090a94e8620ae80b1e297293044a6768ebf699f83a6916af4b320bf45241298eb35e03b0d4c9d0bf5356a8e56c7700ed712a88431692e846bb0319918cecab62555a81f01c4c200b089f14a105a061c9938c9531b6990335e03a7c531d59e0017da60a417e88ffad1ec4f21472b5afcc16da98cd2cc85934c34a973217e89af01d3e2395a35d80e0a07080390816547f12530c24a14ceb82a134c0516ae0a4724b981fa1a5fc0f4e4850847b0a5a945aea5ea076e43ba218d57f3e4c6308cb874b5190c8a9b02da8a4661c041509214a077469782152a96a415090c6ac9725fcf8291898c60edf476f232190c584cea349525d61d1c52cd42fd11ff598d2cd780e9f4c3b8a76a1ac119760cf6034882769a59c276e73b8eb4616ac4d780fd314ed435821ac919760660067b44aca4234cfa82fd4cb382fd47fd839c03c180f8437a903e223e3d163c52bc45ab89e390b520770695d874f89ac330ee9ac31ff69af01f260b90b2e1462b0391d176e8d6f05e78386c15f485a10b8d4a688ffb50501cfd0400440b948f43c34b31d67a41e29a52cd2a125fc04ba140f8093e50c5a4db513c42c9c4534a28450c5a4ba11aec048c0245081f01b2e46b7120d0f17692083c39164e2cf6114d276b89544218b4974235d840f80d9706cd82419267c0491453f1395a4b7235d80d740d9f036f038f80e42093b449d349dd9828cd7802fb416da92d22a6ca4d4a3214244824580da48da651d2235bc0d72062a2603ac8da9338b2610a692596127c8635446301220130c23a45646a35bc0dca0e47109a032190c9530220802ac9b2929229f8118c048820d90b3d4417424f90c6a84b0564c21b490daa8d6f06bd8379c1c9c0558453f8321998108c4665450fa75965454b82fd016a6378c1231047d29a2378c1001171e8fff04d30135009aa04d6072f01cc00e9c0e9f03c101e100f180f1b478f03c7c0f240f26020202e580cb805fa08e2013486f34521742a8948640ed88b5f077fa3c3d164c37ee19e042ec82a12291ce8741190163c51f11bce233d919ee8cfa467da32ec197c066206638337c0d200cde034a147bd088411ec0e73948050b50fa7e8e568d76038281c20a3e40af7457b212650ad40ac744838f9d00b2a0f1650478eff85ab878982a12291c0ed88b5f0787a2c9873a8c4960e0a07080390cc6a826947fd8232419da7de07ec83ad03c1c1f0e0f8e42c8816ba828418d119748cbf465d819800d54faba1b4e0dea0392930820d6530c9127e04b22619c7e687ff81190866c85a820d5015091ffe517a68e18e00ca38884d0a247519ba3750e474392a39391ade0d7606bd81b380d7406d5a29751a7049f215091ffe0a47052303bbd1ef68f6759e00404159060fdf46bb016a41b4e07f44258229ee8c8c15091ffe0a47052303f7d1dde8f7b47b3a16a40fe8862c0246518782a123ffc155c054e0523829181dde8f7b47b3b45310b90862c02461461c6780093a660a21b3945d685f1620f05c846b721ae145c88d6f035c82e7c0d9c0e3f06ed93455093885184e5b0b1ea2e30542431a22a6914ec063943030185537a241f61ffe515c0777a2d5c7efc428423d80542431a30f289ed206184617a40d41834515f481c03238907049ae0c68863963ae2913826814535a2acb8034392ad7e5487d44ec8e7c1c46a2a30d8f4817bf0187ff925c80f50d1471ef70fff141707f482a123ffca246b3c0a245062c0246029e8a27e33c0164188cd94662ca2a0d70a2e4435c8376cd25c3ffc0a1c4bf71e770fff07eb21509a23838032896144bd0aa80a17a22b0542450b94172883c15091ffe052225480e04d95060d7606d394488148e3bbe0802893e47ff930801274d0ea12770e474392a35bc1aec0df7035d03899d8bc15091ffe5108429102918148e4a901c09a3d9d1ddeca8306bb0369dbf4506ac1ffe4a901c09b2a0c1aec0d8e03648369c1bd40dfe038101c94a0de50ed42fb064b118cc86a44330019c4a1dc91ec07bda18b0a0aa1fd21fff43ae1ffe50e925488eef91898f7b87ff941b475c607a861b7142c55a18865e465fa32f80cc00c1e035a81ac80c2a8f7b42a1218d10c6a8fff2850143310c4c062c031501fd1190c8c8726bc8639831a218d51ffe063246332b5b517ec07124713a1ae40d780dbb06ed81ba4a16a8a1f45170311c0ab08c8642870326c25123cee08028a3f451f22198274c3ffc1ef6d0992850141c90c580c6656b6a2fd80e248e27435c81af01b760ddb03748287e84e424f90a9c0a7b08fd293c851fa28f9123c13a60802893e431aa3ffc274207a8683aa1890188e0c864b7c03f7d0a7c0c6656b6a2fd80e248e27435c81af01b760ddb070781c180b2a507603fa341e0105c84e9022b0148571f2235e0ae2091e0b4d05aa7c150fff0319218b00fe8be0a42d50fdf871fb2a0439143ffc29da86b04359232ec0cc00cf6065f81a9086ce2d0c03d42276913b68f7b640104e847b3c2abc0aa8381346bb0369e0d3424f9098012429da63f7e0cb84fc8661621551cc554064a090065c2825a15527e44e27c70268d769859093e431aa257c12ae063c031f01dc509a2065c029412a407026ca8306bb024e90d920e1a070f02e390b8cd02d27f4a37ed0d780722063322d182e04b5b517ec07114389235bc0d720df7071b838fc0e3c0401680d1406c524099d6041732b900860e6e2168c316e09181702127c8635424913f2912be0a5b0297012a812ae063c031f0197009a44fdd27fbab5b50e22871246b781ae41bee0709070d836681bb6070c05c7217196f720f6f42e0218b0147e891e96d34fe946fba37e91bf68d6f06bb01af01c2e0e1e0391017196f720c6667e585c08200aec5d15fe8afe4388a1c490aca0d6f035c820b91c36070c962705c846b721ae11af48d6f035c835ec1bee0e1b038601c500b8cad6d1d97a2bfd0ac80bb742b805c083160f6f832e01348127c86355cc4a16c4171c8e1b470f235bc1aec0d6e0388837e9d8bc17210c6a8fff05fd018000c0206020603019040c840e8f076703c7c1f360fba07ff01740174e0c77063d81ff1238804d202a133a880ef2ced22773819700fe28a4727c3247b119be8671465d819801efc8cf6065f81a905a18436704ed21ea9138e0a1b053d028390dca86e646b781ae41b4d2b1a9ddc4f78435d235d82038b817050d83fad0f5485aa276990db89ed23b589e630401679e03fad702e8d76037c037d81bf407050384016549e86855127b393d644174346d86d81a3a127c8565022b016116ffa87004380a16d81ade06b9256d01b480e1c10d111af057127a4a386d0e1c8d6f035c81b481b5c4f4e45bf0246c2d2424f9803084b05c7a8233890342e390b8c85b605bf12e08411e3dfa0802893e5f6882e390b8c85b605bf4eed82d513b4c76b039ab20ff93cc420388d76037c037d81bf53c620c68850e050d83cf90f54be0a5686210e410f60cba432f232fd183c0cbb065f019800c2a8680033a81ac80c0c2e30431ca22fc090b1d8a0802893e42a1218d17da2139e05c7217190b6c4ea404172109895c68d8f46b781b480dca3e340258225d8098a05584284029780f548a9a460f0f82914ec06155686221ec19748cbf484aa32ec0cc004780333033980d6412160c730b1f980904b0675201b49105c8d6f06c7cae382fb01fc50cb8040142a1264b1148e06a44330019c423d84ed307f5ae05d1aec06ba06fd02bfd15fc85656fc105aa5a1305220553815540fe2ceba42fb010052038bed106bb02e390d740df606fd016d89d480afe4417215c41fd685aa0c9621a913b2cb4260802893e480e2fb441aec0b8e42e321ae80df00df606fd016d89d48082e6571a363d1ade06d2025822df81fd685aa75e34ada022b293c82490100508c8065c02940ded57e004da602a7015440a1c0a1b079f21ea99c2e4e8342fb0319d15fe8afe5c372e1c8105c84320433824e91b3e8d760364838787372235e0802849e449f215090c68b9826720a15240a940a8702a3029181efc87b44808235d81b4e0e1a070f0e05c6fd08b8e42e321b391b3c8b6702dd01701183c0d6f035c825d8130c115746ed036dc1bac089f022b01608105c84e2057da2bfd084c056a021a014850c4c062e26f22147119760476067301aa80968061544a7a18180ce08672465f0331c0d6a0d67240904016705a53b5184e06b04a62a32ec0cca0f7e6710a1b391b3c8d9f46b781ae41aec06f9070b81c281c3c381705c7217190b6c05c065658455d105c889f02130de6509b8221a0802893a449dae38c091209161c7aa20b90d7206fa9589093e46fba37e91bf68d6f06bb01af01c2e0e1e1c0b81b40980c171a0802893e66df21b391b3c8d9f46b781ae41aec0dda037c8385c0e140e1e1c0b82e390b8c85c042db016e8183c097604c30455d9596089f02c1020b915f68426021a015a89bd0862602908f7ea6f2232ec19ec4dd67df3040042a122e3d19740cdf06a30353c0818904e426e014c825108605165e8b9e85c7a18d10cca0cf60355022190c2a84dc03028181813ae84e505cf2351d0d488cbe033001a600d6a0696035904a950c7289fe0ca30401449d224ed9b620afb4433820b9084005844380235bc0d9806f9594d040142b2820b909100430200c0e3d5171c86b902c101b2046bc35b94442093a449db2a91155d2afe170e8aaf170d0e1b46b7835b9be553649154e0a1b049d21688091405c6470db29aa00c4cad0127c9197149e21608171c8e1b46b781b480960848a10c5a24dd149c241a09a4e7420c6a8e1e0392924f885e42c7e405c10013ede2e3e0c68869149948d26853b4c219118cd73875fa2d5c1d34cc6a0ead4ce246bb0369c1b5e0dc7070f01c941cae4d57471fa39191ade0d7b06b701b449ac08b2602fd07e182fd07c4a600935409aaa26426638135663fed1cf8e2342c987e0333ae9aa84d5345930ebea6088e7b9214099099a9e8b261f1d05fa02a122e3d0c688a1710e3134651734061a03f931ff516ae077a669f818c90c583dfe127c8542431ab347c190c8c460324019280c920c4702e221ed516fc0a46025833494981a88ae025d211f80a1c4c6b5641a2719678090121b6d04361641aa2c40a9c0f7f596fcd1682e4218a418cc8bc62673333a47bfd31c08ffa8b269a27048c466d0c675360cce6a39f086ac388c4d0e43160f7682e4231990c648bc62673217a40be24ceb47bb218d599d2048c064321928188e4ce72676933e829da49720f4d06b04358a1ac919760cbe0330033d80cf406a404eda276932ee4c3a139d0542452307b083ba22d5c3f4416f80a7c452214371c6e0b90861205dba75942fe41ae81b3e0705038401c8423884cd642fb031990c59335e0bf43f3a0bf41eea98024cc5421b0990998e04c1012150711908844cc9239f21dc198d43dba0802893e4473024ec74dc1005127c8542665a2239811ce075903ae03b3c1dac0ebb5ff303a6d148e076045ab8e861b9dd31be65941f3a63b42c981f1c4c7603ea015098ffaccaa45238774a6542cf187e74100108028b8f47bb2c9d984e4891e02f4820b9105e07c624b98103198f409db44ed210b00fc2cc9365fba26e9f8142e3d98f88cbb0677834381a3e0691035401aa898749c19435221a950bc006600331026fd0d6406860a76875880c30b52b181d0d4610d5cc3a867b232ec0d6014ed6b0d0b8f42e601f950ef0c7fd45ab87f0859307d499e0024e909180b261eed050e09f9048c84e5276f0fcb048c06bb01c140e10072184e5093e4723a39391ade0d7b070d81b5494a41642601c1971c35c26e809b8b5fe0a848cf6433e232ec0cc0068c03471d1782a1232e93a36197a0e228e26438a235bc1aec0d7b06c78369c1af4732609a41d3e6f951d3e25fb2df281aec0dfa07130b5b5cded209a3feccf020b6c1001171e842c0273015e50bc02e7a8e4530b2085120020800849e44a7a229d12f40836900139c9718707e642c887ec8200a172115740abb03ed01f780faac7fb1f4f0b760ca3093e426601338258415098ed4c7468fa70fff07fd042943d442e3d0c688bfe0b01290f14588caa9970c17ea600c8638171eb8cb0c690b8f431a218700f6ab3631e7f26c14261070c0b8132a3127505fa1f4f47488ff5473e084947fa874701d29b9bc1001171e855a055b01f040fb837cf1f4d0b260f11477a97990da7070f01c95d04417210c6a8619061d030ec0c3c0c7e074b01da81e4c07d007df01ff80ba205d4063b031e897960fcf65ec818480cb8101c46bb038b80e42eaca0a84850a055702a9c1436050e07aba1e810bf44aac077b2291c163ce6b2388d25ea127ccac1077b32d95975a8df746fd235bc1aec06c5036901b241c3c4bba2588a12c1155c722e0802893e425412ec508604001446ba2ab809702e3a25c608d742372286c463c24f90cb84b8f425412e60973a854e05538286c97428d6f071fa1688366036e81bb43c51123f0401480e235d80d744aff105d0401440d12c7c9720101c46bb01ae80df12bda154e85a2127ccb824260826180b8c8e1e470fa35d80d78072103650236d154e18ca0802893e425821b491b4c8da746b781ae41aec0d8606c781c241c360d9a035d01719171ccb69440d0219c08604001457da235d0a1d2d020802849044172168a564424f90a84cb12428502ab80a9c0aa7050d81438148e4b30259fa17d895988e3f439021c850e448d6f035c835d80d7806d2037c8361c0e1406c9070f037ec096085c645c722bfd09880b7e046bb2b2c0b041166127ca168471fa1c851ade0d760369037681c3c04b0451f8171916fc0fee5b3e8fe6849f212a096548dfb435e01c890b4410059640881a022a085a11c7e872146b7835d80d8a4af242d08401471fa1c810e428d6f035c835d81adc0e1706f78387895d220ba95c8171a0cb8ed3e127c8df7437e237e91ade06b906bb01b480e1406c9070f012c111b6846e5f1a2131008ac05b9170f045402372363d1ade06fe07eda16d80aca058127510401441732bbc11b6846e4219022bd1d9c363d0d948d6f035e0385c1c3e05c645c7216d80ad20afb42b885c08200a236d08dcbe344219035bc15f68e1b1cdc8569849f2363d0d9086ca46b781ae40d7806d203850387c096085c645c722dfa565c17d83184100510340ae7057da15942dcc363c1c3640660802881a0423b8b2829401972556424f91adc86ba46b7835d81b1e0da7046db1ff0237424f90d9c8d9f46b7835d80d9208db42373000409824b8e954485a2127c9cc1503e01b29096086bc04c31d5886b72429dc77c24f90e428e4650b3235d81af60e1e0368a12f86b7235e945448d6f06bd838fc0e282d6d23a38f7ba53e893a82e4235b91af4a2a246b7835ec1bee071416b682bfd15fc856402fa0bb7836721b411ade06bc0388837edd8bc100594e2082e422b129b4127686ce4368235bc0d78071106fd91c38200a24f9086004888023093e422b011f88b3c231d1ade1b160800849e64f62237c08e00471025301d980ed20807020301280128c0eba432e02c78949299106515014a0171eca4f05cf2c560624a1d7a0bd2275e584d8898945d622e4460b4a1e02a1218d11ffe4a29074d328a844ee49ff4306030bd0d548d5646aba1ab119760cbe0330019880d180d460358019f019dc0d1e19738cca913b68997031b04848e8bc14a18eb42d580ec2ca22597b871080ea2c2440ebd222e24ffa17a44462c2de0b204a1a074d2197250bd200119b4a17b0cdd2277031a2c758435649ff430602b5c185e857943552355919760cbe034a81a840d6006901995218d81ffe05800563b26910b522dee171e863445cf320e01a8c86a444eda32ec0cc00cef068701aa80d640618599521910191c06060eb789bf824f218d192a849c54295029581f340f9f0251012900f888770432e0fd34939a046424e7a32ec19740d4624e9a198819f43e7c189287c682a123ffc19dc0d1e2595054247ffc9c782a123ffc388c8441065d232ec0cec0d1b259549b847e721de90cb849ba4e23232e9197606aa2118247c0d7ed0cf4905f08ae171e863464b8b268917f60bff02e502e5c2552c8380355235591aae8cbb065f01980197406810e230197243c418305908a4260cb80b1e239f0711892e4497a0d90926600edcc25b0ee9052805c7ab20c624a0f3643d3325f40c308c2f639b230581976422a467b035d813b68705038401c840bbc474d4643818d54f20859514878fe246434cb643ee2328a1eed0b8f431a30eb465ee34ac6901077642d48775a41e8b8fa1e511f08773a19700a511212127c8da70370037381bd40e16070f038d8591212c20d740d9b06cf824e959389cb40ceb035bc09228d8606c78118808b2235a0fc2b8c348c9235da1bad20c09278844203f281f100cb8448a4c91a1638183c07e15c61a35d89240c94245538143888681e6a0c6a9dae1f688eaa50b8c85b52707065c249cacd603e25242d0b1c4933458f07e58d7e2143a41442c7a4944100584e4848e048f020b908ac3ed342a701544387874da923e85e903f0ae30d1aec07ba42930c9d86ff61f8a9234483804ed31229838b243a171ec91404eda17788914c36e24c3067c43300355c89149261430281f850f34850e8489488903f28e178917839b52467acbdc0f34c8fa467b219f11976066006a301ac01aae10968915040045c7a18d513b689da4952026d80bbc04de03dd210310c30b34307afa139010ac06aa46aba14d00f4a8cbb03300286814f40cdf033704a0c0ab091ec024b2379d1bd4847606b7835d87caa070407070391c0e420c8642ca8fe2567ec1509171e8634641c02e7913b48d464352232ec0cc00d1b0355019c40c308c2f48f61122924ae89ff8de90400424f22e3d0b92472f2445030bd658821a20355235591aaec36e21d6832ec197c066003d2a1e69199e06790697835181a9e06b0033c019b80cf80a1a04eda27696f5009c7240101ee9668609bf47afa29e810740534024b306e8120e471b431610d691f8c897b02ce3282860d448a85ab82e3d0c68c87045fd82ffc0b940b970954b20e00d548d5646aba32ec197c06600340921d035f807a9612d8fd7a0e901e790a1c42441faf358604eda2769171ec8461cda9214d90b20b9e46a32351d19760cbe068f81a440cf4485e242e0579820021078563c100108580c1e139d040045c7a17780bc009be0d2737d2820022e3d185ea195035530db81976067906a302739173c842c02f00579820022e3d17ae0bdb027308688432a0579420f040c865d28689381c8cbb05eb929e85c7a33d90cf88cbb0330035181aae12a9173d33211f9d1afd4287047c11e7e8d574330019f0a60507483cf414983df41970164f208a0a681110714d386b1cc481dd1902a8aa7114d235d80d740dfa07131148c5ada39bd6fff38135c09035d87186dffe5a1807ac44edb20084ed41d850b543afe6e28473e08eac7f7820022e3d173c89ba0ea1a213c4e7410015b022e3e64b6150a450ac75013b7065c8de304b541cb0591717347e31b8a11cfc08008b8f4232a11701176382f23f3232ec0d540c2f50b7218301ace8b9e46638dd100ce51f5208008cba066fc7d48200215090cb0054c0a76a94240d608d67465d8331c0cd206720232a117011764717081905498f89054242a5015308f4c054242a6053b50d6086b2465d81980197e06690348c7a8820022e3d7160376a5b8691ea10d228692469321a51432a8cbb065f01980198e067906a3019e01aae0cfb030c31ea90b9205de0276210a44e742e3d38488c4615eec75a15ed0400424f212880f88b2f223c611e4919760cba23abb1e0d0cf88cfb43300331c0cd4069402332107057bcdf7c7ebc19980cd20cf603488119945f2229e37e84783465d232ec19ec069104eda2bd913751cce0800c7574206219f119f686600663819a80d28727e19748cbf4663286cd19760660066381aa80d6406a67163093e46b72721524ce8d6f04c3290b88d98110471ac12ba1b9dae17870b8386a29db0542453b816f04bfc122414f6147a0a6a56360d64866065f30400423331c70232c100113b689da63a8219a90cc00d2665d3040042332e360232c1aa00d540c0e0c31380942c8b988a39f1c3f96818c67865d2331919760cc7034881aa80d4c90a671d84aea19748cbf46632868919760660066381aa90d6ce368617c38980e42c32a171e8b9e5bcb22f6c94fc2e3d0bd40bda165e0c2f86f503878217885c6449f218d56f84911d432a9cf086bb01c8418ce8c6643120311cb7c41071bbac29e80a428558486b8dda824f2253d163e411a08008b8f48e4afad4081886600cce832e90cbc86615f71a345c0d1c06b2065d832f80cc43a54023c0335c19de0cf6034d019b00d3209db59e5a1650137e8a6745df817809384323854d41890188ecb6e0802854242e421190866c45dd420b026bc09b004d9026d03a781e0c079007938103808200f0e459391b290a4446da05238eda82a12124808900a4603c023bf9463021662367215380aa2466e8cab2cf60ed704ba1267c862e0a848a17232903b69089046b6167b08a693b5c0d7606cb81c848d7885250f0112e850c5a81f0120c933e0f0105363769054e02a882a9c1436050e077db1a943be453b50d6086b24a62a32ec0cc00cf60687032fc0d0b19860800854245c7b19c5136e0a5f233e01e018cdc4692465d8199419ec06800ea1a276d09c804e523408886820022e3d197406840eb111a011a1e8688465f0198019ee06820ea1a276d09c804e50206306fc5cf4144908ec093b4d7c1c6e86a321a950d4c8cbb03310331c19ec0d0e0343033188cc2276e1dfc9c3c43c02122632a41aa91aac8d57465d832f80cc00cba0342035181a1e067c0cc8a10010a8487804eb1119510912465544db8297c3a86851242722cba8d6c8efe849d24ad828f4124876b041ff2315215380aa20aa7050d814381df6877c42a1318bd086c2d0c443d810e419748cbf4663232ec0cc00cc703400346c0ce206b20353047b05c608976029d02a6914be1c3c1dfd45f71f5a8667423d83a540f15462842930780a2fc01e218c128c1e0617acad8232e078a514c81df18c3845f778e32d0c443d810e41974865e465fa331919760cbe03300331c0d000d1b0683819c419fc06b20353047b2304479e877dc12790a848c1e0c91a1855656c1197046da8a6408b4077c571821818127e053a08f737c7821b45f48200210087614ee460f10b87d1c61a35d81bae06ee22f083bed8366be0a023b03c5d0f1488f603c023bf90c58051a454d8a3e83c0229e86f165aea3fde236e093cc5ce425303adc0ecc0769075d22c9c8ba40e9a4224367482a12291c0a848a177d99040142a12172186824533455d02aec0abc0abe03e103eec103c041102e90175465940fa762a583b99148e0542450b8ed608ab013a4421b115311aec06ee0384038e80e4245ac429307b983dca18d50c2407d55d720e1f4232e0fae62b201f617c1407a44e96a29e88aee0f5e429a014d80f32c58a06432391d0e4887264727235bc0d7206bc06bd8379c0e3406e1036a84b3ce4ec326c0c540632451705865147c8a3f44bb02dfc138e090702e3227691c368cf646b7832ec3a828c168021093e4288823d88ad68d6f0369012c1118c08da488fa26dc3830ebf21bbc0700070d8f2140b8ca9204ecc90fe849f218d5411e862c024702d1d0c6484b042df044f96534064a0c4b0a1b028701e910f32c54c46bb037e815f6843620d9a3eb908f4f1c671861f56127c8448057da4e911bee86fc46fd237ed154e050e06b781ae41aec06bc03690391c1b0e06c9070f042f10da005c6449da25b8a8ad14310a440aa71ed8a2c9c8a4045295be5211206fdc1dd245348d76035d037e88a4639d90ee904015f69b0d99d54c1509142e4512114d235d80d740dfa07130149875d62d6d1cde81fa55d2a1fa26f949d3e1bf701fa50a4c2e951eef054261b08285c89548436225581f100fca44c603d2a286c89f8bb580773acf014c850dce0fc2863545930dfb87186b3c006bb03b9d0df00e3a03908fe7c232e1d2d454d90e011ade0e1b05c7217190b6a07e25f739135489c2ba2121c18fc6820021005171ec4cd05cf217a444c490fe422b020b9084c3b2e081905dc0e4d214d00f3489ba0e0c047b07446e9521a8c86a4465d8198019b40cf60338b9d3a25981f85164c37ee1c61acf001aec0ee760d9a30788868079a4287011607f3e10ee429a03d7d11ec1f8a29da86b04359232ec0cc00cf6065f81a90cc8c2c9d70d4150988b88caf032c015140a9844a143e222c9e1ef418d188c40639435821ac50d648d66465d832f80cc00662066d033d81a0e0cbf0352033fc890e3b58224522c9c6f52b7c0363707a543f0a286e12dd11f076b00ee743dd21f85164c38c35892a35d80aa21b1c2043040045938dea538462f485be0014381aec06c403648369c1c3c07251c61842f10b8cbb6844178103188cc1d435bdf199182002213c10ac04997dd107e545938708c5e908d761c618fd7831a30ecd0aa20a1b0287111490c7007e54954b07fe1af50f690b1c43df221e01e9538462f4846bb0e30c3d34150919748cbf466326c2d19760660066382a1809fc0680035901a98ddfc3078880a079a43f0ae30d1aec443421bb0ee782a1218d186dc0615430301814883e14c520e2818e513b48a76067b219f119760660066f8749d0d1c11ec09118a9a85c7a18d15a188439043d832e90cbc8cbf4663232ec197c0660066381a001a3606b5033881ac80d4c11ec031ca2e795c60a38d42f48189913142e3d0c689c231c090bd2186bc8d761c6183cd90fd2bb725f0530db8105e2d0c421c818551974865e465fa33190c0c0605065d832f80cc00cc703400346c0d6a0671035901a9823d8063945cf2b8c1189c8e360f889c2317a4235d871861f1a093c863461e8214a814ac052c03e221e891e5cb9a486bd43b721e090f11183c10a50617a1aa91aae8cbb0330035180cf866460f4a8b271cdb07a6a1dca2c9c38462f4861af235d8718619230f4d07a54c918ee7824910d780f74c2ed0fc337a903e201f9487580ee7589287e1997bb35da0ff90e600fc2863545930dfb87186b9c21d54a76b81aec07a542da81c140e1007211f0501654190cbf891f8d0634431aab431197e8660035910e100f4a90a542c7076b80fc2c2441d54a30780f3485b5030aa32190c0c875684b61f8616fc05be201f0c868200a24f90da404b044630236908ac0458041722179e414464908ac10210f7506ba46bb0df09223a8a7f39ef06aa46aba32ec0cc00cba06a3019f05a1866460b6c0582022b0465c71f02bee0a848a470523435b85938df005c350d1a4c870d4a0c6886354313018b00c540fc646432ca6e0d1d0d355c340ee759e02dfb83f0d0d196f8007ba47afa40411aec38c30fc30ee74e118bd211aec38c30ee90fbf07e722c9c67d70cee0a4a3dfe4c7c2cee5c341c2317a4235d871863f6a171e863447ff815d084428619030d030d8186e061c063781d281d2e0769076b03c9c0fa20fbf03fd03ff81ff484d22174a1428155c05510553814381e7ec2f3217b90c0866c60f7f43dab0c111aec0705038401c84860a077a458f1096423d842624483909b084e41fda85f640421fb48b26718705424523829180ef48f7f43dab0be108d2046a08c90fdaa15a901082a122d7c849e8a470ef50436022101de916be0f7f47ed22c982324b8c3422b2766a1592148885a28436032e10b840884422b0ef50b5f03bd247a1092a0494065d2197919760cbe05ad01a680d3c07f243fb216650aea2cfe8578c2ce05af877a85ad01fc90fec8b1e056b0100115ec86914349232ec197c0cba069d834d8167e8927024305f182ccc15090cb80a4703bd308ad678086ba46bb03f69164cdf622388065c21181093c84c6b3eb214181de967808d6e435c21ae91aee8d6f035c835d80d7806ce06f3838fc1bb6070c06d381ba4163c4294448389b6c0fec848c1eff093e5ff330a380ab084b61215111d87bfa24f914f6053e02582c7e10b8088fe03160287c4e5a8b92163c425908f610989120e426c03fb309d91aec0da7070f01c944854e8220e0a0708039083dfd0b90862c193b231990be005950b4d0ad6057b21a451a4e8cbb0331032e819bc377a093533eb84990400424ca6c5419bc8662067d0349e128c2c986fdce70a08008cdf4338a32ec0cc00cf60348832fc45f23a2708190b5f05ad108c83bd508b00ef4c24845ad423287bfb09081e7e8fda459301161f69ccd8c1fb487b545930fb447da6bf2e1d54a1719115e05b51893a1fc9252414431f2307f683fb2f9183f9410d80884077a429402d7c624a3f6a127c86c906d3837a8656084b04463029f85976235a0a848b8f431a3072d17f605fe074701d980b940b97050b907c0841e9c46465d232ec0d540b1e0c2d054260fd21528255286aa46aba32ec0cc00cba033c819f01a4c0b1e092d2e89c6e9210020d548d57465d819801974ed3608008b1e030b21aa91aae8cbb0330032e80cf80d2665d5054260f1a15140a940b1e030b21aa91aae8cbb033006be90cf80d2645f312a943552355d19760660065d019f01a4c1c4602a122c7815eec1d3454386be90ac21fc245f247260a84c1ce08e4a2a1cd7d4150909b81126744d0fff20ce81d140ec80f9708e241be85c7a139409c80b9e5f3d04a106a341060803c15097f8a854a058f41908723a39391ade0d7b06f381b54834c156275a2eb4e1b1e86ca46b781af01c8e0deb1c01855887ff814987bdc33e90cc40cde6f05093e44cf026682584321c31cc24f90d749c5946bb012a0e7341348831c858e05930dcdc0ebc07c602a13064c142effa20a84854802a5086ac7e3d00e682c00ebe073f01f541fb6075e03c403e380fd807ea03e3039fc830085261eed0542450b905ed1436410b0f4d4172421b105d567808b5f0e9f416182a121dd1148eff960a84865c20b681dd1148f058e127c8b5f16418862d25d09023567a235d8098406ba598b077442213fe59cef87e98200a24f90a84bff74291015200a9439db209521050082a08e60473811d012b4095b03b403b5e09fc1721176e87114389235bc0d7206ea06ed90508147e8558429b16f8831aa2a6c0a7c99460a848635452383a6d1d5c865c05af812710d9c8d9f4368a35bc1aec0d7b06ed0391c21788e461396816d42bc88bae82108529073b01d601e0e0f87208ba10d80cb8411a46b7235bc1bce3789450d904287a34150967800a470ee3065c20868de251bd686bc03650236d08b40b1e10d5c033850d83d197faa0b1e10d5c0ef82a1217210c6ac0e345d7817600c820749076703e6c81dc065c05230291c0f68877947bf22d7c20208d761c0b83fad163c21ab1f8f39df90cb3f07821b015090cb840e90523877985af8cf010d748d761cef8e05c7f5c15090b908635606b217640bb40c7f03a60197081b00a471ded0b5f1f802168832e024f90a8486356061216c40b640744078d01f680b8a8e1b46b7835b8818c0a471ddd054259e00291816be4b26808885424523102c40e82406405af8e30d1aec0d9f205b210da03dc24ed44f440b208108f77a04505c8820021005127cc090444d81138113c0e5a039d039bd0e6cc09e073322c7843563f161f8f02bdd744e5f1a0c6a850e029a023691b1e86c84365235bc0d7206bc072381c041bd63fcf25af405120320172180f6404c204322e980bac0efe49bf878085af8e30d6fdc312546bb015441b3e11925cc3011582043001e080288870223101d91e0d019a0b9086122033a2e980bac078045af8e30d1aec0e2e0390817f018cc862c1cef8f178200a20b916bedfba0802893e42e422aec157c05d202ea81ee51ebc8b5f1c61aeb9026da400646bb012c10918070805bf05a4821b101350f72954f1ebd4047478303d691edc8b5f1c6390109f5023a78163cddd22fdc0e9a03b803b681dcc072e807b3fff127d0b1e10d5900d5086c0af6456b8874d0b1300ce8062845a1f8f0e86dbaf41509148c3f1e076f23b7d73be0af65f5c100790eec8ad702df02df80c583f07194d1006036363f2e74110af65f5c02b5c0b8cbf070d8dbed1849f2386d1c3e8d6f035e01b480d943ac60961049e431a2337c0d60094f431ca11e00c0c3ff90c2b39df0f7907c203dca553d0fb0843673bf04014218113f8723a1c991c9c8d6f035e035edfe5c355d233ac4ce73b60401449f2ff4c7f9a88de04730239c0eb2065c02a12ff9d08b00752450b3fc59f8fbfe59ff1bfe58294049c82a12285df7ac1509086c3fd8023721b251aec0d9f1fed2285df87424dc08843a6e0a140a1b0753a7119163c41c21cb4073a02a12285dfe2c16d40c1016160a848a177f91070006ff81b55d48cff111d8c0f961f903ef59f97a14a41d5e0f0603e103e6c0fa03f57421b0fd680ee08542458f019707e783e9f1bf70e30d70fa0d76038281c200e4232f21fb0afdbc7f3e3fa442a60fe950a4c3dba7f2874b6171eb57405cf2183015ae44aa080288af02db02e391c3ebe27435e020fc0d94082e442d88da854d83e3d0c6a985b02ca8fe0c78a4bf6203e4af8c9256885c842df018a4168e8c6642f822628200210050c6a8426042f010b810be085b16cf010310a128f5a465d214d819760c864348819500ca40b4f2fa1093e4723a39391ade0d7b070d81b540b8c8b8e42db012c116fc07c9456b3e9185c7a1e892f6c3f31427282e796adcfc9a092433c05f5cb7ee858f0fd4d155c3f2e200d3f4703b82fae471868d761fa6214947b74c4950aa21192422b040847b7418d57d3e3f3c1f688fcb8755285c642da832190b7c3e930f930b8f450d871010f4497b602210cbc87e6284e505cf21815f934276935f2493e0cb8fc92127c8e47472724a751ade0d7b06c781b55d50430783918cbe67e1abf0e1f8ea1d60163c21ab1f8c0b8f85c7afc411d6e0b1e10d5871196e8cfc524a12860643670cc650d12331c0c1864667d408e9e7d993e9f7d593ef5474f01d601d6e3ecc5f4fbead85c7a3078214a21d35ba1072bca76ccf0117ac38fd0e428d6f06bb035b81c3c33c0710109da44eda423409caf9ea171ebeb64a76a1ac10d648cbb033001a44197e06a4058f02bd96e848682298a7106080285c8441f8a4942b4412791974865e465d832f819ae0cf603360276913b6908d02728243d4c68093f11f73e27171d046e49503aa9870da387d1ade06bc03653e3882002127911be04700238811c81d9c076a0403810180940c3326f12bebd46f3a40499e04de251bce8dea5bc90deb85af87709cef82d683bb42c79b9dc10011a8c86a6465d8331c19ec0cc6238d06b229590b5f1d3539db05af82d681d34077003bb2fa84163c0ad60e2328708e56c8714a76cf710e23412487cec8738075781e040f820f9a07cf81f1116b407c9458f02b580884054245c7a2bd90d228d264693a1a511976066003310331c19740d4606ab8337819f637bc44ed21530185eb57438490a1b0cc887a2820022e3d09b809ba205d3e6b5f360786824f2de713ab28cf6467d211e01976066230990b5a3e4d0b8f431a2f9650b980bfb02ff03a380ecc07e545ad01fc11fd48b1e030b21aa9766a8cbb065d11e89f29a1d286e6e8b1e1cf705364e5305c9139d0b8f431a2f8251734061a061b030dc0ed20fce45ad01fc90fec844202002e8847c7a040c424302b6c167e8d3b5e2e069e823d015840b32b2bc4925869a846da11b908ac08af0200a7dcc49f41005127c8456041f820f87c203e2702e2a2df80b7c3e2509610e1b491c070e831aaf8651ade06fe072381604190c8b07429c03819097486bc0db10635436b01c00752084ba46ffa14e00d780726190d06d2436a235bc0d78070006ff91a19dbfbc5082002127916b43dff440b0237c08e00eba4c8802c7989c41001171ebde842ad02ad80fac8fa647d7af7c523d88cdf465d81a44163c2bbe0884049e42bd21a451a4e8cbb03310337c19bcdf26093cbcbf421b0f72d1436050e022101e690f4aad0c443d810e432468cba465fa331919760660066381a001a3606aa033881ac80d4c11ec0a768b8c1127e66e67b9284420f8b3dc61eddaf7147d3c3aed23d08cba465fa331919760660066381aa80d6406a6799b3cc01edc011083f0c11080fcc0fcf078701f891f8cbdb0429307ba8200a17210c6abd4d4213020687ad408db46c7a1b210d9286ca46b781ae41aec06bc1686221ec0da406d9037f0385c1c8e0dae06ef837bc0e02072106f58387c19748cbf466321604197606600663833680d000d1b0355019c40d6406a608f6053b40f74bd771e660ef610ad08bc705e7817980c628585431512b4849f222bc08b004b043cd225d814f6091a171801561262007a54f539d99824f224f90a848462023081e955a18887b0c91a66e519748cbf449f812c409920cbb0330012c15a120680068d81aa80d6406d24a76835bc5c600d8f0e5c079a894e81005127cad0c443d810e419748cbf4663232ec0cc00cc703330336819cc0680068d81a680d540671035901a9823d814ed03dd2f3e57a468d6f06c7811b908ac08af022c020b90f3486ba46bb0369c3b0004b043d2a25d971841005171e85c846b701b140d9806d206dd037680e220e5604172115808dc86c84364a1b290d720d76035e036b80e420e1f1e660ef61157e0ace05dba17a4173cb7445e80a692d118c1242127c87a54463a66e5098204c4023c0678c2e2c10050a848b8f42e4218d111b68d8f436421b291ade06b9035e035b80da406e5070b81c441b5c0deb070f820b908ac3ccc02ac2ef6114bc0ace054d22edd0bd20b9e5ba22f3440f4a8c1e053b066e50c2a8639423c1216831aa7a9c09d03acb190d0b1e714f049e449f22a6c14f604b04258816d8129e84ba4242811d8497c29e851f411087e3c1005127c86355e4f8f25d0b6205b205b303b1c1e3407da07e3a3f791fce85c55d0c0e88478cc0e1b4387235bc0d720d6e038081fa979228426056d820b90af48456055f8b07820021f150f9487c85d108e86079228402751d3c8f43f323fad0fe2bc601e331f0982002eb142064ee5478f63c7e5e402f2180ec40f1707f701f61e144f1a0200418d50b6a0c97160d0dbe0372b9da87e783e9de36c3eb80ec00fe678b10a1b02870f1d40fdc8f4e5e1abc509d0c0f1bc1e9e879c48e4a7659d2a4e884751c6bb60800bc58475da1d810ec4ba211e2f040c8348a349d19760662066f83379ce7c150934b4cb02163c21ab744f0cbb065f033680ce0e73e78508f0e43c523c5d74303a21751d3a05080304e9147d049e42a122e3d23929aac0330019c40d1c0d5708f601265093484851bbd2253d19748cc644b3032ec198e0a9a467b01a9813b489db4272827fceb1c15090a9814ed435821ac91ace8cbb03300331c19b40cbf08d3219c9cee4f09574303b960fc504004200aee600fc48fc65d108ecd4081887ba43f0a10980a4c3ba303d2a29e8778cba054200a24f908ac083f1dec02369118c3bea46b781b881bce070002ac2f0151aecea4e0a848b8f42e42366c0dd006ee07130124034960bb742ee0efb80f34ba341d2a2e73d09920cdf4c95032ec173c8cf6027309da829a0472d143e05040a3d093e45c7a17210d9806d206ed01c44092004b04d25812c4176e992a02ee02e7909cc09da491996a7831aa363d0d908d6f035c81bf81c8e070102c081611160e8c07064b017040c2a8c86460b018a8ea0c10050b908635494e8ee803b009e8e0f4807a9c3ebc882e4e94235d8190c9f58422b0363d0d908d7f06cb838980c540a6e029a035bc0d721d36424101bf80e020718027401604237812d5176f1aac08e4a4009ce7c35b90d748d6f06bb0363c3b00046e422c1aed82a12ea6073be1fba080084021d650ecb83f0c39fc0f1007ec03ea83af9dbd46ffc770811ec0757229e80ab085341d5a07558e0c23ab913760a7a0e71075582a12eac5151c04c9196999a09daba2ab8154e050e07ed816b876e48f8e5c35381346bb01b100d920da7070f01c94171c85c647c701005127c85c84e1186fc42a2a882e425c0235d08640afb457f2ecbd178e07114b2e85699d9f054282a1219700b5c3b3e031aaed28769c86401d7eb7b787c73b42866f819b80cf8e74e6f948d6e46b78379c1c7e3b3f1da12dee5bc4cdea50a4c3aec1eef3afd42d1054c0a76a1ac10d648cbb03300336819ec0cbf6f7906aa46aba32ec0cc00cdf033739cf82d72e8e849f218d50cb83b1642d8816c80e880ec7078d01f680ff20ff607e3a17150b5c0e1b470f235bc1aec0d6e0388837e86f942d6d6fcf3b145d7407419d890eba03f1416b875d23b0e5d7407f19d862eba03b04ec2975d01f220b90baf042ed0ebec75fa37b7450d814381eae87a04a62853b475d83f9a0a4c1f0223d875666f948d6e435d235bc1aec0e3f1c0b885a11fdc8fe642932e959bf70bd0475d6bae80f15047a75cd37ca16b6b8c287d7211e874303ad11d69bae2845790f7850d9d289d6b247b119be86704e0c232ec197c0cf6034d01aa00d54067a5bf7049a466d232ed707c6ab0333a49261a8c86a4465d8198019b4067124930c1f0a133ac54a76a1ac175821aca115e235e753a91ec466fa19c519760660067b01a440d48040045c7a4a9013b689da45cf2107817b615ea08f209bb3ab305fc0c610400424f26ab00932849a4242820e811dce0c2127c8b8e4923a386d1c3e8d6f035e01b480d9408db4237211848fd41001163c313010d5874f057bcea1d131e04c908f62ea2884ac369c1bfc04b042db016049d2c10010818ba8748f62337d19760691744f04005d2a0e9c919b48cdb466f232ec197c0662065d035180cf00cfa06938103113b689da54ea010b0137e85600af50400424f2150909348499447b011e032d63a3b1707a1031212a8cbb0330a25ec19ae0cef067b034581a36069a033102a6913b686990533a26fd0b280c3f02b012708200212790a84ba34024d2126508f03a3b1707a1031212a8cbb0663225ec19ec0d1b03550331c153489db43530279c14cc09ba198b861582002127910ac048404ed2253d2f3033da08008b8f466d2337919760662065d0351819f4040c44eda27691374b5fa163c89e6080084f6441b89ea823d01370eacc32e9197e8cbb0330033680ce2e73e15ec8b0f056ba1d38200212790a84854c0a76a1ac10d648d67465d81980198e0cda065f819c80934b9e10933093e431aa2d68ea6c1125105c90120d85093e5cf3a35d80df039f346c7a1b211ade06b903728371809f28a9b05370738c283424f911b488c60258229b809f286e24372235bc1af606fe0703b71e849f21b241b8e08da427ca2319be1c11e808f04802163c0ad610d58af69bbd0499858f373784ef0506914d235d81b3e39be1ce737d49bf733c088f637bc87e32e73c773cdfb9be5447b16d941554200c92e8449d280ec723c24f90c6a8da7070f041310b6205b2170d39a34eca074a171ec7fbe0a4a3dda080285c8457fac0a057f416085c742bed0b04235e154ee652171e8cba4663232ec198e0cf6035501a983802276e3246e61e1a36868e465d819801974066e033e37bc9b0e39a08e942755d40f8465e733c8439732b0b8f5b0e0e6555a18887b066326c61198e04e53233335d2087399143ec83ee9cc4ce608127c86355cc4a16c4171c8e1e46bb38139c612bd056b6c63bdcb5c100512749192448b929582e4218d517f406000301019041d1e0ece07ff02e9c18ee0c7b1c940143814360f3e43d5263bc214a10a11cb5a648c72d01de6298a14ed197bb2e7849f2e54d1aec06ba06cf838e81c7c07211c71824e972ac86d246d3235bc0d720e1b03860ca8c2e348c846fd00c5b524104004200a1279127c854246d383878702e0b8e42e323fad0fe28b6702db016e80960897604c30455d129e893a444f811580a640c1e0367235bc1adc082e42130103111ee04dc1c962153029da84b44358232ec67344a210c0c0605193ea913820021005093c893e42a1215240a9405460523829180ef287b447bf240411aec06c906d383878171c85c643f8a2d9c0b6c04b044bb01310130c093a4367235bc1adc050e050d8235d1e7c87aa444f8115831de10a50850820b965ea894f42130b31111ee10320982231e11b68432105d05b6171d093e46d301c04096085b6025a8585849f21719130c721619be86714339232ec0cc00cc7035501a901ace85be1274893b4200a245c45a0882e4369215940840d0d61a8c06b042dd08370214840c866fa19c50ce48cbb03300331c19ec06aa065f81a901acee32a17f66fd629da0c2f5c63061886bb38c385c7a7061384a8a160e4ae2ce7012b7ee08032391d0e4a8d6f06bb037dc1c4cdf9e15f68df746fd235bc1aec0e47080337d885738afb9c54063488d801195093c9049045b8e0bc325810a1706538762513216e434505c8471301c844530ad6d062b867a4633c24f90c6a85b102d901d101d8e0f1a03ed01fe41fec07ea4777216440a500b86470dae0f070f41005127c8414020a8239811ce095a03b403b5c1d7c8e9b42c8814a038741272171c85b642cd385e707b06e54373235bc0d720e1b06d301c91a7e42e3d185e8618460b994f82b28675915fea45e0da138254312a35d871d414a1be041ac10d6286b2465d832f80cc00cef067b019e8197e06a40c9637bd8334ad965adace13d29da86b043592359d197606600663819a4197e067202332e104232cd6d408cc84655c24864b065eecc760d4886a643300331c0ce20cc6708305c64ed0850682002127908a404513859383808cb0d6f06bb035b85f46e04e093c9049045b8e0bc3258199d0935241184a7c70604a7c1001093c86a4435321980198e067106630253d208c1032127c8da7070f02e390b8c85b6025828598130c0c67449d218951b3c86b90e39093e46d3838785f202e3a1bf4bd22127c9c2317a4235d81b4e0e1e02e3216f816fccb8a0b222f411bec2dfb81aec0dfa6fcf0635465b01964643474f80fd285aa0fd10b8e48550b0e85ab816a87e3410013258b5b506a321a9908ca8cbb066383368198c1285092d06ba4933a35d81b4e0725189390bc852732928200a172115fe8afe42b20159461962ede0ae220ba5f468591035d235d9bec4127912ce04b2165f0da7070f01c9469f642f2164e32b15965044202fd04964e0cc18d10bf41c194348a760d0cacb860200c126928ce12660a848634454d249e88d3c29b82584cae488ec134437e2c3260a4c1ee2109cded26f50276e5a1837b813b505261cdf05261edf37a113b72168513a87218593a11a8503a140120fa89ba09dd0ee603bc83bd81db40e9b026902c9daf042c9dadc41001171e846654b50ca39106e05c9137f0400424ca126910ac083a0819040059420b8f82930eff82a122a3c25cc53b608008b8f465d03519bbbc35bc1aec06bc06b70367c0d94730e1c7e18ca118c141a6f0a3cfa127c8635452d0296c2ac4371c65608a6e658b0499424d21001093c88ef023c92008314816f85a3c1001093c848623fb0b9e42b7040c8215040c82002127911be04700238811c8100e040602500dd858a8cdd8125748cdf4338a32ec0cc00691035501a91214c2d7d8af4dc34232cc7ac6ed41001171eb7461b9fa32ec19ec06aa0617a47c00c180b9e46a3a1a99197c0cc7033d03318388c0af7457b215b0081889ce020f04ec9ba207119ba1494250c0886ce08008af750cf8af685c7a34bc1a8c36e4173d357405c7ad53865e42e7a0800849e42a123ffc101e0408020481128112c0897022602268129c072c072f81ce40e780e8703a2a3a3c1d2c080602028251c142edc0e127c8458046d223180b0204b042db01615160e8c0f0ad10669466b232ec198e0d460358035690b7c19a50cd48cd64bd1a32ec0cc00cc706a3034981ab486d26c6084361b3b813486ce2054245c7adb89195c05450547853b50d6086b14359232ec197c066003400341c0d3006a405cf2db946ca09c43450d813d11cce89d60a01125d430602b5c58bcdb71155c1006537f82e3d39acdb3e4dfe36c31b6a211081cb6b6c816418b2e473f439ed38462f4846bb0db2114d4399d6d960b9e5b3b0d46827283068394430be14361c434733ad9f06520a44e171e852205538da4c173c8d46435221a9519760660033101a680d5406b2034c81861185e863442940293c1cb687354221039ed20469dae06bb037e81c4c2d6d057fa1d01157e08f61b4da18800c8c21b742cd216a82ca418d10c6a8639492b8326c1cce8c864efc0e7e8200a17210bd23678072da11081cf6902346bb01ae81bf40e2605dba14985ada0740457fa2bf90acc082e42b881d090b54ba560a848a66174621818e774149473741771b39c32ec0d54410e0a50c12209a4366d42d702d7c1cf684421cb7363f137f8d9880c308d56465f01a046cc61c43032e365784dd09eb82a1232b8151e14ed5b2ba1ac138868cbb034004f6865d81ac0a76c172120468d76035d037e81c4c364f176f35b96c8936445b25a11080a50396e08028e7b4e44239f90aca082e42b92e8e9b210d6e073dc11081cfcb1251cb7060503992710c1cfc8b26022c011b91b1e86ca46b781af01c8e0e1f080304a805c7415096be8852202a502a1c0a8c0a460523839b90e6a8e5b432e0134416be361a5b0e01cc90a6826ff17af0e7e8302826e8e8ec9bfc6c249c43450d8399d31de1253483e9d1f85c7ad7f06bc035f7073da1d096c0a0c2f430602e791a8c8cbb034891bd85c7a1aa91aae8cbb0330035181a4c0b9e456d0af69af0039ed6bee9e7a1aec06ba67811d3e02460cf010c5c2e3d6b9e8cae0a76a1ac10d6286b2465d832f80cc00cf6034881a600d4809da44eda26d809a435df1a4e8b9e82d735b885c7a26e80bc004de03992710c0e6a8e7e429a0293c164c04581ad1216a00b5c0af71cf7358f073da134824ba35bd597b8710c0b5c065c1ac8018611aae8660033e0276d09bc07354527b5b89ad6019700b5c35b842930e6e970d0708c5e9240720cd2866a466b232ec0cc00cc706a3019f01ab470ae38868a1b0733a63bd973c10050e4a9cd646bb02238088848d221dc85b605c72386d0e1c8e1f4388235bc0d7206bc06bd836f81b8c06ca037b013e511b4a42b0ab13588171f0b8f5ab52cbdc0e64b57442d40d6110bbc09db467b285ec33e418611aae8660033e0134813b68e7e426f02c9808b00735429a0293c0cb811921a738e5b85c7ad5b80c30925a46aba178092fc2e3d177605de09048af785c7ad36c0e64b53842d40c4c06a86b54e05cf2351919760b5f05ad033bc19ec0691034d01aa01cb6874243a02276d15ec89bf4607223d862668b3a44690b8f5aa522f5817ae440a171e8c2f50ca8355d15ec866005ed919885c7a1861254686aa46aba32ec0cc00d46033e02e7917b6276a171e865c1a9321830185e86aa46aba32ec0cc00d2f033e0276917b62c5e0c688c8e03220289d0b2c2b1e171e8b9e46a32351d0d4886a5465d832f80cc006620677833d81a1c0d1f034881aa80d3006a2035901a1813b686184617a710c136c09bf46038134869f434f242a8039f9164c0458027e21b891b8c8d6f035c81b481c8e070e05c72c49c2e3418d11ffe0c9f02c402ded0af28af642d48ac7831a2d3a015ee9d81431a232380c880ac75a73223d9209cd39916ae1d021cb68e7e45930116023248b16453702b58597287424e9f33c085c7a184809e0349b1a5822a7c155c065a080321c910e4c86b9035e01b980e3406e104ef0d2f50d548d57465d819801a8c067c05cf2cb9c13b485e90733a271c9d842e3d0c308c2f599401818182c125705cf2399d1a8c8a0e465d8271c94f42e3d0c68b4805a5381861185eb32803030327ce5842e3d0d548d57465d819801a5e0d46033e02e7913b48bdb05eb8b1785c7a16a0691c86aa46aba32ec0cc00d46033e03498173c89da45ed8af685c7a1861185eb32803030495c173c8d4646a3a32ec197c0cf6033d027384ed4d1a068f68739074783a59a30cd0a86684347419ae81861185e860668e3061903e883ff9a25cd0f566aeb328429481ce81e0c07c207cd81f419fe42e3d0c688e87076303e580ff4335d68b5049e45c7a18d16896894e03a50d1580c308c2f5994018190cd42e3d0d548d57465d819801a5e0d46033e02e7913b48bd765930fff1a150cd08688c0ffa68853442474b83c9c1f7ecff266ba06184617a181868720b8f431a23ffc1f2ed0ae171e86345a19a1ce9a15c35bc0e001612171e86345a170cff11e0cd0ae171e863443e10cca10cd41005127c854245c7a18d111bc08e60473811d00eb20ed619ae81861185eb32803030495c173c8ea746a321a9119760660067b0346c0ce206b204ed2276d0c7289c704db8279c1d5c865003aaa149014f40a9a428f2263823d80dda474da35bc0d9c1272171e863442690cd0866bc861a030e031bc66c607b559cd0276913b684dc07ed22c9867d485261eff040059d18186113ce33b80206232e90cbc8cbf465d832f80cc00cda068d8347c0d22066c033881ac8678e0af6457ba2b1d6796077a48f802b5835fa07f64e9f0cf01892c7c21362a8b370eaf890f99e28cc843bd49e493a7c33c008f806bf5892c73ec200c12790a848b1648f80863408c084be153504004200a109809c8042c0d7e83dfd673a8cbb068f81a4415ec85794563a2d5c4f24877a4e9f01230105c8446431704004355232ec197406950697b320834a834bc0b00cbf208008cf6433e233e919f68cbb033001988198e0cba066f8355c19bc069407ed2293c66d8077a59b8acdec081884260593010054f249d3e0417223fc23e01afd022312e88200a20bc164c27924e9f020b923e00887048b86bf50c5c2bd915eeb36d42b087f289dd04008200247b066420af6457ba12690932883b042b840c82a1226dc14be09db56458a2699ad22e3d0d54b30623530c2f4306335785ab8f8f820022e3d173c8d4646a3a1a910d4c8cbb065f01980198e0cf6034c01a58198c09da44eda160009b832fc081905265a1b0400424f212980ed204061999235191a8e98ef065d832f819ec06aa033d027696650273a171e8b9e599421aa919760695069781601484c40ed1936c9d6171e8634430c230bd0c0c0bd7060b972685ab87f28206210a408584d06171e8b9e598301861185e8606024f21509171e863445cf2305c17ae09da467b219f119760660035801a380c72852a052b0a9a820021aa91aae8cbb0330032e80cf809da44eda1398c59410010852042c162d067c095211c98302826e8892c1861185e860520fb040046a321a9919760cc7067b01a44198c09da457b28be4d2742e3d20fa0b9e4617a139565e4cae42584319918ce85c8431aa18a418acb3fe176e8628190d06aa46aba32ec0cc00d46033e29d4824f215091a8c86a4465d819801a36067108f6127285938fa7820021279112e089a0b1908ae13ef0542454b047b12e4630be0d4c992a4663833188f44166509349d0b1a6d1cf90c6b0b1e0787216380f1085b60457872dd49e481f0974424f91b4e0dce0258229f8118c14221c7e8e4646b7835ec1adc06d20368a2f584c305c0831aa369d0daa8d7606bd842e51c9ca5c618369b1a0c6a86d2436aa35bc1af60e3f07270a5c4319424ed463e24fa206a92503af304005142a70fc395c273a14f42c9b02ac224e922a237aa136e144a09a804d513af0400456f017b91634842908c10542492b829d864f022dd46d10c170627236883162262820021279171e863442050205811be04700238811c8094a0e9e075b8201c080c04a0192d21938193c0c2f4355232ec45ba86950697817b09aa4265824b4735d171e86aa46aba32ec0cc00d3b06a3019b80cf80d2605cf217a4182e0756591303a69646e315b5907a24f90c6a862c1131235d81b4e0e1e0392832191d7e8b57075d22c9c2178b1d80b8d0542421b012590a88291042dd0c8380ec2862c1131235d80db431f8585ba29ec091c0468098d3224186bb15b83ab2c8300ea8b213421b0c83d0c58226246bb0276d13b484e504db83a990ea28a7a050d1d3a9907a12301274862c45d7076145bb02b782d0418d563f4101046bb0369c0e4a31670643224e90d9c86d15175a35bc1af6062c03888391848a09d7a63d431f14ebd093e431aa369c1c3c0725025824b442e24c3d95f46862405fb835b918ce8d6f1c7f0401449f212300c5822eb11720898909388d76047f023fc1b4e06da0258220b914f60b7e042d84c685bf02db825841509171e85c902ee0285c631631b903aa2137861da8cbb033c81ac0637c103b58e1814511a1e8cbe638506211d7f0cf706ab0750d206a273a0a849038429883559399ac582631a31a158da09d7944cec1220b90a90f145888d7158ea0bb75641a23f84cb88c5a02a7024ed0b7c06ce4368a35bc1af60e560723177682e4218d5127486ce4368a35bc1af60704070701c441c8e0e4605dba9b05188e0c8642ca818a0457a316a18cd05c858c0063582a1217210c6a8a8f0a76a1ac119760d0e18b001d510eac901046bb0369c0e4a3167049d21b390da28d6f06bd81c101c1c0711072301654176ea6c1462b8311c457a0c66464329d790be005be0b49093e4244824580960ac83429a81538bce42e3d62b8144a0a848a1762b70bbf144f3150074d219718aac7109143618ef1d4d17ee186622c9c1d74991062713143189c8c4100eacb14442f48c36519760d3b1874a18980c5889da44842e3e200c8e474392a39391ade0d7606bd81b380daa23210ead05dc62490542474d2c4cd6260854a601d054244972152424c433690cdc8cde465d819800cc40d4606ab8349d214c24f95e6c18d65906b2e60a84b11a42c70c331148e0e9a43ab22c781d74b0f6609105425882088c461988a47074d21d59620a3048075fa3ae90ac02f4a434d234d919760cbe035803559878435bc1bb41486086cc4060a84854a1118b0cc83ab2c3d81d74b0f7057ba49690d248604065f0486c75fc158075fc17215f468d7a5151235ec18ae6fae185e9038060d903b85c7a34380d5417d10a29093e513128b9045d60d76049d224ed1b4e0e1e116801d8515bc059e43ab216e809128c1a0d54225a185f0b8f421b0276917b60bda057b02cfc1d74876157d1ac26d1514c32075fc15c84174b5b4633cbe8d82442e3d5fde04d2181dac2d529da86b14359214a0197c0660034f01a90173c85e9185b8ba783b0c24f9614618d6171eb086421b089dc613285e91845a2c7861508cbb067b01aa8381e276a127c8635469d8c2680ec2b09b1131235d81b4e0e1e0392842f13a96171a0c581d5a15b4c18e171e8b9e46a3232ec19ec0d1f034881a681a7c06a803550356c13b6b089075d26fc57d1c2c780c30b05215ef0b8f42940c1201d74b07805cf235190d488cbb033001a680d5406b2058f223a8200a17a460c48cbb034a834bc1a760ad7183181d853a7c0b1e1122a15440ebc85801484a46490b740456113592b3974e0b3f85c7a33d81a3e0691034d034f80d5006aa06ad8c14013b489db45eb82f6c0c2a857a511a0bfc10ffc18d11ffe304c4577196e9122a30bd14360c1a1d4d093e4e1d0708c5e90893b449d235d81b4e0e1e085e2171912dc098609610e9a5805a10d832200eba4200a17215e8a302345538149820388d76035d038985ada0aff457f2c0910ae0057105dba15984174bd183b0c24f9171e863557a4235d81b4e0e1e0392842f1203885c645b38c048173c85e917550752c3b0c351919760d1f034d1d5b82a1215305fc453b6171e8498466d2336d0cdc8cde465d832f80cc0066206a301ac01a6c0d3f035481ab81aae0cfa05cf253b413b489db45eb8185544681d5a02cc2765c31142e3d0b9205dc17c701d8509a405424e9f0be885fc0854c0a76abca00d6092313b352f6f421b0bf3c1d7484420220864410a502f335791a35d81a6c901c465f0286c1aac11f01d4d05c857a28be9c5f8a8aa7114d235d81c4c0bb756b69aff82a12bc8d0d348d36469ba32ec197c0660033c8336c19ee0d56034107669151c2fac0ea1abd211aec101c4e21227390c0a09ea44fd861584dd071084534875646bb2ecb82e4214a044e4a8b1520f2f61080305c8455f815801d74875e57a082edd0ae02f9805fb0afa849f237dd1bf48d6f06bb01b481c3c10bc42e3216d8949c2e3d0b90af4c17aa8bdbd0bc0056005df0276d1d74875e467ba33e95e820cbe033102edd1a1e0d36066f014500b30849803aa22d9c1d348a4e085e25a2d1aec062845312f5d024c03a690a502f23469b232f819ee09db426f026e80ea88751429a2f5f82228223c41741d7908b0464a171e8cdb466f232f80cc40d36067d048c82ccc2e3d131c04d1074d276693ab28cdb42f002efd361c10d809a4bc7e0a4cbc8e1aec0e260390ad75974a8e9a86fd2708d1aec0aa72039093e431aa1c451c4c8d6f06bb0386c1b4e0725085e217190b6c05b5086904b082940bc8d2172869c461f019881a9c2f2a0e21212684dd018142f0c53b50d608528065d81a68165e859945b3830f887cc15090eacaf0c46578153029da86b04358a149819760cbe066d01a781abe1d9a46278bb24167e8ad61d750542575c22a9c5dde0eba4c8821580388489ba03028bbf51aec101003aa21885340c3878217885c645b3816e8165e869a469b232ec197c0d3b06ab016790aec1862171e9c231765a35d81c3c0725085e2171916ce05ba176a21c451ade0e3f176e232ec0d34059845df0b2f831aa34ec1abc0b3e43130313d0c648c9b5af505c845dbab5b439108afe455f815a8165ea63e0b3d0e260390aeab8200a24f90b909c3a0e1186fc41276893a424482458105c847e0423812c139100da74b788bb7880e235d80d740d9f06fd038980e422eab075d264410a4a12e8501ea32182932d7582a122a9c14361c424753241f45d3e8cbb066d0ba6d0a98766a1a760ade1139a18991334347c0d340d3e0355018550c0c75720a84ae5842a601324131e2e5e03ab2e8d96b68afe87372e8b830304f687b701001093c8b8f573003df80f8007800757039bc0f72094f4c950668019be86704338a70610f428cbb065f0198014360cf6034881a680d5006aa033d032fc13b4addc02062469909cc042c047b02e790f5885e00527815e85bb6b67e0872087b212b0634431c03a380ecc12a94b9191ec83ab01ef85ca60eae0737ae1f9713210e410f6054245c7a39b81edc0a1b02870b4245a1887a143cb232e90cbc8cbf4838232ec197c066003400346c0d540d07067f01ac829da2e30429d06c2d15348c260302847b43af414060a848634484aa14c815348a76031ca6efd0c0c04fe0c2b0f6e07370286c34a407a14ccb850e0cd04b709086c0f6e07372e1782db168b8200a6fc40888b7361efc07c003c001ee434a42dfa4d770b6d008008cba033c81ac0081894ed023d012693ab28cdb43372337935580cbe0330019881a6c06a906ab833e85bb8276a08008b8f424ca6c5419b48cdb43372337935580cbb065f019800cc406790358034d80d520d57067d0349c29da09da44edab770081884e616eda2e79149e04de0f59047a5b9904004200a2e3d084c04e6021602e790bbc05e0030c215e80b1c07ba4df88223841741001171e840209520107809b809ce45eb81855436e303a5af20f6e07bf01f001cdc07b90d290b66135dc048516cf01eb1149e2db1465d83368287065ae0800849e465d0337c0d60040c44a7a23dc0934866e466f26ab00cc0066203d0a355c1a4e2d7d16be07ba8200223d809349d59466d226ec8e6c1001171e84994d8a833690cdc8cde4d56032ec0cc0066203d0a1ac01aae0cfa06938276913b6ad7d03dd2b5f1149e07ac44dd81378081884e6173d0b1e306d057405939e7a83248c86821c821ec08840e6e5ad905c856b688a6118ce8afe457fa17d0179e2ede33d617220800840c465d21979197e8661465d832f80cc00662066d033981a1c0675033881a181edc049e42a1218d55a4a8485049303df80f80078003dd275880f72229a44a7a2c9c1aec04b10ed701ae81c4c0721169902e3916ce19f042a80293c0f588530025a21449113e09b604db811b90f2c86c8488721ae4192c0dc609f90401449f2386d1c3e8d6f035e01b480d9404b0446da11b908c212951eed049e42a1224bd08f008f616868253d1efc07c003c001ee90f72229a4593835d83b5c0e260390867c13d2007a145bb822fc0a7425fe149e1eb208008439043d840c820021a9934a48cc7021c821ecd7f417210c6a8c57031502edd188c321a34942cf942d50b3d83f14b3d87e341fc90b541fda164e4e7a0840235a127ca166088ea35d80d740d9706cf838f81276893a5664a1005127c863551e02b35509141cb4024482618120c85c6421001c390d720ddf166b218e80c9426c118b721580a73093e431aa12c10da48da646b781ae41c36070c02e322d18194c17020ab09c993a63093e42610b2d0258412790d548d56465d832f819be0ce7265f04e50bdd11991aaf09ef0ab1041908190b26088ea862d25d091974603203b0da505dc176f093e459388a6925d0a18b46bb01ae81b3e1cc150058363d393244820802881a04238722015f68ae742450123045a09d4438d9235f127d093e4244829e890f41005127c84b04369236991ade06b906cb03668120c881a09230709070dac868e668cf7915f0635853f085d80ab085c4515706358e8f8d2f849f21509095004b114aaa32bc0cb00545054781528152e054c14b98b1c551b424f9096c04b904b7aaaa951baaa54554421c6160e0b0a058c82c66163121d2857dc3f3a1cbc2bee0f0d0e7715f70fa6824f224f9171e85c8431a2b0a41ebe87c4073d818e50d6086b246b3a32ec0cc00cc7067b03438197e06850352019c8129eac42461f0afe81276847e025b01f894be806215869093e45c7a172158640fc654878a46055968476023f012d80a2aa5f4026f02edd0bd22e7a08008b771209ab0ac0818883a020c89db84870117956a49bfd5f7410010814081603b4840ed0ea886b04359232ec0cc00d0e03522c08847f024ed0d9c8d9e46cfaafe91ade06b906bb01b141b7c0dcf0723836dc1bac0718038e01b241bd40e1e56a3093e45c7a17213a949d6f461f02efc173c85e905dbaafe81276847e025b25f48367236791b3e86d146b781ae41aec0d7b072381ca01c3c0e4656730b8f431a2abd45660093b4367236791b3e86d146b781ae41aec0d7b0362836f81b9e0e4706d7036dc1b8c0dd6038c01c700e5006c906f5038781c8c2b39461f0ad44575c8b9a05cd830d8186e061c063781ed50fecab0543f929e4811f42bb6465d83438144c89b604db83cfd14dc0558520ca22b813f442be0800849e465d0337c0818894f456d8243936d4add9093c863455bf0ad61571814ed452b814b00f820f8f43e4a9e3811f42b99465d832e81a8c1c4614ea24400bdfc34380d220a264be8226d8136e09d6043b03cb936300a6e0457090443d141001171e86b04359232ec0cc00cf60348832fc0d4829d442ad02ad84eca2bbe08008b8f431a21350135c078103bf2aa5851341001171e863455b7213500f02077e554b051595ac21001171e863455b2a1568156c07c113b2a189824f218d156c28a5756830634431ca1ac10d648cbb0330033d8197e06a453a9063447ad01eb80f6487b153cd07efc31cc10050c6a8612029a8311c0c480558517fa32190b6c05c2121b89ce90c1209df040d24018513a34391a1e8cbb065f032e81a8c0cf753a905c8431aa9b040c648bb755350426850701d84190d093e42e4211d808fc08fe04b7012d84be80bb742f4890a00c6886355582818e50d6086b2465d819801a1c068503520ac4956148c3e085ca9b051aec22ff431d238b85c7a1df80f5c07b243d8a9e68173c8560412f040045c7a1455144e84d43ac50b8f431a23ffc0c340c37030e01ed50fe4a7920513a1a210d148660066381a801a74904a127c85c8431aaa43c52302acb423f023f812dc04b6025a897d051b20bb7462b03199476485f0031d0a3214f448d6f0483812301b1e0e1b0593023590b88845a02dd01f181efe049e431a218e50d628d67465f0331c0cea067242ff0635449da1b391b3c8d9f4368a35bc0d720d7606bd835b80d8a0e0e06d701ca00d920e1e0723073b00ab0aab245b703219502289174e750401431aa171145fe8655139789f2844d69e8a12768d9e46cfa1ae41aec0dae070f073b025d424f90c6a871143892a2c41ade06b903670379c1c36070c1161093b8e8f063982c88aa090e228712471321c511ade06b906bb035ec0d9c0de703848386c0e180da706bd024ed459824ea54ba86ce46cf2367d0da086d1515ea35bc0d720d76035e035ec1c2e0e4706d7037bc1bd40e1e06fd8391854d4055854ce211f9532c24f90c6a84b9029c04cc02e2424f90c6a896e025b0171145fe8ca6145aa315849f217211276893a423f025b8096c25f405dba2fd854988d6f06f7037dc1c7e056912250c668200a18d51adc06d2070b88b40105c886604338a8f80b8885c0432a0329926841c391c3c86b906bb037bc1bf405690afd23b64eb10401424f224f90b908fff07fb83fe80e8a0764078d83e5c1f6c14ed435821ac50d648d67465d832f80cc00cc7067b034380cea0cbf0352019c8129ea98407b3aa72108ec047e04b7012d8096a29d202ac2a7500fc8a9d514fc824e90d9c8d9e4368a90e41ade06b906bd8932d1adc0728072309cbc105c8bb74213017a44d82a63453c504004200a18d5120e256a14f0a363d0d928d6f06bb035b80da40e3b081088a61105ca2d006538109818b6840c5360a26ec187c14560802863547ff8235908b4043004bfa20b945448b7706538a3803fa495f0200c100153582e3e08028de746f5237ad1ade0d76035e035b81b3e06ca4ac1040045c7a3ffc127686ce46cf2367d0da086d146b781ae41aec06bc06bd835b80da406f103888391c1afc0dae06f781b241bd40dfb07230a6980fc89d7d0e2302e7913b489db42731d7b849f218d5457aa98e42c90a6700ab0853804b78a4ec643410050b908635454d8329c190ca44c05dba9b050be80bf60324815f9489a12ea127c863542372732412de045402ac29295194e24500a8308fe029a824ed0d9c8d9e46cfa1b451ade06b906bb035ec1b9e0e4706eb037a81c8c24490ab1058e14ab297086238c8687ff8a58c12768d9f46bb01b2520a42e3d4ec4a2854e1f8139813b684de173d093e423f025b8096c04b502372363d0d948d6f035e01c441bd624aa0ab123b6523d093e431aaa47d096c04b9029a814e012de093b4367236791b3e86d146b781ae41aec0d7b037f01c441c8e0701038e038781c8c292f190d059208dd040142e428af50c500bb745fb8319d179e05e80212815f9521420ba5246058102e423ffc5240862805dba3f592134058645e782f1c633c18d50b888ca6109b85c89481a75b82c708f1c0ab0a3eb103e093b86b79d8e86f52a4191aec047e06cf893b831a218e524ae7482480e18d21c8ea29546b78245c0d9c24ea0864235a0c180ad70b150570176f040146f3a40a46f5410050b90863547ff89f7c0e8a0764078d83ed82388280a14168a2a1516228d91470218e80c520c66431922f18176ea34b02f8015610caa28e604172245d11241ae11aee86b9035e0383c0e0c5aee0b90a76b545a831990c648bc614690bb78200a38fd1c8c8d6f06bd835b80da240960b908fff1360a3199188e05f007b3aa3211ade06ce5183040146b701c101c1c082e42ca8245c2d341005127c893b449d211d8096a09170417235b91ade0de712af055882e42315849ba2880176f0711471321c511ade0d7606bd81b381b4e0d7a45eb0401449f23ffc0fe8a86413b5aa23d512e8e3f4390a39191ade0d7606bd835b80d9206d151050fff07efa16a40fc88bf606332315c7bdc3ffd16941005127c85c8543f0a200176e8711438a235bc1af60d8f0367035e81276a58812750c4612f606328200a17211ffe0e3f439021c8949ba0d6f035c81af045d622e4038881ca01bf6093a441722edd23ae0867062303f7d193485a902f1015f83f2424f90c6a863a142da39191af606d1049da12d52b54a0cc080285c8431aa3ffc5070093b449d223f81fbe85a903f22a10917ee0c664633a329c0c540bcf02ac299051bd4886706bb037e82bf417210c6a8bb74388a35bc1bce0e3702ac21894194e18ca0c6a8d9f5175a35d8194e443e1ffe0628063322fd80fc885a91fbf0401449f23ffc12dc093b43672367d0da28d6f06bb035ec1adc0e0e0388838ec1c8e0dea0723020b90ab0a81603fa290e53fc418d51ffe09171408890f4643417210c6a8ca7032a88bad18cc85f0169d047e049da1b391b3c8d9f4368a35bc0d720d7606bd81c441c8e0d7e06d701ca01bd40e4613f70558831aa3ffc190c864907efa18c94d8205a9062da91403f2424f90b908635521c832194fc40bb7462309cbd18ce84b802f21573831aa9b050c925be60802863553ac29f251034047e049da1b391b3c8d9f46b781ae41aec06c50723836b80d920dea02ac29ce8190c8b6e2df3063552fa09e910c7425dd431408d2c47648558447f029fc0caa093b4367236791b3e86d146b781ae41aec0d7b06df0373c1c8e0db706e3037580e30071c070f08bfd1c8c09df1222216d8484e119b4803276b45b7279882e4224e94c60225c0d9d074042d4874287bba16a43de41ec90b521ec64c0e8635531828e2c4d8286484f1907f242d487f683f4216a43f4c3e3d0b521f26164c276d0200a24f94ee2082e53a9a12d4115c093b4367236791b3e8d6f035c835d81b7c0dcf070b8391c1b6e0dd6038e037a81c3c09de02e0240186b728d3c35c43fa90b521fc209183dda432a15e60c6a8c865265a1c954cb88d7620430fa643eb216a47d7c1001387e040c44dd89db875d23afd0b521d860a84a59e450ba74c91e3897390ab0847e11f5893b8200a2458122e0430132e0992916dc932e0802a728440d011f8127686ce46cf2367d1ade06b906bb01b141c8e0dae0364837a80ab0a733449f218d50c740a7f117fa12e0118e235a0c6a8c8645b704b8c25d431182134326a0b908c570633217c42904311c28e424f90c6aa5ce42c7097d04e0c863a12eea18a0469623b242ac223f80a7c0a7f049da1b391b3c8d9f46b781ae41aec0dbe06e7836dc1b8c0dd6038c08bfd13be0510025c016d848626d864c0e85e913182241c4e0087924c3726fe45930e7e85c7a18d14da68b9a061b030dc0ed226f505938fce8200a24f90c6a8574136d81fd9122e22950417232191adc86ba45b7035bc1aec06ce06f701c001c7e0dfe049da15a04d8284b5032405e747ed42b58167e8d3b434f232ec197c0691032f21a3831aa9b2d2042848c06bb038681c3c07252f2b265c1265a321c0f7c07564d8b0b7646d10f6e03dc26c0865f034d82ccc42d42e4499780802893e431aa9a75084c082e5320a35b90d748c5606b7835d84996a2a20367036d80dc40dee0380038fc1bfc0b6e049da27180ad00632425a8192009f8179d03f0a1ec14d0089b71e6d0401449f218d54cf48c56048b88ec9105c8b6e06b721ae945440d6f06bb01b381bdc0700071f837f8127685680319212d40c90179d133ba1ec14c689a0214be902e0c68a5090e230874d13b68c1b2e4b04015320a10c1327c1005127c8635462b0245c18cc863251d9220b917ec06490324035b90d748d6f06bb01b381bdc070006ff024ed0ad00581025a816183f0c1509148c1eb20c6a88fe049da1b391b3c8d6f035c8373c1c8e0dd6028803219188e28de127ca63c049da25b8096a08d646c7a1b291ade06bc070b8387cb74c2c9c164c1f860802882e491d0491869da32ec34d418d50d9c8d9f46b7835d81c2e0e47070f1795820022e3d09bc09bb205d0401431aa24e90d9c8d9f46b7835d81adc070407070385c1c8e0e1e04172321916dc05c442e02165418ac0ae60b4d040045c7a135409ac0781078f03bfd0c6a902146bb037a80e4a05584643229e8190e0efa4e93a32ec164e749a0b908bb7525c21c450e248e26438a22db81ade06b906bb035ec0d9c0e1b03860369c1af4093b51be093a82e422e7c4bba24b8462302db84bd8238b0c6524dd084d032692d8e0e4f439421ca51ade06b906bb01b481c760d9e11908937c49dc24f90c6a863a11c9a329c194c055846f521bd91aec0d7b06cf81c401276896e0b890401449f217210c6aa12e11e3872140ab0882e51f5824ed127488fe04b7010c0122c0917085e22e391aec0e1b438721b701c4c0e3a071f035bc0d720dbe037281bc41b8c25aa45cf88989194e316e0b90863545dba42e5138c1c9a4324013f00c7409de11faa17c91f1c1005127c8fff03a281d901e360fb608e20961c0ab08de746f5237ad1ade0d76035e035b81b3e06ca049da24e908fc04b54aeb0401449f23ffc48ae8476023f023f812dc04b507b3a95d10e22871446b7835ec1b1e06ce06bd25609285082e82e4218d549a2863a1278a2e7c4a48256a0633217c12af410051c7e87214723235bc1aec0d7b06b701b240da2082e48bf88d682a1217210c6a8fff05fb017c417bc07e44523095011ade0db60371038fc138c0632461f0192009f80f3b452f826dc0a2a8d0e4687a32ec197c0cba067b871184edc10050c6a8d6e0360836f80dca0dcf0378820b9143e2528021aa235947ea86c84364a27790d720d7606db83718217289c6032404fc8200a1188086023170a83040142e42315c18ac05f405f5017c84a2a082e46b721ae11ade06b9036703669201494211aec06c906f3015054a14093a4367235bc0d820462086b24b9080324f30c690401431aa367c0db810b9449d21920086009c6046b2363d0d908d6f035c81b481b7c06e503788371847e284fc13bd0cbf50cc21a282e422edd188c24c1526e84268193496c70727a1ca10e528d6f035c835d80da40e3b06cf040841274a2d018b70401471fa39191ade0d7b06b7038ec0da2082e449d2245c122c316e4872932e17ec0c6645f5a38fd1ade1c560b9086354643292e11c8e872545cf835bc1aec0e3739350401513128bac45c80d76049d220b90d92043011ad0401431aa32191c8e87244392a35bc0d720d76036701c780d7410211245226287ff8163848fc24a5058f07e482e4218d549388bf612442329c0be80c864b558afe8200a17210c6a8bb745fb89221194e0c864723a1c910e4a8d6f035c835d80d9c071e035d040841274a26b18b70401515e831994544093a4391220b910ce06bc06fd8afe8200a17211ffe0b1e03f2291bd1c9e872846b781ae41adc072004172913048ba2ede080285c8523182edd17ec245d0417235b945448d6f02fa037dc57f42fdc489891d7039122bfd0d7837ee0ae40bf6057f237e91aec06c908dd093b4367236791ade06b90723836b922141721457aa44c32e304220ad30c4605fb8c6782fa057e831aa3ffc48888c47121c0c86851ba5200288418d51ffe24390643290f116de3f5a1ffe04ba44578fd687ff814f87bdc18d514fe0a7a0643214400c9228de0b9086354309027dd09f28c9638e1050513bf0b261fb521b40c310b260f8d093e42e42184816dc04b81210271c027cc24f90c6a8b6e025c0321913ee8a7f13bf063547ab23cfd14fe08ae2b431d7e1fad0a1e144f05b40b3106c906e3837a811ac84f94282855882f0a14551a9c86620d130c2f51b40498035541924319417f06334124449d424f90c6a85c4425c825b816dc055851b981895190c84e2029f1c3b8200a245810cc0a0f0a83040146b701b30105c891611bd0541831aa1b391b3e904246b7835d80caa0e4739f10401449f217210c6a893b449d211f811fc096e041722e3921788916070da35d81ade0d9b071d01c8444c486d2037281bc418cca39745ef08de80c741506127c8dea437b235d81af60d9f0388212f8200a8ed8223a8d7606cb8367c4748893b51b282068483424f9096c04b938dd056915f7093e51d3235d845fe896e049da36790da286b906bd81c701c8c77021c7407213b81040142e4218d50d740d9f071d01c8444c4882e449da18c9173e064a45e705c851c9a18c9173e1896127ca2625175835d81276896e45ff0542453ba37b849f238fd0e428e4646b7835d81af60d6e03690385c1c3c06d1049da24e912dc22d02dd30b7a0ca30401449da24e945a022f251b5010c0507c24f91b3c8d9f435c835d81b8c0e1e04fba12e02e24100510cc1246185e86514a5a06aa849f224ed0a320632471fa35bc1adc06d20e5a04b08200a24f909140917025821b491b4e8d6f06bb01b380d7419d6105d0b260fd90d6f035c8386c0e185ba60802893e46f3a1bd11bd48d6f035c835d81adc06d2038e0367c0e42093b449d218c945e6082e4244012c111fc1896127486ce46b78373c1bb449a2127c9010429a835d81b4e04b04244824e90d9c86d146b7835ec1bb40e46051fa28b8319424ed463a24ea396808fe0961093e516890218246024e9256c28fe0a6a59ca127492b60a410635431d1794824482459166c10010a84a2854e1f8291808cc84ec4232a20dc38608452137f1b510b890d76049da24e91b4e8b421aec06ba3983063546f5038780e4a0558486f85c48200221f815ee841e13b7093b5168093a847f86258200a24f909608491423f036693d1820ba0b9086ce4368a35bc1af607110723225f82e4235b91af48d6f06bd838fc0e28897e171e863445cf235191a8e8cbb065f01aa81abe0c2f43270c4f82c90fd68244a2868200a24f9122e8a22450c20ba0802893e431aa8a910b2222b8041721220122e04b044b7012d80b888558432a85c08368a8ab51af60bf607230c66849f218d51276893a423f012c10984098602ac217110c9816e60b9086ce4368a35bc1af60711072302edd17ee319a127c9c3a44d505c846b7235e91ade0d7b071f81c5033d6319a164e408e0b2472e20e42226245fb0c668200a24f91c8e87254727235bc1aec0d7b036701ae80daa093b449d220b90914047e09611c3f13b5093e431aa2c9c25d09dae10c5a81f0190c848a02df1d46847f87b182b60af6824504b082928756913987618593835d880e42b7859fc100538461c3a057da24e912768847048b882e849da42f112dc44760b221d7a0b3c85ba1131243542e3417211c4c072105dba3199178c18ca176e8d6f0e230b8f512a018610d548cbb06a31bb885c7a306c449c86b2433001a90ddc418d10c72a235434d234d919760cbe06a3035590b742e3d0cb8223005cf235190d488cbb033001a680d5406b2030c230bd0c688c1b031ca3afd0c688646032205988593075e82f4888b50a4c1d5a442606184355232ec0d2a0d2f03060885916be8882169c893a4707235bc36741d7915ae0b2609aa2862d25d085ba103e0499c232e73060a848e9a452397b5831a2878c0c1821950617a1aa9197606950697834ec1a9e06b0031ca87f40ec28b5a110002b5c32202bda43f61d5a1ffe05b443af0ada06270b3f831a22b5c43ee8c9e26a905c842f722cfc138e0761431601230127486ce4368a35bc1af60dcf06ed01c441c8c052045dba18c90c48287e0c688646032201830432a0c2f46ab232f80d200d3602cc02b1d0eb41660563c2b5c577c326c31cc11604fbc1001171ea19510d1030bd15ee8af64355215b01976040c46a3015885cf42c987ebc1ac90cc00cbf388d0400456b81830432a0c2f4577a1aa908340cbb10c3a1a542c0418d10c880646166d217e185f0cba465fa32ec0cc006aa0e080618835901a990b741a451a4ca195465d819801a8c06b006aba16e8e230af6865d2867865fc2b5c5cf415889dd432ec0cc006aa0359218f85cf21a910cc006b23b030ad715ed06914693232ec0cc006b006ab853b4617c7bf835541279097811822038915112750aef4bcc86398200230bd0d548cbb065d034bc0818884e162f097f129f0b8f457ba5f2057b432ec0cc00d4603580355d0b7c24f90b90861205bf813103a7409de3a610c2f45c7a18d11836060c031ca40e05cf4172142c618d6127c8e3f50b09120861d030ec319424f90e428e4646bb035ec1c3c06d102e32261849d41005127c85c8431aa44751aec0d9706cf81b781c7407210e4d824e91276848804c3012240982090642e3221181c36870e46b781ae41b7c06e5072383718190c89f644efa84d00c648c6645e30625831aa18a00ca404ea0a130c5b0c65102a1277093e425a812e012768b8e486a8d9f8293014a076fc17210c6aa11a1082230e818760ef6432e02d7c2038863246bb0721849f21721175e05d803bca197016be101c46bb01ae81b3e093a449da730540f80d8f4365235bc0d7806d2070f8722c258483900f140fae032e0839c20468d76035d0367c0dd006ee079ba100541d48a9b0537014d03fde200b050f8236d38de082e4218010c40a3c3b7e41cca07c0974077585af877590318775826084b08200a1721407220d1420701040174c05d6076d2197016be10234974235d840f80d9704832726426fe6ed2127c8635504683b6d1dcc065c105ba12a0115c046e46c7a1b210d948d6f035c81af01b7c0e170723837180e300deb070f8156140ce863a27fb0401449f282a40ab08de746f5a35bc0d780d6e036901b28096088db4e379008831aa828440a008db42372817008b02062190d093e504b2261c098a08db436521af01c3e05c542da8774856b2046849f212c10da48d6f06c7811b908b01dd216b4062c0b4d093e42e4281e90ba405d5032e02d7c2046939e0974235d80ab08d9f049d2130840f8136d0961093e425a9d6a849f2197016be102349cf04ba11aec0558435d0367c12749cc142610363d0d948d6f035e01b481c3e71f20c6aa05306432277ce3dc2d7d022c24f90c6a8987032a812c13ad01b4a127c8e474727235bc1af60de7036a81561130e12c20c6a9cd6087d1f5e849f218d51b1e86ca46b781af00da40e4706f5874cc25847dd0e70c24f9204692e84e4c835d809609c5906cf81b4912748d6f06c79cc1852f02a981536200645ad0408d3b5c1d3e06bb0365c1b3e070503840808040500ee602caa0198200a24f925d0a00b425b020780f328534120d0401420701df11db48a6e029a02418974410050c6aa00b076da29bc14dc0c864887018a40b7c08db4e3781695086020ba127c92e8449d212d83fde73060802893e4ff522d7c2046939e0ed704ba11aec04b606cb8366c1b3e0721049d27fbc11b6846e4260810c008400491499f0906831aa1b29221c86bc0326119382a121db01db6877003bc03a681cb6077643b901de81dcc0eda0537829b80a680ede42fd02c78142e0542431aa7e8539ac1e900e73232191aec1f6d435d0389808b01d28456b0363d0d908d6f035c81bf80e020581052307ee129da86b04359232ec0cc00691065f87118be742e3d3f548691469321a51197606600663832e81a8c0d57067d830bd3afa6ee20b9097ce4577a7119157e1cad42c2217a4181e2ede093c893e431aa1db9214a10a103ba2116008dc8d8f4365235bc0d7806d207238387c09608c8644bb02dfc129e85c5423e02d9c3f060400460f07281268a85612061040042a12153029da86b04359232ec0cc00666067301a440d4804b44bdfa106045345e68577c35b80da440261e6c85340f61055a055b0aef849f27d6114dc1ce646bb01ae83a2c8d8f4364235bc0d7206d20385012c10b7248163a2405584c06237ad08c406bc3ad70a5e0fa98783d16be0b5a3db505350e73235d80d740d9f071301c8433e01efd0200a236d3a501cc9423101b491b4c86d44a21820b91ade06b9035e067580e1206e60370827780b72063545c7217150b50065405072271c0fc28f3642a1228580f8c075e0f9425fb83ba41fa13e42840045c7a13501e2c91450ed9040042fd01dd1088409da467b219f119f48cfb465d819800cc40cc7066f835180d60068e066f01a503e108409074701d280e848b1e2f7f049e48f6012690932847804a7a12143abe87f607f514ed89019c468200a24f90b90863546c7a1b211ade06b9036901b641b7c06e5037f01c040e1404b044ef01604118c0b7f028421419262085c545f38194810cc05b945dba20b908ac0ace0312016110bc418c60802893e42e4218d53d6284a8025c825bc096c05c54237232980ca80d8f436421b251ade06b906bb035b81b740dbe03728373c1afc071c0390827780a108a1f050721188105c96190f59818c50c4a8bcf02f4042582e4217c4275473990a728d7606ef2377d0d740d6f035c81b480d9073260b9086354309018e83d081e93454d819300b8a85c0446304eb511b686b906c7a36fc1ade09de037281c64e98474480b801e8b0b8b0e1b48091d94838627a290d721ae20b6a1f861c2e870c46b781ae41b1e0da639930a6f0e89071643b281d1646c7a35bc0da40e170ec493a68200a17210c6a902349cf076b81aec06ba03740375c0df00e26071d038f80e421e584278079750c741dbb453781038174c05d607872156114f41dd74f201dec831aa321914fe0558429a1dce8200a24f90b9086354f1da793c190c8a7f0f05055882e4218d50c74053606238156118ce8a7a0f2002e3916dc1e36085ca14400bc828da1c3e9d94435e078d90d946f7a3c3a9df803c40765033e01f860802893e42e42136009b2040e05d3017581e1c9e260e890156109608a7a03692429ceebc18d50c240a9b032602e391c368d6f037281c649d8424f90c6a8c86453f815613c1e870e470fa1ae40d780ddf0365014e512de11ba127c8b8e42e3212e416fe76f2272a05350258244380da48da646b781ae40e120e1b037302e390b8c865402dca74a109b004d9141d093e42da82e391c368e1f46b781af00da406ca046da11b9118c47ea0802893e42e4218d5273c1dae0edfa77390c741dbb4537826bc09b2040e05d3017581e1c9d1202ac229e83b6c063545c7217190b6a064902b4818c9274885a118b7040142e4218d5190c8a7f02ac229b8221c046e4e8b227bc09b00ba60ed38189431941df00f349d9433e11d9d09611d940e8b22e391b1e902f3b130e1b4387235bc0d7206d206e3012c1115c13e61c8e8e4e46b7835ec1b1e0e1b036a9019831aa29fc0ca40ca6050721719214e1b960c6a8a7a03151d378369214e51ade377a3aa23a6a08b008af0a7309b7181d0660033891ec870da387d1ade06bc036901b28e64c386c5c7412790a848a86053b9d72849f218d516dc064c0e8904b0829c1d3b865d81ac0183618e60d921ce64457846e8e23013784edc26ec206413945cf415090c688d060358018e50c1c0a76140d0a1e04a7a23bc513c1001093c88df02388a27836508db84b7072dc237435bc0e120e1b25f3071146b787168c068615824f218d114ae287a093c854244bb92018ead02b18597c3ffc2da469344edc387c2e3474a10d909197435c816d8115e73be0800849e446f811c0497c1719171c8b7e361b0400424f2237c08e2144a096085c6485386d282a12285c4ebc18d51c8e0e563a191c5045bf1267841d849a85b70c9a831aa37a80e4a1cfc0ab106e803770287c51f432190a8015622240379e0a10850645f38610849f244f809608a7e08991c928e9184018e92863483551cb5868301ac0e5dc236d08dc8462252b06b049280c2f8e5e06b0830c24a184f5432ec197c0d1b068d014f054d4100511b69c6f0231082e853f023180ab09c8e11b70a1b0e850efa832b0c86865f0cdb82a1218d1388889d7467b233dd19760cbe068301ac00d021cba031ca2998e08c29bc64341118110e20ba0e4a12d12179093e46b721ae91ade0d7606f3842f1097215621b5c12ea0d0290310c31093e431aa12e40a7013830b890b261e1f093e43648369c9d7c2318258414d02ac418d115ac0aef4348a34991976066003580355c0c728c1b185f0e474392a39391ade0d7606bd8363c0d7406d539930cbe1a1f04014433010c0284c1005127c88db423721188118c4b7e1274893b4200a236d08dc84300210082e865d8d0e831ca15090c1c425e08b011ba0d9492a1171d11f00f0d0401449d224ed0910402a0c7290a9173d042908cb0b8f465d2331919760cc7034881aa80d4c0aef430c22eec5cf41aa923e2140a15ac722a15ec842a08cb09de03080508884d0189485cc24f9223a8d7606cf824e9130c04c202e3215610e208d7b0ded0deb435e06ca8891061684c305c68577a47e46934172115f685f015ff093e46b721ae91ade0d7603670386c1b4e093b4da88b8e849f217210c6a8612031d019540b8a84b802db013e513ee8bce0c13045508dd093b48a890bc8200a2d781276893a42e32211c092285a215f706354369236991ade06b906f38386c0de4055842e3219542a0c24f91adc86ba46b7835d81b1e0da70237222b8258424f90c6a86ba4933a35d80b7c0da70392842f125a212c20800887e376d050e1def050e0e65050e0ea3050e1db7050e1e5d04004437810f020646b64df54144028d41b391b3e86d146b7835d81af607110723838781c8c67c20800849e465d0337c2f6e1032171e992c04eda5e8d185e89da42ef02f5c5cf437dd1bf48dfb46b7835d80d7807110723838780e4467c20bf415e619be8671465d8198019ec06a40c9609db830309ea835914ed85eb8c2f85c7a32e9197e8cc6465d81980198e0cf6035501ac80d4c09db4a7682e790bbc18621bce8dea437b235bc1aec0d7b03888391c0e42071033e105fe0c2d04dc022885e4c4edc17211af49b4f46bd82fdc17ec0714176f093e4ded8156125060de746f5a35bc0d7806d20365012c13018893e4ac6a12d42374142837349bb7422101e000f748a1b02d706f3d36863dda09fc09ba13d50401449f220b91adc86ba46bba35bc1aec06bc06db01ba81b4e06e90258214400a1c6e66171e8634431ca181813d4861544dd018305cf46ed0ddac21d820646c7cdb041005127c85c8431aa26bc09b40eda45af859c8096086d246d321b551ade06b906bd81b380dd40e1b06cd0393812748a3642e321245188e4e0e368e6e56127c90bc4ac2825b8db0c150937248a4736c10401449f239b836c0875603df03dfc1dfe0f6e03dc01e00105c8a1b06b721ae91aee8d7a43d0a35bc1aec06bc06bd836d80dd40e1b071f8369c0e4a06e9038a067c0096085100db4a1ee9096205a805ad017e80f78992a3341093e42e426d3d2178896e028d217900a1c138a09c4146a08028780076fa20b916be6d6a14363bee127c8d6e435d235bc1aec06ce06d3842f11276896e096113340b8d0d6e435d2499d1ade0d76071f81c94266842f20802840e041783db8da141158d9646cfc1cdc0756367b054245239b1f877f81ee0363e87be07bf83dd91436050e022b01e850f2c9b2b0d96216a016b40f774d2c87bc8d8d1ae8849f217d80bf407ba42d70159435d08aff42db044806fbc286c0a1c1e561dbe8f7645af811588c94286c3b7416d8232e67920800840c4d87865e865d232fd19760660066d019c4901432f81a0e4962096085be25a30542431a232e9197e8cbb03300346c0d5406710359047b029da66f20ae02bfa198c103214363d5a14361ea614363d1e3344100223e233da127c86ce46cfa35bc1aec06c5036901b24096084b833e304860f790fce03f283f190f349a5e0f4b093e485e22e391aec0e1b438721ba01ade06b9028801b481b5c12dd02582120025d41005127c99cb025821b491b4c8da7436aa35bc0d720d7606bd8363c0d9c06ea06f381c241c360e3f0363036681bb606ba0713039380ab0850a0cea020b9105e19d60cf806920171c85a805ad069bd33e805fa0d578286c33ec1dd20a848a47058f1aaa866d246a0ccbc1001093c854245c7a6461127e04a002508128809921a9a0d4aa13500f1289db423c1a4d820022e3d0ab407d64d4a0af7850d9a93823c1436820026a1d0fe48f56423c0126919b48cde465d8198819740cfa238d1a730d3ba11e009348cda433723379197606600331035180d600d5706938665c306c3d3e0fdc8f4e4935212188f243fa90f5298274243126a82a123f380fca07c4073d83e980f0c0eba0773a1f891f8c8a1b02870291c0f4a879a4cfa0150934b2992c4c9521324d29447250cc0067108f606948332e143832e10d464c95232ec08f04a8a085810320934943519f50c57238b0b5605ab87ee8cfa067d50a848634431aa17e8343005c642dd04cd134400c8646438311c0b6a0632485ca3f5c1fb407d4078781dd10f8c075e073f018980bb80a47050d814380f4c8f364a628472524ae14ed031ca198014ec06b60ca305c84315016f80c6484900312014850be22ede0b500b5a02a1218d11436050e0cfb01e991fae0fda03f4a1fa10fa80f0f03ba21f180ebc0e7e079b216e5148e0c870a628472529da06394330029d80ce2068e08f602a690a64192a32e10456257719e60fc319e803f0a115814364aee0b9085ae05c72171926688bf605fb8bb783120bb7822101dd1143604560a3708d782e4218d516ce05b502e082cd9190c8c3e0315019590c62852145ef04e985af823fc49dc10050b90863544d78136009b40a36451f2311caf2412c42f3891c402d402d7c0b5c0b5a0ca726691337e8eda42210f0e8cdc82c7833461e9615348615453311e5820021509163c07c4073d83e980f0c0eba0773a3f190872087b084aa1031131e053a0242822fc16ee065e4b54097f858f1990850d980c865d04ac820641279332e17f1466fa19c519760660067b032fccc8c336919bc8cbb0331032e819f4197713b5054245c7a3c381f9c07e503e2039ec1f4c0786075d03b9d1f8c8a470c95064b03018960442870286c0bd2079a43d2a2e7932d089ba2509040045c7a1394211a0b9e4952040c862b8bb78cb4248c4cb5c2cbd0b3286450b690499424d21214a16412790a848b8f431a2337c0d6006b404a7a47b029da0485029d012650cdc866003470355c15348a66031ca16f00c1c0651430aa31380c0a2e7a093c854245c7a64601e1c0fce03f281f101cf60fa603c303ae81dce8fc64c06214381436079a43d2a291c3246192a0c9605811214214c502f48253d23d80b9e424281814093291cf215d0b8f45f796aa824f235190d488cbb0330033680ce25fc608008b8f421c821ec0818926a466322fbc0bf20cc703530b9e8c83a64383224044203bd01db0c88c11083b94643d08843a6a0bf4643608841dc208840eda072d86031143613400edd0400424f2601431cc18d84204825381cbe0e8e03a501d010e84980c42870286c0e648e6742fd063bc2f7e86914693232ec0cc047660c688d464352232ec0cc006aa0359040d4251242ba0800849e42a12205811be047003b301da41d348761475fa17e8148e17c5093118c9076d01dd50eec877003bc01dc80ef4180c450d81db90bf417ce4348a4770693462c508008542478301f041f340f9f0c062143814360f2e43d1217e8148e17d04348a1a5119760cc7065d033ec211a09db426e040c820021509171e988742a60152423d88cdf4338a19c919760660066381a440d5406a406b386244312a189b42ad02ad82bc460d82f740f1708508603114363d3e171e863445fd817f861742e3d17340f2703f92603114360f5642fd047250ac22bde093c854245c7a61d517340f2703f921fd930188a1b07ab217e8148e185b08e4a19800ce21442129f0400424f2150930b20f1707f503ebc0fdc980c42870286c0f388f4f42fd0291c298a10a50850853b4129e985b020621210211a981d48d40cf6823d01584a1bc1001093c854245c7a61250ab40ab602bc21a451a4e8cbb03310291c19be0cde0a330499824f22e3d0c68982f04a7a337d0ce28672465d81980198e0691035501a901ace183642ff031b80bf44212171e97ba0a7682bdd15ec861845dd97bb82a121214304e1829465d83368be9435180d60607e0a848b8f431a22fec0bfc05fa05238474030b45ee829da054245c7a291c0932866e466f219800cc40d57067d0349c0c3089da44eda2bd917b605de173d055846f3a37ad1ade06bc097181b2823741001093c854245c7a135009aa0e5e03a701e040ed88f1642fd0291c09d88cf6467d232ec0cc40cdf066f0253d23d8048509330a470a850400424f21509171e855a055b015701cee0eb603e081dc91f4c8faf44cb011000af086914693232ec0cc00cdf069d819a8129e84654242825f82cf4291c24cc2ee830c41f251f1e8400457ba2bd92f7e8561056d902d85dd82f585cf415842064336919bc8cbb0331035181a4e0b8f457ba2bd90ac00ada173d0b8f42fc02fb85cf422d84a7c30783d141001171e85fa0221018590d548d57465d819801a8c067c06930276d13b48af644d382ad817b62e7a0cd28cd6465d8331c0d600d5a2d3905810b0d16b54bcb97918a76a47f8348c32ec66fc2c983eac16443eac321916dc5ba60cf8919c08cd093e42e4218d52dd0175d42db012e016dc096e02e105d942df0169b46bb01c941cae0c86432b25dd5127686ce4368a35bc1af60711072302edd2290319a0b90976e05dba1c451ade0716071f974782e42452017cc0c66471fa35bc0e080e0e0b5e160e8200a172109b004da0b3925635092416c00dd5040142e4218d52e8889af026c013680bac1672424905ae91aec07250b5fa35bc0dd40716071f828d9188e0c864315031990c240b270bf904014b9e238fd0e408d6f035c835b81b5c5ca2080285c8431aa5bc1188e16f8063325c451aec0daf070f01c940b888c8642df05c88176e871446bd835e82e2420ba21261aca13b4863948ff0cf689280cdf8200a17210be217120417235b90d708d6f035c81b381b340ddb051f214850a30093b092104802df3040142e4218d50d740d9b037701c140e100e260808020b90b2a0bb74240017c40be00521424822d1d0b7c0c864723a35bc0dac0454097505c8431aa18a818ae0c8645dba1c951aec389a2172863246bb018a80c580e1a070f017002e241721173e0ba6031205b800c64862a0b4c16d78200a38fd0e408d6f035c835b81bac082e424016a98200a17210c6a8c67484d017902d8e082e4240014710dd48dd746b7835d81c8e072924f7063546b721ae91ade0d76072781c9493dc35bc1bb4159243160a3e82e1016545a3c366c0ddc051e451f218b024841005127c85c84b412136009b415694b3922cdc0924565e251437de0bf22e7a09c21472197c19d60800849e465d0199019be040c44a7a121008720adf022f085a8a76861882e4238982ca82ede0b90863545b7032191c8e872546b7835d80dd40e3f071302edd0c4857120c6a90bc45c7235d81c3690b946b78311c1c8e321a0802954f0ac4856142b1e8c570b3c859702cd642f211fc093b497421b3914360d6f097192bf876d223f81276958d48458d9e85af816b8773c35d80d74082e424001150097486d646d7235bc0d7206c5036901b200de859061ade37ba127c85b6025c02db812dc163f0b2a235d8b22c10050b9086ba06bf81bb80df00721085ca20b918cc85f105fb028f9159e0a2f084b0d8e03648369c1bd408d749d088c78200a16b816b405c10b07235bc0d7c0d8f06f7038fc11ae846e45678286c2c5c04250ae7082e82e4218d52c3e0c86439221c950d720d7606cd0376c2c3284900517814850be218c62c2c06314517858651aec0d8e118f0d9b03770124051fc17210be21148472ba35d81b3606ee0248052182e4218d50d980dda07238395809200521464322f9c32b410050b9086354ad0216b816b40f0e0af1a35bc1adc06cc06dd037680e220e470971820b909200bb74240013840c48051c46eba4a0d1aec0a1b06d7813a40974852145b7018a864341005127c85c846c781b580dd40de7071f8393c0ab08a1b0ada82edd0c4815c40ae681471090004b504172235d28741ae2080285c8431aa13840bc80bce0417218c5193456e60802893e42e4218d516dc096e028e213840bc8082e4318a1ae90c540d7603928c868200a18d50e248e26438a21ae41aec0d7b06cd036ec1bb6072506bd0124009d2082e4290a120008a8062a096884ba8200a24f90b9095890ac7a136009b41569459b856491ade06ea070d840a8ac6c1b301bb404900a3d05c84ac28bb78200a1721135e04da0a350e264aaca35d81436408e080285c84312055c91ade0d6e0971820b9090004e1028e237590dd886b9035e01c800d800c6745e38425849f217210dd40e1b071f82e3918ce896e02f2051c8200a24f90b9089af026c013681e2e862c051f237690ddc8d6f06bb01ba82178896e0a35093e4388a1c491c4c8d6f035c835d81b1e06c60a8b10bc8200a24f90a8485c847ff8156415740abb02af02af8176c073c075b81e100f840f8707dba3eec0fbc0fbf03f002078082205d202ea84e081dcc865c0a59a14280a9c055102870286c0f3287a44523854341f4e85ae057da37dd0df88dfa46b781ae41aec06c503690391c1b0e06c9070f042f10b8c95154254012e095dc24f90c6a84b0426202dfc11ae8c8642da845982ba011080bf414c50a76852501f5c94ef0a81a25d89e5424f9096086d246d324db51ade06b905ad036581b6c06ea06cd036ec1bb6048102710124009d2051c462f0521849f212a0a75415090c688caf20fd0634431aa1f55115e05b6087ba4e9516b407004380a38190fb08d6f035c81af00d980dba06ed0391c0d90070e03950124009d208d742e2a148508b405ba0313031780c540c864643832690c728c07297d06b04359232ec0cc00cf608e4a13704edc150914ec060e08fba48b9285406514279013c428688cbb0d6913cb07d3a47102928054242fd0291ca55c4a2430ac15090c6894654657819600a980639435821ac50d648d6646b3a32ec197c066003310331c19b40698065f834b80ce411e829270b571f5d0400424f21269093284760a358408d273c0d7606eb81c8428fc8a9b0a402311c25248fae4258811e8900418c9147428de0800849e42ac214d40a6c110e046da116828da07a44a37225d8129e88ee058f04240206450f049f4231828b44e86093c8b5a07d721f6108f00485129f093e49fc85039287c8a7a0a2d012c1259e8deb435e01b289cfc18d50c2406d246d321b551ade06b906bd8379c0e2c0e3f06cd0376c1c9c0558429b032190c5414430248028fd145c05fc0c630b5a271d0ad6024282bd923a41266127c941f0258236990d7206c6118f047809350af748e9049a83310cde82a1233680d0009ee4547014c80932849a4243011e884ac1509131e048504bfa19d10cea8cbb065f033680cbc11e80933053509cfa18d51b1e86c84365235bc0d7206bc072381c041bd60558429f0321916dc13a50fab093e431aa236d1b1e86ca46b781af00da40e170723837ac1c3e04b0429a815610a7c0c8645b702e390b8a8b5a0b81093e431aa184812ec0a7b09dc815610a68053609eb8236d1b1e8d6f036c836f80dca0719072383958262089de0643226180c540656460b01845163c05064617a271c1aae866002211198849f22318098804c103d224f290b500b560811a1f611aec07080b4905ae27490400424f22c7823e090a108528355d23d8094f48f4019800cdc0d26024d22bd911dc056c08190deb49cf21af00b5c0b5a036503e9d0fb0935511b70610141d04b0446308db849f21b200e1c08db426205c582372485c583c17002e2c22bc583c408d15f68d761bf50a1b096788db8974846e86f3a37ad0dec8d6f035e035ec0da406ca03881019849f212a0118c08db4365244390d784c260c6a86d2436aa35bc1af60de7070d839380ab085c6429b016f864344d4d155c1361049f22d7c26da1358430901b391b3e86d04368a41091ade0d76035e035ec1c8e10bc4717839189b1418480da486d546b7835ec1c360716071f839380b8c8b8e42fe1334849f22d7815f68df746fda35bc0d7806d20368024ed127488fe25a1045a264705800b15093e497c04cb9091204b0436921b551ade0d7b06f3838fc1c9c100609a1132d858f02b58263a30be126c4cfa0b002c5a10ec087e24d5133902ac24a4914760c470c650635429b01464190c862a0c6506354633a31990c920ca6190d04b4129f132c05af92e8898ca35bc0d9c4c0e1976066003580355c0c7286060c3108c603d222c7815ac0c1e08f821aa9197606950697908e849f21b480db20dba06ed0391c09609006053d9307831aa236d098c86ca45bf81af0190c8deb029b05588981237a91aec0d9f05af893a831aa15610a6c051606432147916fe04e9496784c682dc85c5831aa23f80a6a12e902372363d0d9086ca46b781ae40d780e4706d7037ac200c4b52115e1f5612769151204706b044f7232ec34041005127c8d6e0369020b908a812c2080286b806eb020b9084204200a350558429f0c868567042582ac212e90a7c0b6e190d04890961093e4463029e8096085350ab109971535093e431aa16c40b6407da07bd23d99170e8525086a90108808235d81b1c06c9046388d7824f21509099404c8129f06ce46b78dda82da8c868821093a820022e3d0c688d0606a302e7920fa0bff09178a0685c7a18d117f605fe0c2b0580163709be13b711290c310cda093506bc1c3f05b6232f0cbb067b09da8200a391d0e4a8d6f06bb0363c0d74046e422b082e82e322df8258424f90c6a8a7b029f012c1190c86d546bd8e4e86b78e478303063984f72185520621a0608501032197648c20dd48dd646b781ae40da40e47037a0413090543268643412790a8486b046b3a32ec198e0d1b03390253d0a742a6a0a8486344647814c4165c23ee24162a6a080090a508190a1f147f0d6e435d235bc1aec0e1b0392903c860f061588ff06398330019f04edc3ffc1cf68b270e8b0af748940618860f0501831a2183820fa90a90c730d0606a3041f4503432ec355412790c688a5602960501865d8337c8f6447b024d432ec6a7c100521788d76035d020b908ac046e46c7a1b291ade06bc07238387c85d41ae10d72366a1ade06b9037f01c048d0c1ae8417432ec67b42efc4edc32ec66d433d84edc10a4280c150914ec060e030aa1aa90d588cbb03310337c1a3c11ec153509e60277230390cfc8cbb0d5104b042ac2435c36943ffc1a6c0d3f02da0b2f887786c8831a218180c8c08a609690542431a219e00d6206394533014c44dfc27fc4ed440182ac41a51198e0cfb13b705b609750b7f0b8b06510c730cbb197511ec0933097b1535040c4242094f865d86b082062121411dc253e115e12c20cc00d5723e10542453b018380c2a8a064355232ec68343078163c30be140c89e609dd049e42a121324131e253e0800843a021f040c83070639824f2150920c0094f42648126519b4866e465d819801a8c06b006ab909682e4217988e74100110dc087708190cde43310d27824ca46746abc2f3c64d432ec19741032181e04e013ed0400465f819f0211a103209d01486142e150a0b908565057fa2bed234005f0176f0ad615ed040142e4218d50c24042402c222f38192e04f80c1510600838041e90cd28cd6465d8331c1a8c06b006ad109685cf232ec6a3429d831cc1001197e066e02062121824c41604583c172115fe85e2224306600cdd06600cd50635430910a68330019f04ed41b29221c86bc02da8387c5c74100522fc85b6085e22e391aec070e470fa1ae81b3e06b9035e036b80d9404ba423f020b9110e08d74218093a8200a24f921dc8a1b08b92221c088c082e435d245401aec0da70961093e48b2841080b8c893a470da387d1ade06bc036901b28096084c111af0401449f2455c096086d246d3235bc0d720d8f036701b1811ae893a421808c7849f21310130c08d7449d21b251aec367e0c6a8d6e435d235bc1aec0e1b03928435085e4172117be0bde0cad0b1e056b017e8088409db48800af6821708db831aa1b490daa8d6f06bd8379c1c360e4e02ac22e390b8c85b521bf093e4262843790ab085b5037b22e391af61c42185e8af646aba1980693415184edc276d0c30867c43300d5782c08584881784b083eaa11603ccc24f90c6a8da706f5038780e4a10bc425821719098a0b7f02ac21930643435d81bd41562127c863546c7a1b291ade06bc03690391c1c3e04b0464322dfc2e342bd913b4869446638cfb849f218d5194c10c3190d0a7f190d10b946bb10bc8200a17211574055e03eaa16d8171c90aa160f06b90e03093e431aa4358171c85c642da84378096086d2436aa35bc1af60de70727015610caa321a127c863545bf81314190c85584723a35bc6f3c433c49f435d870f417190b6a0b7f190d04b0426205c6870da387d0e208d6f035e035ec0da406ca037b012c111b489870ab10e474727235bc1af60d8f036a842c046d438780e4a1006171d05c8471301c84176e863245ef8c67850721b891ade1b96098812c213be13e60a848634481a841f830c44230380c1a910cc01aca1ade386e0c90182a171e8634465d2427483842e3d0c688cdf4830232ec17f605fe202305c842f101794633c29d8280c40d484541001200a127a0cc032fe0800843820650c1e02b60160058bc13904ed41ae438741ae46eb42e3d0c68908442ff041f5207018e60a848b8f431a21859185e8bfb032c063985c7a18d10bfc413e0800849e42a124190081888b7021c01195209204ca129f054245c7a18d119748cbf4663232ec0cc00cc7035501ac80d4c4152093c887a0823041244a7c1509171e8634466fa19c50ce48cbb03300331c0d5406a406b3840d40c728658081c030bd18342e7a093c8f9b129f093e44cd8267c25841509099008ba08cb054242650114023343078617c1b391b3e8d6f06bb0391c1c3c10060b8d049e431a2129831cc15090cb006040c310542465781838617c21e8206432f86ab422f8206435bc36942e79081886a646638cc684b70b8e86b7835d81adc0d9f04172245c49d41c94200c4072080286ba06cf820b9122c24ea0d920da7070f011b911b6893e42e322e39098804b809610d6f1add06aa0c2d0401435d0367c1274893b448b023fc417412c108c220ba0c0a27ba200218d60818894f465fa1980338c1968196e321a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21445 25540 == neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21445 25540 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 76, 79, 90, 113, 120, 145, 168, 193, 206, 212, 249] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b96 b103 b106 b124
