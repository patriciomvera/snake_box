import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))))) (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 40133315338247) (leaf 40133315338245)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (leaf 113810124955783))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 1187857))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 14698143899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 34636696870935)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 97318121824393) (leaf 128104984289447))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 24741897609229)))))) (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 33538124849165)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105872015)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 35737416605713) (leaf 106114751783081)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161715) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (.fork (leaf 106115557138589) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 119310502125705) (.fork (leaf 137826103698209809360273604) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 120410416455883)) (.fork (leaf 113813212455051) (leaf 138430640403998419151503498))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 130306960629963)) (.fork (leaf 130305886871693) (.fork (leaf 130306960629957) (leaf 130306960629901))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 113813078204559)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 132506252353743) (leaf 132506252353741)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327672045637)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003847) (leaf 65426781003799)) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 123709622509769) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 142662397308512430458568904) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701)))) (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890863261)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418591))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 123710025212121)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181492323) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627415068771) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429613)))) (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 110016824881924623630434348) (.fork (leaf 132507057823949) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856689)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 70926621139061)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 70926621139049)))) (.fork (.fork (leaf 66528440295481) (leaf 70926621122665)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141303956250817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (leaf 4292879))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4227349) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (leaf 4292895))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4325719) (leaf 4342103)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (leaf 4260199))) (.fork (.fork (leaf 4276583) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (leaf 4522399))) (.fork (.fork (leaf 4538783) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4522419) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4473289)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (leaf 4473299)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4522457)) (.fork (leaf 4440541) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4424181))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (leaf 4555263))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16644137080) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13690830867)) (.fork (leaf 13691412556) (leaf 13825064979))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (leaf 16644202616))) (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 745507) (leaf 1794083))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (leaf 12550783022)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 1990851) (leaf 16644595832)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 131955086458956) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (leaf 131955623329876)) (.fork (leaf 16309190740) (.fork (leaf 14362042454) (leaf 14698594390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (.fork (leaf 16309207126) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f18f958c3c6195620f185d58fdc617d62f71844d8ddc63f36277186f58edc617b22b718bec8cdc61a12237184e28f5c612ca2d7186b28d5c61c4a25718bf08e5c612ae2971864c8c5c611ae2171849c8f9c63d422e7186188d9c62f62267186a48e9c63f122a7186198c9c619c2227187098f1c612a60c909638c5a54116934718fff891c65422387195d88a1c6756230718f9d881c63e563fb18bbd8bec6130e37b1998089ec61ade3bb1989088b425763097119d8c311447630a451ed8c38bc5b630df71ad8ccc044b63177b1cd8c7dec53631f2b18d8c32ac43631edb1f58c7e6c5d6320611b58c24644d630c290ff24eac618022ab184368cac67aa222b195a88f2c657a22cb186c38d2c6170e24b18bc38e2c6195628b18b558c2c6135620b18fcd8fcc615762f31847d8dcc61736273199808ecc6182a2b31850a8ccc61c2a233185fb8f4c61a3e2d3191688d4c62f322531853b8e4c63f6a29318be68c4c6185a213186568f8c617b22e31849c8d8c62fc2263184778e8c6196a2a3184e28c8c61c4a223186708f0c62e9e2c3186188d0c63f06243186a48e0c61866283187198c0c61c2620318b898ff4612a62fd18f858df46152227d186488ef463eaa0b0c95e8c25c467a3312111e8c8b447ba3330116e8c5dec6ba31f7b12e8c23ec73a31f2b14e8c32ac63a316ab10e8c7b6c7da3167b1768c7e6c6da309eb1368c366c75a335411568c342465a339c1047348b4618023cd184b88b34610da34d1850a893461c2a38d1840b8a346176a30d19ec88834619763f5186848bd463e563751841489d461b9a3b518b3d836b256a3097119a8c7ffc72a1235184f182a8a7aa3097116a8c7ffc6aa3091912a8c894472a30a1714a8c35bc62a3330110a8c5dec7ca308fb1728c7cac6ca316ab1328c7b6c74a3167b1528c27ac64a30b8712904894618023c5184b88b14610da345198488914666023851860a8a146142a3051870a88146102e3f9185fb8be467b223791868489e4663223b918b3d8ae463e563391865d88e46130e39209ec8c7bac5b230deb1ac8c32ac4b230bab1cc8c2aec53231f871c904c64612e2219184148fa461b9a2e9186d68da46196a269184968ea4617122a918bd18ca46130e229186c38f2463e562c9186558d2463db62491855d8e2463fca289186ec87ed2612309711048c5dec7e231f7b1788c23ec6e231f2b1388c32ac762316ab1588c59ec662317071188c311c7a2309eb1688c2e1c6a2317a31288c24b472233e111488c3424622308291088c37341b593e1184738b84619d236118b92898462dc63a118fc685d0a54230c011908c25c4442309811e08c5d84582308e11a08c2204482333011c08c7dec50230cab1808c38ec40230abb1ff0cc5045fc31fb51bf0c30b414a927e184b88ef8619fa2be18ffd8cf86100e23e186038f786140e2de18f958d786195625e18b558e786135629e18b958c7862dd621e18f4d8fb862f362ee1851d8db86197626e18bbd8eb86160e2ae184c38cb86108e22e1845d8f3862df62ce184838d386153624e185ed8e3861af628e19bd08c3865ec220e187048fd866b423ca097b0c30046ec3097113b0c21b476c31fff15b0cc18466c30c4511b0c29147ac30e4516b0c2f9c6ac30e2f12b0c34bc72c30df714b0c2f6462c30ae910b0c5ba47cc31f811730c2fb46cc31fa91330c2a5474c317bd1530c5a7464c33c611130c7a1450c13c6186008b186133234618ff2891862e8238618b56826d250c30c8506414c186149a3ca09030c25c47f430a4517d0c391417b137a1860089e8610da3ba187148ae86125233a1869488e861aae3da1854c8b6861aca0bd89ad0c30044b4309711cd0c7ffc53430b6118d0c5d84434308e11f50c389c5d4331411b50c7ed44d430cad1d50c375419692aa186568ca866c8217a29150c378c15453ca184b88b286714234a186638928611ce25209c50c3004514309711850cb484414309811f90c5d845e431f611b90c23844e4308811d90cc504564317d91990c7ed446430c2d1e90c5ba414a92d2184b88d486424225219490834227243312105da4a4866a823121849685e8a42430c011f10c25c45c430b811b10c7bc44c4320c116104e88618022a2184368c8861c52222184948f0862d0a0a989610c3004684309711210c21b470430d091410c360460430b671010c239c7f831fe717e0c365c6f830c5713e0c7e3477830e4d15e0c5c5c67830e5711e0cd7047b830bed16e0c5ba4738135c18bf689706638239c18bcc8a70657020bd898e0c7eb443830c691f60c33a45d831ee71b60c24144d830bc51d60c7e0c55830c311960c33e445831f731e60c33cc59830d131a60c2a4c49830d8b1c60c322c5183166d1860c2654161920c186008fd0612e22f418be68dd06628227419aa08ed061a122b4186c088d0266830be104da48d062f463d418fc68b5061c9a36409aa0c20a44a830dad1ca0c5a14408129418f8685b8a62830c0110a0c25c47c8317611720c238410e9364184b8899061a123a4184738a9062e4a32418b718890668823c4186748b1062dd217429a20c5e6417b1244184b88e1063ffe284187138c106142e0d089020c25c47f031fff17c0c37346f03178913c0c5fdc77031fe515c0c5c942f453381840088e0617fe3d81855b8b606103e0e009ac0cf4044b0329811cc0ccc0415f929818bbd8c60611f621818f958fa062d562e818b3d8da0613d6268185c388402750308011540c79c4650317ff1140c2cdc79031eaf1640c27bc69030d3f1440492062d7a388186ac821da51030af11840c380441030dd31f80c5c4c16252f018fd68dc0612aa2701858a8ec06161a2b0185c1859b26603086d1180c7b7478013d018ffd8b406140e35018f9589406135639018b758a406130e310186bd8840612e23e0185d68b8062f5a360186e6898062f463a018596834225403172b1900c7cac44031ffb047e4f0063fba0bec9600c200468031e711200c284c70031ed31400c38046003082f1000c33bc15e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3679995c899e62f463a79864c8a9e62dc63279858e889e6173a0bec9e3cc300458f309711a3cc5a1448f323b91c3ccc44450f30d09183cc5bac40f31eeb1fdcc27ac5f731f2b1bdcc32ac4f7316ab1ddcc226c57730abb19dcc2aac437123b986008f6e62cf62db984bd8d6e63e5625b98b558e6e62e5629b9865d8c6e6153621b98f4c8fae615322eb9995c8dae611821f80935cc300475730de1155cc5b043f1132b9860088ae612423cb98590831d2597327491a5ccd264497331111c5ccf26451733141185ccf664417322d91f9cc33f45e731ffb1b9cc201c4e730c071d9cc7cac56730cab199cc5aac46730a6b1e9cc5bac5a730a3b1a9cc2c1c4a7309871c9cc211c52730b1b189cc256c427309071f1cc2a6c5c7328691b1cc30044c7309711d1cc21b454731f11191cc30a444730dad1e1cc233458730d091a1cce2a4487317a31c1cc7e4450730c51181cc2c0440730c811fecc5d645fb30b111becc31d44fb321d91decc7e3457b30a5519ecc79b447b3085d1eecc5b8c5bb309651aecc35944bb30a991cecc21a453b30e4d18ecc220c2cf121d986268fb662f1a2ed98bca8db6617aa26d98f4c8eb663e0a2ad986b28cb662e8616e2916cc7b7479b30e3d166cccc0469b3177b126cc7dec71b308fb146cc7cac61b30cab106cc5aac7eb31ffb17acc59ac6eb3175b13acc5c1c76b30c4715acc27ac66b30d9b11acc2e1c7ab308fd16acc5e646ab3295912acc7ab472b32e5906d64a56612e231598466885661a6a3e599ce089e625cb30c011b2cc25c44cb31f111d2cc5d9454b31ee5192cc2f6444b327991e2cc30d458b30d091a2cc5e8c48b308511c2cc314450b30c81182cc5b8c40b30bf91fccc2c445f3317431bccc7c3418e9279986008ee663e222b9985da8ce6610ea2399845082c427b33097116cccfc646b3308cd1ab4496661802399984368a6663ff631998403886663e563e9986558ba662e5636998bbd89a6611763a998fc08aa6617da32998bde88a66152a08b49e4cc32ec59332b49055d4d2662cf6249986bd8e2663e56289984d58c2662ef6209985038b5227e330c01178cc25c46e3333e9138cc7b747633093d158cc38f466333301118cc24647a330d19168cc5dec6a331f7b128cc23ec72331f2b148cc32ac623316ab108cc5dac7c33167b170cc59ac6c331f1b130cc5d6c74330e3b150cc2aec64331707110cc311c783309eb160cc2e1c683317a3120ccc44470330d09140cc7e4460330851100cc31c47fd32e1117f4c30046fd3097113f4c214477d30c5115f4c320452d133e9860088fa612e23de9867e8b7a63ff635e98403897a6180e39e985038a7a63e5631e98655887a62d563ee984d58bba614d636e98b7589ba62e363ae98f4d8aba616b632e9851d88ba619763ce98bbd8b3a6160e34e984c3893a6108e38e995448a3a618d630e9866d883a611763f69854d8bda617b6376986bd89da610a23b6986288ada616023369864088da63de23d699c348b5a64ad228689ab4c30a41b5925698bd18e5a644d2296984368c5a63e22216985888f9a618ea2e69852e8d9a614aa266985f48e9a63e1a2a698f828c9a61a4a1ff89134c5ba478d30ce91634c5c9468d316e31234c39347421386998348a1a618520bac9834c21b440d31f111fd4c31345f53178d1bd4ceaa44f530b111dd4c31d45753179519d4c2f5447530dd51ed4c2fb45b530be91ad4c5ef44b531f051cd4c2664535317a918d4c2f84435309b51f54c5ab45d5317a31b54c7b144d530d250ff24eaa610da2aa98bac8caa62dd222a985f68f2a62f7a2ca9844a8d2a6554224a98f888cd02715330a91454c29347a5130a98600882a610da3f29850a8bca61c2a372985fb89ca645a23b2985da8aca65e92332984dd88ca617560c5a9e94c30045a5309711a94c91244a530bf11c94c5f24525335491894cd72442531f2b1f14c5cac5c53081b1b14c32ec4c53177b1d14c261c545333011914c33f444530c071e14c5aac58530a9b1a14c5e8c48531f251c14cbf2450531f811814c384440530c751fe4c2a8415912fc98b428df2618c21e9893e4c21b47793087515e4c2ed467930e1111e4c21747b931f0d052a4b72610ba0bb49ae4c25c44b93167b1ce4c7fec53930dad18e4c23f443930cfd1f64c34d45d931edd1b64ccc044d931f7b1d64c23ec55930cab1964c5aac45930e3b1e64c2aec59930c471a64c2e1c499308751c64c2ed4519317a31864c3844419308c91fa4ca50414a92f4986888dd26164a083893a4c5e6c76931f9b15a4c7cac66930cab11a4c7fec7a931f7b16a4ccc0419f9354986008952610da394986948a5261aae3149868888526164a3e498fec8b9262f363649862d899263e563a4985d58a9262cf632498ffd8892613763c4986d68b12611fa3449869a821d248930c011c24c21b450932d891824c261c40930b871fc4c7cac5f1316ab1bc4c7fec4f1308fb1dc4c33f45713330119c4c34a4471317671ec4cafc41aad2d8998c48d62611ce258986ab8e626551229898f9589a2263133f0910c4c9a247d131f2b1744c7a6c6d13179b1ce049a263ff63a8995e8833f2551309711944c5bac4513177b1e44c3424591333011a44c20a449130dcd1c44c33f451130dad1844c281c411309ab06bd4fc2618022f0984368dc261a5227098bb38f02276130c011584c21b466131fff1184c21247a131ec91684c9f846a131edd1284c24f472130e3d1484cd1c462130e291084c24a47c130d291704c7d1c6c1317671304c355c741316d71504c2f5c641336f11104cafc4781324091604c7cac6813179b14e04902612e238098f6d8a0262cf630098bd1880262e4a3ff185ec8bfc63f3637f1865589fc63dd63bf19aa08342257e3097119f8c261c47e30d871ef8c7e1c5be31f2b1af8c32ac4be30bab1cf8c59ec53e31f9b18f8c37ac43e30bd91f78c34245de3176510884dbc612e226f18be68ebc6155a2af186168cbc6195a22f184968f3c6186e2cf18bd18d3c6130e24f186c38e3c63f0e) (ReplayFast.packedGroup 6 0x3db586008b6d6197635b5855d896d63e5639b586558a6d6113631b58455886d613323eb5869087e025d6b1f811b5ac3844159126b58b9a8ab92756b0971155ac2ffc656b34d5115ac3114796b0a45165ac5f1c696b0be7125ac21bc716b2749145acd264616b3c99105acd5a47e6b1685179ac90d46e6b3135139ac8184766b2dd5159ac3004666b0cfd119ac7fec7a6b0c07169ac7cac6a6b16ab129ac5cac726b0a9b149acbae43d3131358600884d610da3e359bf28b8d618323635867e898d63ff63a358f958a8d62e5632358535888d62ef63c358fc08b0d67dca34358fd482fb2486b0c011c1ac8f54506b37e5181accb54406b0cfd1feac7fec5fab0c071beac7cac4fab16ab1deac5cac57ab0a9b19eac81543f0123d590308f7566daa2dd599808d7562ef625d58fbd8e7563e5629d586558c7563ff621d58b358fb5611fa2ed5869a89e626dab0cfd136ac2a6475ab0c07156ac5aac153532d5998088b562ef63cd58f958b3563db626b09a6ac300449ab086d1c6ac2ffc51ab2cb9186ac2bfc41ab08671faac319c5eab17971baac7e5c4eab1faf1daac2afc56ab16bf19aac35fc46ab2c451eaaccb945aab37e51aaaca2544aab32951caac9a5452ab1f8118aacfa5442ab3ee51f2ac2fb45cab1fa91b2ac2a544cab16851d2ac25c454ab3f95192ace15444ab0d091e2acc44458ab097b1a2ac5aac48ab0a9b102a4e1562dd628558f958c156113620558630826627f2b097117cac21b46f2b0e1d13cacf654772b0d0915cac5bac672b1f2b11cac59ec6ad13d9598888b6561bc235958f3d89656136a39958655822ea532b0deb18cac2eac432b1f870bd14fa5612e22e9585358da56708a166a934ac25c4752b172b154acb2541555329584b888a562ef63c95847d8b2563e5634958b55892562cf6389584f58a442512b0c01184ac25c4412b086d1f8ac37345e2b0d091b8ac5bac4e2b1eeb1d8ac27ac562b0deb198ac7cac462b0cab1e8ac5aac5a2b0bab1a8ac226c4a2b167b1c8ac59ac522b0e3b188ac5c1c422b0c471f0ac2aac5c2b08fb1b0ac7e1c4c2b3ee51d0ac7e04542b17a3190ac2fb4442b28691e0acaf94582b0a3d1a0ac30f4482b1f8d1c0ac7c44502b0a55180ac31d4402b0b111ff2c37645fcb0ce9196c4df96180227e58b508ef963e420c7495f2c300467cb086d11f2c24047bcb3ee516f2c2fb46bcb1fa912f2c318443c939e584b28a7961a4a31e5865c831e243cb168504cc4fb9610da2ee58f888db962dd226e5852e8eb9616220c749572c7cd41b8132e59e3c88b9618023ce584368b39612ba34e59fc2893963d1a38e590d28a396105230e586e68839662223f658b3d8bd963cf6376584bd89d963e563b6586558ad962d5633658b9588d962ef63d6584c38b596108e35658bf58959610763965845d8a5962ff6316584758859615363e658b428b99664ca3665858e899966c8a3a65864c8a99665721f809932c300444cb086d1e32c2fb458cb0bdd1a32c2e7448cb179d1c32ca3e450cb0c751832c259440cb31a51fd2c7e045f4b32b91bd2c5c844f4b25a51dd2c7ef453492ba585ff8ce963d6623a584398f6963e962da586cc8d69614fa1ed892d2c25c4734b1e890fd84a6962d2a09b498d2c37846e0921a584b88fa961a122ea58b758da963dd626a584f58ea961bd62aa58f958ca96195622a58b558f29617562ca58bb58d296113624a58b358e2962f7628a586238c296155620a586dd8fc9611f62f258fc38dc962d0a272586008ec9610da2b2585ff8cc96185223258bd18f4961bbe2d258bba8d4963cc625259e128e4963f02292597128c49617da2125858e8f89618c20c989712c21b46c4b1f111312c2e74744b179d1512c5b8c644b0c751112c5c9416213c2586008b0963ce2342584368909617fe382585e08a09665723025864c880962e523fc5858e8bf1617da37c585ce89f162f3a3bc586ee8af162dc633c5863a88f163dfe3dc586928b7162e4a35c58bf0897162e4239c58be78a716121e31c58b4688716120a3ec5871c8bb161c7e36c5867b89b163f063ac58fd88ab1614a232c59ba288b1667023cc586d08b3162e2a34c58b70893164a8a38c585a08a3163d9230c584e4883162d263f4585788bd161c261ed29ba2c5c8c4e8b0a131da2c2c4c568b0e1319a2c5c4c468b0acb1ea2c7f2c5a8b08231aa2c380c154525458b8a8e5162dc2294585a08c516192221458f498f9161a260d529722c7f442d61364586008991610da3a45858e8a9161c3a3245868e8891619323c458ba0826d2588b09711a22c32ec488b0abb1c22c7cac508b0cab1822c59ec408b1eeb14884fe1618022f8584b88de1677f2278584808ee16660a2b859ac28ce161a1223858b758f6163e562d858b3d8a1a26b0b086d12c2c20a4730b0dcd14c2cc444630b0de110c2ca6047d0b167b1742c79ec6d0b097b1342c7cac750b0cab1542c5aac650b09871142c211c790b17eb1642c22ec690b0a9b1242cdc14710b09651442ca3e4610b0b9d1042c2fb47e0b0e1d1782c347413693705860089c164d723b058fc48ac163e820c989982c3004460b09711e82c21b45a0b1f111a82c7b944a0b0d651c82c2394520b0bad1882ca604420b167b1f02c79ec5c0b1f2b1b02c32ac4c0b0a6b1d02c5bac540b1e9b1902c5e6c440b17eb1e02c22ec580b0d091a02c3734480b0de11c02c7e24500b1ec11802c26d4400b0e1d1ffcc2fb45ff3179d1bfcc31d44ff3344105884efe618022bf984b88cfe661f223f986848f7e610522df998888d7e6530225f98b3d8e7e612f629f98f958c7e62d5621f98b958fbe611d62ef9854d8dbe63f0226f9995c8ebe62d0a2af986008cbe610da22f9864c8f3e6163a2cf985f68d3e62f3a24f9863a8e3e62e420a70947cc5b8c2f4530f98600883e610da3f798b758bde63dd6377984f589de61bd63b798f958ade6195633798b5588de617563d79844d8b5e62cf635798623895e615563979847d8a5e63f0e317985d6885e63f023e798bb28b9e63dca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b3d84a98ccf61ba6233d86498f4f615e22d3d9d168d4f61c02253d86af8e4f67bba293d84878c4f61a22213d8b748b4327c7b0801171ec79c46c7b1fad131ec2ffc747b3fed151ecb774647b0d5d111ec7d74787b166d161ec262c687b0b8b121ec7e2c707b0e13141ec5c4c607b0a93101ec254c7fbb0dd317eec324c6fbb0af113eece8b477bb0e0115eec357c67bb2ced11eec243c7bbb081113ce4b77617fe35dd86af897767cba39dd8be78a7763f0631dd9a468877659ba3edd84878bb761a2236dd856489b7618363add870d8ab76195632dd84d588b7613363cdd842d8ae3259bb08011a6ec79c449bb275d1c6ec265451bb239d186ecac7441bb08111faec5c4c5ebb0e011baec2d4c5b59275d84008ed763ce22b5d97d68cd7615e2235d94ae8f5762e262d5d85a98d5764f3a255d9d168e57610220e0094aec7eb462bb0b8b10aec7b2c7b593e5d84008b9763f5a365d85ff89976411a3a5d8bf08a9761a22325d848788976473a3c5d93ce8b1762e26345d8589891762fe6385d85c58a1763d96305d8b36881766c3a3f9d858a8be761c02379d86ca85b524f3b0bff1dcec26cc573b0a7319cec332c7819239d8f388f6763f5a2d9d8b918d67617fe259d8fff8e67618da299d84ca8c6761706219d958e8fa762e262e9d85a98da761ba6269d84d98ea7614e62a9d8ba58ca763f96229d84958f27648ea2c9d86488d27615e2249d86cc8e2761b7a289d86448c2761112209d8b6c8fc7619b22f1d863e8dc76134a271d85518ec761c061662958ec5c8c663b17ff118ec5fcc7a3b1f0b168ec252c6a3b1ecb128ec5b54723b0d9d148ec308c623b0823108ec31f47c3b0de3170ec23d452e9361d8600898763f5a3a1d84208a8762e2a321d8fc0888762daa3c1d84558b076132a341d8655890762cda381d8bad8a0761a06301d8602880762d0608229ff6c2ffc5fdb29ad1bf6c357c4fdb3aed1df6cc7b42f9d2bed84008cfb63f5a23ed85898f7b615662ded85c58d7b61c0225ed840c8e7b61952166c94f6c380c144531ed85ff887b62fd23eed90468bbb62fc236ed868889bb64b9a090e9d76c2ffc55db1f831976cd23445db34ed1e76c243c59db0d3915464d3b6100224ed86008e3b63ce228ed8b918c3b63cd220ed86e28fdb612d22f6d87008ddb61082276d8fc08edb62e562b6d84558cdb61556236d8f958f5b619562d6d8b558d5b62cf6256d860d8e5b6170e296d86d68c5b61592216d8b668f9b62fc22e6d8bd18d9b63cc6266d97d68e9b615e22a6d85708c9b616a2226d9d168f1b612a62c6d86a98d1b61c26246d86898e1b61796286d95d28c1b63fa6206d85518feb6158a168897d6c7eb46f5b1ed313d6c374c775b0e1315d6c5c4c675b0acb11d6c2e2c7b5b3a8d04114b6b61ba635ad9d1682bc24b5b0cab1cd6c361c2f4529ad84008c6b63ce221ad8fd68fab617fe2ead8bff8dab615ba26ad86ae8eab63eba2aad8b368cab6131622ad86c58f2b617162cad8fc58d2b61c2624ad86898e2b62e2628ad85498c2b612a620ad8b798fcb63e662f2d8b858dcb63d16272d86e98ecb619262b2d85788ccb6505a232d8be78f4b63f062d2d9d168d4b61c02252d86108e4b61b2a292d8fe08c4b6161a212d86488f8b611122e2d84168d8b613c6262d8be287992745b0c011516c2104645b0ae11116c7e04785b0c911616c22ac685b17e11216c32ac705b0c1b05644a0b61af2302d8bb4880b611d23fcd8408897325f9b1e711be6c7eb44f9b09c91de6cce34579b0af119e6c3574479b1f5d1ee6c374c5b9b166d1ae6c5c4c171525cd84008e7363ce229cd8fd68c7362e4621cd97268fb361aba2ecd8fae8db362cda26cd84c58eb361b162acd85c58cb361c2622cd86898f3362e262ccd84a98d3362de624cd87058e3363e6628cd8b858c3361ba620cd8fe58fd362d222f4d86488dd3611d2274d85788ed3611aa2b4d8baa8cd361912234d84448f5362e122d4d86108d5361bea254d85618e5361c06294d86e18c536161a214d85518f9362ec61e649726c2ffc6c9b2a4d1326c5c4c749b2475067b4a9361002324d85898893611663c4d8bf98b1361716344d90268913611d2384d87008a136132a304d8b8a85b52409b1fad1fc6c36545f1b0d691bc6c5b544f1b0b150b364ee363e563b5095c6c5e641871338d8f3888e363f5a3d8d84e48b6362cca358d8578896363da6398d86e98a6361c26318d8b898863615963e8d85c58ba361846368d851189a3617063a8d8681859b2551b2f491946c3444451b085b1e46c2b24591b09ab070d4d2361426248d9ba28e2361c26288d84f18c23615960c229046c2b247e1b2d0d1786c306c6e1b0a1b1386c32ac761b16ab1586c361c661b1f5b1186c5e8c7a1b094306024b4361592350d9eba894361c36390d84d587aea521b16891886c7b8419ed210d84368f83614aa2e0d842e8d8362f3a22749306c7e8419313a0d953a8226a541b08711906cc7d414e1220d856e87fa2781b24751606c3664681b0cd91206c5b64701b0825053e4a0361802300d84368803617da3ff58bbd8bfd615f637f594c089fd63e563bf585d58afd6149a33f5872688fd611363df584fd8b7d61b5635f5869e8cf524beb0c011cfac5cac53eb0c610fc04c7d6180221f58fa08fbd62f622ef58fc08dbd6175a26f591ba85caa75eb0987157ac211c51f132f585d688bd614e23cf584bd8b3d62d5608ea9a7ac31d449eb37751c7ac7e3451eb0b31187ac2eb441eb0ac91fbac59ec5eeb1f2b040d4ddd67aea2775852a8edd61b622b75851d8cdd6175a23758f95859ea7aeb0c7516bac2b246aeb0a5512bac286c72eb16ab049d4a5d61c1a31758551885d6105a3e758be58b9d61a261e8a9b3ac79e43d8926758b3d8e9d618862a758f958c9d6130e17a2913ac2eb478eb0d23163ac25ec68eb16ab0543491d63ce2387585a98a1d61ba62074983ac7b8415e1207585788fed63dc20c9097dac20046f6b1e7113dac7ac4776b16b115dac2544676b0d5111dac5f445101) (ReplayFast.packedGroup 6 0x32338f95888ce113616989e19c200458670c011a19c7eb448672d231c19c9a5450671f811819c210440673f531fe9cf84c5fa726d31be9c35744fa71f5d1de9c59b457a70d8b19e9c2e2c47a71f8b1ee9c344c5ba717131ae9c2a4c4ba70d931ce9c324c53a70e0118e9c365443a708111f69c38845da708311b69cbf347bb926d384008eb4e3ce22ad39fc98cb4e1c0222d386ca8f34e10222cd39c698d34e3d9224d386b88b54a71a71fad1469cbf3461a7239d1069c8e4c7bb93f5385ff8bd4e4e26090e9ba9c21b44ea7095d1da9ccc4c56a716e919a9c318446a70d391ea9cd0d413312d5384008d54e7f26255387008e54e1b2a295384188c54e3fc2215387108f94e13262e5386c98d94e172626538bc98e94e1c262a5386898c94e2e26225384498f14e12a62c5386f98d14e1b1624539ac98e14e111628538b488c14e2daa20538fe68bc027f27172317c9c284c6f270b1313c9cd23477270e1315c9c5c4c6727098318d148e4e2e263d938bf98b64e1716378c9ac9c79c44b2717231cc9c7ffc53270c5318c9c2d4c43271ef31f49c7f2c5d2716911b49c32444d270aa31d49c278455270de31949c380c452708c51e49c288c59271e651a49c2b2c492709cb1c49c252451270e131849c224c41270b0b1f89c262c5e271ff31b89cbc042da9271385ff8ec4e1abe2b13869c8ead26627095d1189c31847a270d390f4c4b44e12e23513844d8944e153639138f958a44e2d5631138b758844e12f629109f09c20045c271e711b09c7eb44c2717231d09c7ffc542728631909c7b2444270d711e09c7f1458270c111a09cbb8c48270d5d1c09c7d745027166d1809c262c40270d8b1ff1c2e2c5fc71f8b1bf1c384c4fc70d131df1c5c4c57c70a9319f1c7e4c47c709531ef1c5bcc5bc70a331af1c7f2c4bc70c931cf1c324453c70e0118f1c278443c70c211f71cb18c1a912ee384008db8e3f5a26e38fff8eb8e5ac62ae387008cb8e142622e384898f38e19262ce39a468d38e1c2624e386898e38e152628e38fc18c38e170620e38fc98fd8e12a62f6386598dd8e3e6627638fc58ed8e19222b6384748cd8e2cda236384f08f58e1152081896b1c20046ac7172312b1c7ffc72c71e6914b1c29a462c70c2110b1ca9347cc717131731c314c6cc70b531331c38cc74c71ef31531c7f2c64c70c911131c352478c709e11631c7f3468c70aa31231c378c70c708c50f324a18e1002306397e68818e71463fa39dd18be8e691a37a3995189e8e1ad20e009dd1c20045747172319d1c7e0c474709831ed1cda8c5b470e011ad1c284c4b470b131cd1c384c5347171318d1c2b2c43471fcb1f51c2a8c5d470de314f64da8e17fe26a385348ea8e1022364c9551c7cac113532a3840088a8e17fe3ca39a468b28e52ba34a387008928e2e263d229c51c200451471fad1851c2ffc41470d5d1f91c7d745e47166d1b91c2e2c4e471f8b1d91c5c4c56470a931991c324c46470e011e91c204474992d2384008d48e3ce225238fd68e48e2e46292385ff8c48e1092212397e68f88e51fa2e2384e88d88e1a62262385d88e88e2f9e2a238fc18c88e4286222384ae8f08e15ba2c2386ae8d08e3eba24238b368e08e1316282386c58c08e171620238bc58ff0e3f162fc387098df0e1a2627c38b898ef0e11262bc385498cf0e2fa623c38b798f70e15962dc38f998d70e3ee625c38b858e70e3d1629c386e98c70e3f9621c384b98fb0e19262ec385788db0e6a8626c386348eb0e7e862ac386e28cb0e3cd222c38fbc8f30e1c022cc38b9c8d30e15c224c385a88e30e168a28c38b448c30e3cca20c38f6688d427e870bff17a1c5ffc6e87090f13a1c7da476870d3915a1c365466871e9911a1c2c347a873a0d16a1c798c10593543867c8950e11f2394384d28a50e2e7231438b8187f0a42871e711f21c5c8c5c870bff1b21cd2344c873afd1d21ca80c5487090f1921cd20c44870cf91e21c23e458870ca51a21c2694488717c51c21c308c50870acb1821c5b2c408709cb1fc1c384c5f070d131bc1c224c4f071ed31dc1c59cc57070bcb19c1c7f4c47070d331ec1c2dcc5b07090b1ac1c38ac4b0716b31cc1c2bc45307173918c1c2a8c4307220d1f41c5d445d0717031b41c7b344d0716631d41c37d4550709b91941c5a2445070a591e41c5c5459070b150f544d20e1002248386008e20e10da288386348c20e620620838f4e8fc0e16d22f0387008dc0e1a72270384208ec0e3f022b038b958cc0e1b5623038f958f40e17562d03844d8d40e15f62503864c8e40e3d322903858e82fb262070bff1081ca5747c0717131701c394c6c073a4d1301c200474071fc105084a80e1002320386008880e3ce23c038b918b00e1b8a3403867c8900e3cd2380384b48a00e1c02300397d68800e52ba3ffd84208bff615e237fd8b8989ff63f023bfd85708aff616a233fd841988ff63f963dfd8b958b7f6155635fd8f95897f62d5639fd8b3d8a7f6170e31fd86d6887f62d9a3efd8b448bbf62f4636fd866289bf63cc60aa29d7ec5c8c55fb1773197ec7dcc45fb0e131e7ec344c59fb0acb1a7ec5f2c49fb0c231c7ec278c454128fd85ff8c3f67c7a20fd86348fdf6797a2f7d86af8ddf67d7a277d84878edf646fa2b7d85c18cdf6691a2cdc91bec7eb47afb086d16bec2ffc6afb307d12bec9e7472fb171314bec5fcc62fb0d0b10bec2e2c7cfb295d173ec59b46cfb1f83133ec5fb474fb0d03153ec2c5464fb17cf113ec5b5478fb09e9163ec203468fb0bed123ec2bd470fb177b143ec5b347719307d8400881f618023fbd8bf08bef6102237bd856489ef618363bbd848d8aef6195633bd85d588ef611563dbd86c38b6f61c8e35bd8fc0896f6108239bd8bd18a6f61c0231bd9a46886f62d0616e29f5ec21b45d7b0d111b5ec2b244d7b2d0d1d5ec386c557b0a5d195ec26ac457b1ebb063a4f2f610022cbd8f388d2f63f5a24bd85ff8e2f61aba28bd8fae8c2f62cda20bd84c58fcf617162f3d8fc58dcf61c26273d8b898ecf61526)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e61176dc2584192136db860089b6e12e23adb84368ab6e7b3632db9eb588b6e142a3cdb870a8b36e102e34db86178936e1c5e38db8b778a36e3dde30db848f8836e2e9e3f5b84478bd6e60b6375b98ad89d6e3e563b5b8b758ad6e1a12335b988888d6e2d8a3d5b85bd8b56e43d6355b85d58956e17ee395b8bed8a56e1c4a1fe498adc25c442b717231f2dc59ec5cb71ffb1b2dcc4444cb70dad1d2dc2bf454b70d09192dc5b3444b716bd1e2dc37ac58b716631a2dc2eac48b70aa31c2dc7e1c50b71e630bd14c16e3ce2205b84248fe6e49d62f9b85788de6e1c36279b9c758ee6e13562b9b8bf08ce6e3d76239b8bda85dba7b371e7116cdc25c46b37172312cdc226c73370a9b14cdc97cc63371f2b10cdc5aac7d3708cd174dc5b346d370dcd134dc5bac7537081b154dc261c65370ddb114dc301c79370afd164dc5af469371663124dca46c7137271b144dcd46c61370845104dc92047e370877178dc25646e3716e104d449c6e3ce23b1b8b918ac6e3e9a331b8bb888c6e3dea3d1b857a8b46e2e2a08d09a8dc5c8c4a370aa31c8dc798c7c35291b84b88c46e188a211b852287f927c370971170dc5e8c6c370a57130dc7f3c743724eb06844a86e12e2321b84368886e3ffe3c1b845e8b06e1346341b86d18906e174e381b8fd38a06e172e301b86d78806e3e7e3feb8f4f8bfae179e37eb85be89fae18523beb8ffd8afae140e33eb8f9588fae13563deb8b758b7ae103635eb86bd897ae49d629109cf5ca12c53d7247518f5c7f0411d121eb8f388fbae16122eeb85688dbae622226eb86e68ebae15e22aeb8f3d8cbae182222eb86558f3ae19222ceb8bf58d3ae19c21f889275ca3ac3ce138eb93b5879c251d708491875c34c441d709251fb5c2b245ed70af11bb5c5f844ed716911db5c324456d708d519b5c322446d7170906fa4f5ae12e22d6b8fff8d5ae1672256b94e58e5ae5056296b93358c5ae40d6216b86048f9ae6cd60a169735c338c2f45366b965c8245a4cd709711d35c7ffc54d70e091935c389c44d72cb906934f1ae17da2c6b8bd18d1ae1a4a246b84a185b8a70d71ee11435c7d8c60d71fcd0578481ae12e23fab84368beae3ffe37ab935589eae119a3bab864f8aeae3d9e33ab861488eae1b5a3dab8b3d8b6ae1af635ab8f95896ae135639ab8b958a6ae2ef631ab8503886ae4b963eab857e8baae3d3236ab8bde8e0aa4d573cab1a654eaae18222aab87008caae1b2a22ab8418838827957086d1655c7ffc69570c291255cacac71571fa11455c7a6461571ee91055c37a47e571f4f1795c353c6e570d0f1395cca54765717a905f64acae1802332b84b888cae7c563d2b86228b4ae148a352b8b87894ae3fca392b85d48a4ae3db6312b8fc0884ae3e56172a9f15c30045c57086d1b15c7ffc4c57264b1d15ce32c545725cb1915c7e0444570d0f1e15c323c58571e991a15c7ea4485732951c15c27a417d9282b86008c0ae3ffe202b8b518ff2e3d462fcb8f338df2e14ae27cb85cf8ef2e149e2bcb8fe78cf2e4d2a23cb92e58f72e13322dcb8f4c8d72e17522cf292e5c300473971fa114fa4a72e12e231cb85f88872e2fe23ecb84248bb2e180236cb95a589b2e69963acb93258ab2e719632cb8fc088b2e18c23ccb8f4c8b32e18d220ca9a65c266449970c6110a54e32e180228cb93258c32e17521f809065c343c7e970ac717a5c2c3c6e97098f13a5c33a47697284b0f7b4ad2e1782334b8fd088d2e11d23d4b8f4c8b52e15d2354b8f748952e13ee394b8f638a52e129e314b8b678a12a42970c011f25c26645c971fa11b25c7e044c97172b1d25c7cac54971ffb067e4c92e1002224b8f388f12e1b222c4b85c88d12e2f22244b86868e12e1aaa09f49425c200460971e711025c21b47f17172317c5c5ffc6f170af113c5c2c2477173ddd15c5c380467170e3111c5c21047b17171516c5c2b846b170b5112c5c324473171e9114c5c2d0463170df510c5c5f847d170a751745c5d546d1717291345c5b3475171ecd1545c2c3465170aa31145c5f3479171e631645c82cc69173d0b1245ca82c71171eed1445c27b461171e671045c295c7e171e7f1785c304c6e1725f31385c30a476170b391585c266466170dad1185c7e8445e53d0b84368b42e2ffe350b85768942e2dda390b865e8a42e3f4e310b85cb8842e18fe3e0b84af8b82e10ea360b86098982e16723a0b9eda8db5254170c011905c21b444171fff1e05c85cc581738f31a05c304c481725f31c05c8fcc501731f31805c285440170e151ff9c309c5fe708171bf9c38bc4fe70d6f1df9c5dbc57e71eef19f9cb1142f6923f386008f7ce10da2df384948d7ce16720a9892f9c2a6c73e716ab14f9c25ec6ad131f38fff887ce4de63ef39e798bbce1a5e36f3997985cba4de71fff1d79c327c55e70a5f1979c2ce4756922f391ba897d279e70c291a794b3ce3dd21f809a79c36b449e72a750b3d4e3ce180228f384b88c3ce2ffe20f384d38fdce3d2e2f738b9b8ddce135e277386f78edce167e2b7386848cdce167223738b758f5ce13d62d738f958d5ce2d562573844d8e5ce1556297384cc8c5ce7d6a0a9890b9c25c47ce717ff1739c2fc46ce717f11339cfecc74e717371539c37bc64e709cf1139c2f2478e70d311639c2ce468e709251239ce8b470e70ac91439c7e8460e7081b1039caa8c13313fb386008bece3e2237b3860989ece2f923bb386d68aece2cf633b38f3d88ece12f63db38f958b6ce195635b38b55896ce2e5639b3840d8a6ce18d631b3845d886ce15363eb385f08bace696636b39d5989ace49661f809d59c30045567086d1959c7ffc45670c151e59c385459670cb506b74d2ce16723a209259c24c471670ac91459c2d9461671fa104cc482ce12e23f3385ff8bcce2ffe37338b7f89cce18ce3b338fcb8acce2d6e3333843788cce183e3d338b5f8b4ce16fe3533853f894ce2f9e393386148a4ce532a31338684884ce1a623e3384928b8ce159236339d16898ce10363a338fd08a8ce3dd2) (ReplayFast.packedGroup 6 0x234716abc30446aaf0c9112abc352472af16e114abc20c41c01315784b88855e16723e579e2b8b95e68ae365786048995e172e3a57852b8a95e492e0916992bc5a5444af0be1065a4f15e18022c579c5d821b268af0801122bc300470af3297142bc2f3c60af1fcf102bc5d3c7f2f0d4f17cbc343c6f2f264b13cbc972c772f08cf15cbc30b4672f092d11cbc2b3c7b2f3a0d16cbc26646b2f1e9912cbc2ea4732f0c6914cbc7e04632f1fb710cbc2f047d2f2d4b174bc2ba46d2f0e01134bc27dc752f16e1154bc304419213297944b88a5e1c5e3c978ff78b25e123e34978bb78925e125a38979d258c9d2512f2717184bca45c412f170f1f8bca46c5e2f1edb1b8bcb45c1bb5271784368ec5e117a2b178fc78cc5e15fa23178ffd8f45e180e2d178f958d45e2d5625178b958e45e153638a6948bcb85c622f0a9b108bc5aac7c2f0c07067e4b85e1002361786008985e75ce3a1793258a85e4b9632179c538885e3d323c178f478b05e18d234178f748905e19d2381790658a05e3f0230178f7b8805e10823fe786088bf9e1c0237e78418835224fcf09711df3c21b457cf0bfd19f3c200c47cf0a4f1ef3c5d7c5bcf38a71af3c34b44bcf172b1cf3c2aac53cf1f2b18f3c5aac43cf0e5b1f73c27ac5dcf0d091b73c5b144dcf0ad10b3c4eb9e3f1a2ae786168cb9e2ebe22e784368f39e6b022ce794c08d39e2f7a24e785f68e39e13d228e78f4c8c39e4c9625ca9073c2ffc7ecf17ff17b3c5a5c6ecf179713b3cc92c76cf0b1715b3c30a466cf0c1311b3c809c7acf0c2d070b4b59e6cce356785ff8959e3ffe396790b38a59e133e31678b3a8357a42cf1fff1f33c25d45ccf0d75058f4d99e17fe26678bff8e99e3ffe2a67853f8c99e153e22678f3a8597a78cf086d1633c2ffc68cf17ff1233c7ffc70cf20271433c31fc60cf0a7f1033c79fc7f4f09a717d3c5a5c6f4f1e9713d3c5cdc774f1eaf15d3c26bc674f0def11d3c34fc7b4f0b3f16d3c2a7c6b4f0b8f12d3c273c734f0b3914d3ccc9c634f08b110d3ca29c7d4f38a71753c22ac6d4f0aab1353c36ac754f2a011553c32ac654f16ab1153c2eac794f17bd1653c311c694f0b871253c2bec78d538a792e58d89a514f089b1853c5a6c414f1f2b1f93c26ac5e4f172b1b93cb41c4e4f0ceb1d93c972c564f0ad10fd84cc9e4c4e23278f958f49e2e562d2796838d49e4b96252785688e49e6c4e29278b4d8c49e1356212786758f89e18f62e2784a6859c26c4f3dcb06004989e2ed63a27844d8a89e10f6322784a68889e4c963c2786008b09e4b9634278b388909e14e2382784cc8a09e2d8230278b9887e02404f1e711fe3c2ffc5f8f1fff1be3cae1c4f8f26871de3c5bfc578f0c6719e3c7e5c478f16b71ee3c7ebc5b8f086f1ae3c307c4b8f0abf1ce3c5afc538f0b7f18e3c267c438f17cf1f63c213c5d8f37871b63c38fc4d8f3d471d63ce51c558f0ce51963c34e4458f090f1e63c33dc598f21eb1a63cb41c498f1f2b1c63c59ec518f0dad1863c5b34418f23471fa3c35c45e8f0c111ba3c5a444e8f0c911da3c2354568f16e119a3c23441be923479cf5820027a8f089b16a3cb44c6a8f1f2b12a3c206c49d5394786008a51e6796314784008851e18023e478f388b91e17fe364784248991e124a3a4786988a91e49d6324785788891e56963c47860d8b11e71d634479d168911e1956384787008a11e115630478fbd8811e10223f878fc08be1e6ea6090e9bc3c7e344f0f357b1dc3c8c2c17592b8784008ce1e3ce2238784c88f61e1b222d878bc88d61e1a8e258786b38e61e2dce29878bf38c61e649621878f7a8fa1e162e2e878b668da1e6616357a9343c79c4750f17231543ca86c650f2c871143cf41c790f0b4d138d4b21e12e234878fff8921e188a388785228a21e2f8e30878b6b8821e1a5e3f07859c8bc1e3fca37079b6d89c1e2fb63b0786578ac1e175633078fc688c1e16f60bac9e83c2ce4720d2d0784b88d41e2dd62507840d8e86a720f1e711483c5c8c620f17ff1083c7ffc7c0f34071703cd7ec6c0f0bc71303c2b5c740f092f1503c2dc4640f08a31103cdb6c780f09cd1603c2dd44635340784b88901e3ffe380784668a01e2d4e3007854b8801e1a6e3ffb8f778bfee193e37fb8f6789fee1b5a3bfb9b6d8afee2cf633fb8fef88fee3e563dfb9abd8b7ee2e5625ca9afdc7ffc4bf7397b1cfdc2e7c53f70e2718fdc285c43f70bd71f7dc35bc5df71f4f1b7dc323c4df734fb1d7dc7cac55f7089b197dc59ec45f70bad1e7dc7e3459f73d6b0f8f4d3ee3ffe24fb8b958e3ee2dd628fb840d8c3ee130e20fb92e58fdee49d62f7b92208ddee2d8a277b9abd8edee3e3e2b7b9eb58cdee1536237b8b558f5ee1bb62d7b935485e8a6af71f8d12bdc22c465e9397b86008a5ee10da317b9edd885ee3d023e7b84c08b9ee3cce367b84e3899ee4f763a7b8f958a9ee2ef6327b84c3889ee108e3c7b8bd18b1ee68d6347b85f6891ee2f7a387b857e8a1ee180e307b8503881ee2d563fbb84d58beee153637bb86bd8aeea4f77089b1dddc59ec57770bad19ddc7e3447773d6b0f934f6ee10da2dbb955d8d6ee13da25bb8bfe8e6ee3ffa29bb8fe78c6ee6db621bb849f8faee3f1a2ebb84588daee151a26bb85d68eaee46ea0bba955dc300465770971115dc21b47977393b165dc2fc46977233b125dcc2ec71770e29145dc24a46da930bb9b6d882ee56763f3b85678bcee3f1a373b859889cee175a3b3b91858cbd2567724eb199dce92c1035233b86008f4ee10da2d3b850a8d4ee1c2a253b982d85d3a72770c01149dc21b46277243b109dcdb6c7c773fdb171dc28546c770915131dc205c747708ef151dc5d3c6477315b111dc7e34787708b1161dc7cac68770bbb0646490ee1802383b84368a0ee1c52303b8bb3880ee5a2623f29fedc30045fb709711bedcd76c4fb71f911dedc214457b736db19edc5c5c47b71f8d1eedc2eb45bb73cf504384d76e5a2625db934a8e76e4b9629db9e558266263b7080110edc79c47db7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f11dcfc33c4663d2b9f9f4f8ce7e6dde239f85c58f67e2e262d9f8fe58d67e3e5e259f866f8c8ba733f1f4906844a67e4b961e9898cfc3534433f16af1c074fa7e793e2e9f86d78da7e3e7e331e934fc204413b13a9f8fd68aa7e16ba329f846e859b2453f2dcd0fe54f27e493e2c9f86378d27e137e331e924fc25c4713f336f144fc2ce4613f271f104fcd47c7e3f08cd178fc33346e3f349906d649c7e3ffe3b1f844f8ac7e125e331f991788c7e3f963d1f8b898b47e171636ee9a8fc847c4a3f291b1c8fc2f6c523f09ab188fc281c19f9211f93258f87e622e2e1f92e58d87e1332261f8f4c8e87e2e522a1f86348c87e701e221f8fc68f07e5bde2c1f9bf78d07e6dde241f84c58e07e2f16281f87098c07e1126201f86b98ffbe12e62fef8f9c85ae26fdf1e7113f7c5c8c77df1f8515f7c5ae467df36ef11f7c35cc7bdf0e1304c54b7be3ce235ef8b91897be5dde39ef8fc28a7be2ef231ef8b5c887be2ee63eef8709835ca5ddf26ef1b77cc5bc3f5926ef84008ebbe13162aef86c58cbbe171622ef8fc58f3be1c262cef86898d3be2e2624ef85498e3be1ae628ef8fb98c3be3f9620ef86498fdbe13722f6f867c8ddbe645e276f8fa88edbe2fbe2b6f85188380266df1fad11b7c2ffc7adf1faf16b7c2afc6adf322f12b7c7f2c72df171314b7c2e2c62df0d5d10b7c7d742cd93e6f8fd68b9be3eba366f9e47899be2cda3a6f84c58a9be1716326f8fc5889be1c263c6f8b898b1be1526346f8be9891be1766386f86e98a1be3f96306f8649892ba40df08011fd7c79c45f5f17231bd7c5ffc4f5f1fff1dd7c92bc575f1e6519d7c94bc475f1f451ed7c23145b5f0af11ad7c2a8c4b5f09cd1cd7c3044535f169118d7c3244435f17551f57c23545d5f16e11b57c21644d5f0e011d57c2344555f0cd91957c7b64455f16f51e57c3084595f0b631a57c2c3416e924af84008e2be3ce228af8b918c2be3f8a20af86528fcbe104a2f2f923a8dcbe15e2272f85518ecbe10222b2f8fac8ccbe3d9a232f8f708f4be1c022d2f872c8d4be1c8216889297c79c4725f17231497c7994625f1f451097c23147c5f0af11717c2a8c6c5f0c111317c258c745f0c911517c21643db1322f9c7e85c8a445f0bff1e17c2814585f0b051a17c7e94485f08651c17c3194505f0aa51817c3694405f17051fe7c24145f9f0d051be7c2f0c4f9f09c31de7cdfdc579f35cf19e7c219c479f17971ee7c2adc5c9d2dcf8b55827aa6b9f17ff12e7ce33c739f21cf1ba74a73e113631cf8f958261a439f0c131f67c2ce4569d2ecf84b88db3e2dd626cf84c38eb3e42022acf84bd8cb3e2d5622cf84758f33e14e22ccf8b388d33e1a6224cf856883422719f1fff1467cbd3c619f0d751067c289c7e9f0c171f274bd3e2ffe374f8f5389d3e2d2e3b4f859b8b93a569f2d4f19a7c5984469f0d471ea7c5d1c5c9d2d4f86148d53e489e254f84c88e53e1ace294f86738c53e2dce214f8bf38bf5a7c9f0dd71727cf23c501d364f84368993e714e3a4f84cc8a93e3d32324f86d58893e2f523c4f84f48b13e1756344f857d82fb2489f0c011c27c25c4509f268f1827c3604409f0b811fc7c7e445f1f08511bc7c2d9c4f1f0b971dc7c295c571f1ee719c7c2b9c471f31171ec7cd63c5b1f1ea114074d63e10da258f8fd88e63e1332298f8f4c8c63e2ed6218f8bd48fa3e13d22e8f8f958da3e2ef60bec9347cf15c751f220f1547cdc3c651f1fc71147c7b5c791f08011647c7eb4691f0d5d1247c7d74711f09a11447c3684611f166d1047c38047e1f1f8b1787c2a4c1925370f840089c3e3ce23b0f8fd68ac3e622e330f932588c3e7fee3d0f86ae8b43e3eba350f84d08943e1b42390f866a8a43e2cda310f84c58843e3f163e0f87098b83e1526360f84a98983e19263a0f87008a83e3cc2320f84b082a42441f2c0f1e07c7b5c501d2c0f93258d03e622e240f9ffb8a03a701f3d01067e4a03e1caa300f86ae8803e3eba2ef69ffbc7d5c5fef38a705ab4dfde17fe27f78bff8efde3ffe2bf7840a8cfde104e23f78ff38f7de13ae2df784b78d7de13de25f7840f8e7de169e29f78f878c7de1aea21f786098fbde16722fd6977bc7eb46def0bff137bc5ffc75ef1fff157bc59b465ef098b117bc362c79ef0b8b167bc5e2c69ef1f8b127bc384c71ef0d13147bc5c4c61ef0893107bc2a4c7eef169317bbc254c6eef175313bbc24cc76ef0bb315bbc382c66ef0a8b11bbc28ac7aef0cd316bbc28cc6aef1f3312bbc5c2c72ef0dd314bbc7f2c62ef0a0b10bbc324c7cef31db173bcb59c6cef20e7133bc9f5c74ef3537153bc5bfc64ef0c67113bc7e5c78ef16b7163bc7ebc68ef086f123bc307c70ef16bf143bc2dfc60ef0a7f103bc267c7f6f17cf17dbc213c6f6f0c2913dbc357c776f3f3715dbc8edc676f17e317ab48ede78ce3db784968b6de1a5a35b7953a896de3ce239b784b88a6de17fe31b785f5886de11363eb78f6d8bade714e36b7855589ade2d563ab784f58aade1a1232b7858488ade2d8a3cb785688b2de1b9a34b78578892de3fca38b78fc48a2de1c4a30b78670882de552e090e9f9bc20045e6f0bff1b9bc2f944e6f0d391d9bcf19c566f090f199bc33dc466f17cd1e9bc30b45a6f3d57071f4d4de167225378bff8e4de586e293785f18c4de18262137863f8f8de3cfe2e3784d38d8de3d2e26378b9b8e8de135e2a3786f78c8de167e223785c78f0de5eae09ce961bc5ffc686f2bd7121bc269c706f1e97141bc5cdc606f0def101bc2e3c7faf09cf17ebc992c6faf31171c5349f5e3ce23bd79e4385c8a57af097119ebc875c47af0e091eebc24245baf1fa71aebc799c4baf0b391cebc30a453af0d2718ebc925c404d21d786148fb5e12e22ed78fff8db5e404e26d786668eb5e2f9a2ad798ab8cb5e3d3e22d785cf8f35e142e2cd785eb8d35e1a5e24d786b78e35e3e9e28d786478c35e167220d7858f8fd5e125a2f57993a8dd5e3e562757844d8ed5e714e2b5785558cd5e2d56235785c385e8a7aaf) (ReplayFast.packedGroup 6 0x3d013890c5aaca2430a873090c21b482430bfd3f10c2c8c1bfd5e2184369b886117a0b7ca710c2ffc19ed762186829588672be4820b310c304413b1462184b89e886130e5a218fc39a8863e564a2185d59c8862cf6522186f595082c4430ae30bd15088612e27c218bc4970862f466c21859689102984316eb3a10c35eca8430d093210c37342f59442185309e086192a0834ac10c7cac3ff5682186558201a90431e713810c5c8ca04317e93010d5f0480430b853fe0c5e14bf831e6537e0c5bcc9f830e133be0c262c6ddd57c185ff99f063ffe47c1ba609ef063f8e5bc186139af061c5e4bc186b79cf062dde53c18f7798f063fde43c1860f9f706123e5dc1859c9b706701e4dc18f389d7062e4655c18f46997063f1a45c184779e7063ede59c19b779a7062e0649c184c59c706171651c18bc5987061c2641c18b899fb0611265ec186b99bb062de64ec185659db061ba656c18fe599b0612e646c18fe19eb0613065ac18fc19ab062ede4ac185519cb063e7252c18ba298b063cca42c18f5c9f3062ea25cc185789b30610924cc18fe289f82e9830c012a60c79c4c98309712260c5c8cf1830bff2c60d1a04d1831e812460c5984e18317612860c7d84c1830aa72060c7e9cfe830c672fa0c799cde830d0127a0c27c4ee830b392ba0cc45cce83424123a0c7a34f6831f8d2da0c7c9cd6830b2725a0c7d74e68336ef29a0cf23cc683170321a0c262cfa830b8b2ea0c7e2cda830e1326a0c5c4cea830a932aa0c5f4cca830bb322a0c35ccf28316f32ca0c352cd2830acb24a0c28ace2830dd328a0c26ccc2831fcb20a0c324cfc831fc32f20c260cdc831f832720c2a8cec8309c72b20c5d14cc833c7f2320c7994f48365812d20c5ca4d4831ecd2520c2a64e4830af12920c33a4c4831fc50663509062e467c41b340971062d9a6c418593931062e0674419f0b951062d56644184b59110611d678418f68961062ce268418438921063d4270418fae941066dde604185c69010613167f8185c597e063f166f81870993e062e267781854995e062fa6678185d991e062de67b8186a596e0615966b81851592e061ba673818fe594e06192663818fe190e06cb027d818ba29760615466d8186c1936061306758184e39560611621f26b2c0c5c8c8b030bff3cc0c7ffcb3031e6534c0c271493030d6338c0c2a8ca303166330c0c5af483030dbd3f40c2bf4bd0324af3740c7fec9d030cc73b40c7cacad03179b0fec59a06693217aca340c2ffcf5031fff2d40cb57cd50375012540c5bfce50308672940c21bcc5030abf2140c5afcf9030b7f2e40c267cd90373012640d3c04e9032d7f2a40c34e4c903090f2240c33dcf1030d452440562061a126881849887e0291030bff3840c377ca1030d5d3040cdbbc81033e6f3f80c262cbe031e653780c384c2de54f0184b89dc0617fe570185d699c062f5a470186e69ec061abe5b0186969ac06125a4b0194ca83422e60308012980c79c4c60317232180c2ffcfa031e8d2e80c7e34da030e3f2680d54041bbd7501859c8cffaaa030d5d3280c7d748a0336ef3c80cf23cb20317033480c262c92030d8b3880c2e2ca203178b3080c7e2c82030e133f00c344cbc0317133700c224c9c030a933b00c24ccac030d733300c5bcc8c030acb3d00c364cb4031f333500c374c94031fcb3900c25cca4030c933100c7f0c840309833e00c7e0cb8030aa33600c7ce4980317453a00c7994a803313f120f590065afe440185d69e0062f5a580186e69a0067ffe48018b559c00615565001854d980064b9640019b7f826627fff097117ffc27ac6fff0adb13ffc376c77ff0d0915ffc332448bd33ff860088ffe4b7e3dff988b8b7fe4c9635ff92e5897fe3d3239ff84cc8a7fe7c2e31ff8b55887fe11d63eff8b388bbfe64fe0a709b7fc30044dff09711d7fc25ac55ff08eb197fc59c445ff0d891ebf4f3fe18022cff86e68d3fe701e24ff948d8e3fe3db628ff84ed8c3fe1bb620ff961f8fdfe3e562f7f86558ddfe2d56277f8b958edfe3cd62b7f84758cdfe4b96237f8b388f5fe2d821ed096bfc30046aff167b12bfc25ec72ff1f2b14bfc5aac62ff172b10bfc23ac7cff0a9b173fc972c6cff1671133fc29c474ff1e99153fc266464ff16c1113fc32843f013c7f8f388b1fe3f5a347f8b91891fe17fe387f8fff8a1fe3cca307f84dc881fe483e3fbf85e28befe1b8a37bf8be289efe15e23bbf85cc8aefe154633bf8f8488efe2e123dbf8b318b6fe1cb235bf8ff6836f24b7f17231cdfc7a34537f1f8d18dfc8c7c437f273f1f5fc5c0c5d7f09031b5fc337c4d7f0aa31d5fcdbbc557f3117195fc992c457f098b1e5fc972c597f0e131a5fc7a64497f16f31c5fc82fc517f1e65185fc351412ed20bf8be28fcfe104a2f3f86678dcfe19d2080e939fc9f7c767f36ef159fc262c667f0e13119fc35cc7a7f16f3169fc2b2c6a7f1e65129fc7f0c727f2fdf149fc5ca4407d313f8f5c884fe3ea23e3f8ba88b8fe1c02363f8f54898fe15e23a3f84188a8fe1b2a323f8ff0888fe7cde3c3f8bb483882587f1edb1a1fc376c487f1f2b1c1fc5aac507f172b181fc2a6c7fbd203f988b8d32a7fbf25cb04cc4bf7e483e37df85bc85ae24fbf17231defc5ffc57bf1fff19efc2d1447bf17451eefc35145bbf36ef1aefc262c4bbf178b1cefc384c53bf089318efc7e4c43bf09531f6fc382c5dbf0a8b1b6fc2b2c4dbf0a0b1d6fc7f0c55bf38df196fc2a8c45bf09cd1e6fc260c59bf17271a6fc2dd449bf275f046f4e37e3ce228df8b918c37e3ffe20df85a68fd7e3e9a2f5f84538dd7e19be275f8f7a8ed7e791e2b5f857a8cd7e3ea2235f846a8f57e13c21e9096afc30046abf086d12afc2ffc44bd395f86008a57e10da315f85ff8857e134a3e5f8bd28b97e3d86365f86e18997e6f3e3a5f902f8a97e70be325f942f8897e1c523c5f84948b17e2d6e345f859c8db5248bf1ec50ff24e17e2dde331e942fcae7c60bf0aa7198f4817e178e3f9f856b8be7e185e2b9e9bcfc79c44f3f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c3184a9970c62ea66c318be9930c6176674318b79950c61c1664318545910c618e678318b85960c6119668318595920c61ba670318fe5940c6141660318649900c618027fd184b897f4687a26fd184c093f462ec277d18fb095f46164e67d18f9391f46445e7bd1846396f4640de6bd1866392f46d9a273d18f3294f464e9263d184e287f6287a30c013ee8c21b4bba35ed136e8c28549ba30e153ae8c7dbcaba3176f32e8c88bc8ba30a773ce8c81bcb3a30cfd34e8cec2493a31ffb38e8c91d4a3a31f2b30e8c5f8483a30cbb0fda5fb461672251eaf68ddb44dda372512768c363cfac176d1860095b4610da66d1871491b461252345ebd68c36b4b5a30b391a4c5ab463ce24ad18b919cb4617fe52d18fff98b46154642d184de9f346184a5cd1983a83562d9a31e712668c5c8ce9a30bff2a68c3294c9a308c52268c7d14f1a30aa32c68c2bc4d1a309832468c7f34e1a3167d0fb15434612e260d18496903462e4a7f51988897d463fb26f518688834229ea308013ba8c79c4aea3735133a8c2e648ea30e593da8c7b84b6a316e135a8c2bc496a3611107005cd46100253518f3898d462e46435185ff9f5463ffe5d51a4a89b54619224d5185ac9d54618225551840899546137a455184319e54615e2595187009a54616a21688a4a8c2004e2a31e7128a8c7b84c2a316e120a8ceaac15e17e518f389794612e26e519257939463cca76518fa29594615e2665184249194618227a5186849694619226a518568929461b9a34eab928c2ce4a4a331173128c300484a3086d3e28c992cb8a3203f3628c972c98a317a93a28c2ea4a8a31e993228c7e0488a30de93c28c2fb4b0a33a4b0bbd5a1461802485184b89c14617fe50518fff981461b02405185c09fe4610125f9186049be4614124f91850b9de46172e57918fcb99e4614ae47918f789ee4617e25b91859c9ae46622e4b91848b9ce4619fa53918ffd98e46100e439185039f6463e565d9186559b64613564d9185359d6462dd655918bcd9964614764591865d9e646160e599184c39a646108e4991858d9c64612b651918483986461af641918bd19fa46125a5e919ecc8d8e2dd2308012748c3004ed231e712b48c25c4cd2317232348c2ffcf5230ab92d48d3844d5231f912548c2144e52309472948c379cc5230c972148c7e5cf92341112e48c7a34d9231f8d2648c3934e92317172a48c345cc9230e572248cf23cf1230d052c48c5c0cd12336ef2448c262ce1230d8b2848c2e2cc123178b2048c7e2cfe230b392f88c384cde230d132788c5c4cee2308932b88c2a4cce2331172388c35ccf6230acb2d88c364cd6230dd32588c7f2ce62309732988c324cc623322f2188c7f0cfa2309832e88c7e0cda230aa32688c7ce4ea2317452a88c5ae4ca231eb92288c5ca4f2231f512c88c5d44d2230a992488c3804e2230af12888c31a4c2231fe119555044610e27e118475978462d566e11859c8f85a9c231fff3b08dd884ac234f613308dfe848c2350613d08c2ffcb4231fff3508d884494230c9f3908c267ca4230d2f38085884617fe4211b2089f046184e5c1187179b0463dde4c11860f9d046d2425411859c833f2c82309712208c2ffcf02350112c08c3824d02309092408c319ce0230b392450540465abe601186009004610da7fe185ff97f86a5c26fe1843793f862d7e77e18f7f95f86530267e1aa7091f863cda7be1a0f096f863e566be18b9592f862dd673e18b8d94f86130e63e192e590f8642027de18bd19778612f66de196bf937862d5675e1869c9578611d665e1854d91786150e79e18538967861a4669e1859192786148671e1864e947862d3261e1865082fa283c309713f70c5dacbdc3167b3770c221c9dc30bad3b70c348cadc308e33370c5e8c8dc30b873d70d1884b5c316ab3570c7d2495c30aab3970c972c14e152e1ae7098b86167242e196bf9f38679fe17acae70c25c4d9c308cd2670c5eb4e9c30b3916bf5538610da64e185f691386bec278e18f95963862dd668e184c392386420270e18bd19438612f660e18421903862d567f6185438348abec30e0737b0c221cf2414f6185ff9dd863ffe57618fc699d861c9a47618f7f9ed8612ce5b618bdb9ad863cde4b61868f9cd863f7e5361867f98d861bfe43618bcf9f58616725d6193259b586407e4d61988b9d5864b9655618f4c9958619fa456186009e58612e2596184369a5863ff6496184039c586180e51618f9598586195641618b559f9861ad65e618bbd9b986130e4e618f359d986117656618475999862f464661b6309e98617da5a618fd49a9862f7a4a61854e9c9863f0252618650989863f6242618f689f1863d125c6186e6826d2d8c30c012630c21b4e8c30c5d2a30c37a4c8c309e92230c7e04f0c316c12c30c7ec4d0c30cb12430c2cb4e0c31f251d7a541862d4660618f5190186fb420b9ebfd0c21b4bf430bff37d0c33b49f43432105bf5de86723e1fe4abd0c2eb4cf430d2d23d0c24b4b2417ba1860096e8612e26ba186e692e867b2a73a184da94e863f0263a18f4490e8665721670bed0c3004bb43097136d0c21b49b4317fd3ad0c799cab430dff32d0d84848b4322753cd0c221cb3430c8734d0c2a1c93431e8738d0c7caca3430cab30d0c5aac83430bab3f50c5bacbd431e6b3750c25ec9d430aeb3b50c5eb4ad430dcd3350d6a841a1146a184f59ea8612f62680ad50c7d24d54308712550c29c4e5431f410f6854a863ff662a1860390a86140e7ca19e80972863e566ca18b5593286135674a184b395286130e64a18543912861af678a1869196286175a68a1847185e8a91430cfd3850c25c4a14308073050c281c814367213f90c32acbe4309ab3790c336c9e430d7b3b90c7b14ae4317890bd659c863ff6472185039ec863e565b2184d59ac86130e4b2185ed9cc861af653218ff298c86c4420baca190c33fcfa43096d2e90d7884da4308072690c301cea430cab2a90c5aacca4309072290c2a1cf2430a830591564868c4217a2b490c301c9243) (ReplayFast.packedGroup 6 0xa233de4c7f2c645d5bc98fc687c7ad793330125e4c2ce4e7931fdd29e4c5decc7931f2b21e4c2fecfb931ffb2ee4c21f411f96dc9872685e7a9b9345c93ae4c30a4cb9155c9842087e02cb9316853aa4517262d0a49c8bce4c21b4b39317dd34e4c5b7417d949c999809c726167251c98bbd9872611f641c98f959fb262d565ec98f6d9bb262cf64ec984f59db26170e56c9b16499b26175a46c98bd69eb2684425ac9b11087f92d5931f2b0b7552b26154672c984c18308aa5931f2b0bbd58b262f9242c9841489102f9930c012e64c5f54d9931fd52664c3304e99308610fc055326645e0a22b264c33f489931ffb3c64c281cb1931f2b3464c26ac919309873864c35eca193312105d658326645e1e64a064c3004fe931f112fa4c7f64de930bd927a4c7c842e2177498bae95d2619ba166cb3a4c384c1425474984009ed2613165b4985c59ad263f164b4987099cd262e265349854998d2615a6434986499f5262d625d4987009b5262f824d4986e8891d2ea930c012aa4c2ce47bfd65498b68859c28a931f293ca4c59a41c0159498fd69a5261566494985c59c526753e51499eb1859b2c2931e7120a4c7b24fc9309c90578579263ce66e498479939262e721778bb24d7384ac930b391c075992617fe4649a6c49e92618ce5a498b5b9a92610de4a49860f9c926157e52498b5f9892616fe42498f7f9f126109e5c499b779b12613164c4985c59d1263f1654498709991262e26444985499e12612a658498be99a126176648498b799c1261ba650498fe5981261926404999179fe261abe5f89abd09be262cf64f898f3d9de265afe57898f9599e261956478986729ee261a725b898b959ae262dd64b898bf59ce26121e5389867b98e264b96438997679f6262f9e5d8984829b626fca20ddea6c4c2ce4eb1376d12ac4dfb44cb13498922c4c393cf31309672cc4c347cd3130cff2928526261802718984b8946266dde618986ae906263eba7e8984c597a261b166e8985c593a262f1676898fc595a261c266689868991a262e267a89844996a2615266a8984a992a262ea672898be994a261266628985d990a262de67c8987059722615166c8986a5932261596748986c9952263e66648986399122615e678898b8596226119668898595922261ba6708984d9942263f96608985059022619267f09b18497c2613026f09855393c263f4e77098bf895c26118e6709991791c261a4e7b09859396c26171a6b09911792c269d6273098f9394c26185a34d4b184dfb4486134d093e84c7bbcba131fef1c075b4262cf60baca684d7384ea132d7f2a84c2eb4ca13380f2284c277cf213095f2c84c2e34d2130c2d27b8524263d1a71098fc6944261c9a6109b428904269ee27e09b704978262fd26608b704c2ffc9c131fff3b04c5bfcac135c7104cf598263ffe4609aaf89e826113e5a0985139a826125e4a098bcf9c8262e3e52098f8f988261aba42098fae9f0266dde5c099e479b026445e4c0984c59d0261b16540985c5990262f1644098fc59e0261c26580986899a0262e26480984499c0261526500984a9980262ea640098be99ffc612665ff185d99bfc62de64ff187059dfc6151657f186a599fc6159647f186c99efc63e665bf186399afc615e64bf18b859cfc6119653f1859598fc61ba643f184d99f7c63f965df185059b7c619264df199179d7c69d621676aaf8d32c4cbe30a6722f8c31bcf3e309bf2cf8c37fcd3e30bdf24f8c24fce3e30d5d28f8c7d74c3e336ef20f8cf23cfde3222f2f78c262cdde30d8b2778c2e2cede3178b2b78c7e2ccde30e132378c344cf5e317132d78c224cd5e30a932578c254ce5e317532978c5f4cc5e309332178c2eccf9e316f32e78c382cd9e30a8b2678c352ce9e30acb2a78c364cc9e31f332278c31ccf1e30af32c78c5c2cd1e308cb2478c2cace1e30dd32878c26ccc1e31fcb2078c282cfee30c932fb8cc8bcdee34eb10b7b53dc6174e777186d795dc63e7e6771867f91dc613be7b71851f96dc615ba6b7186ae92dc63eba73719b7794dc6791e6371911790dc613167d7186c5975c617166d718bc5935c63f1675718709955c61a2665718b89915c6112679718549965c612a669718ba9925c62fa671718499945c6176661718b79905c61c167e718545979c61a966e718565939c61b2676718f99959c618e666718579919c62e167a718465969c616566a7186e9929c6136672718fe5949c6141662718649909c6645e7c71a758823dab8e30bff3638d32c498e308673a38c7ebca8e30abf3238c7bfc88e30ddf3c38c38fcb0e30add3438c357490e31f5d3838cdbbca0e33c8f3038c88bc80e3098b3fd8c362cbf630b8b37d8c5e2c9f631f8b3bd8c384caf630d1333d8c5c4c8f6308933dd8c2a4cb763095335d8c5d4c976317d339d8c24cca7630bb331d8c5bcc87630e0b3ed8c2a2cbb630d4b36d8c2b2c9b630d933ad8c7cccab630c7332d8c2bcc8b63170b3cd8c232cb3630b2b34d8c374c936309b338d8c7f2ca3630a0b30d8c324c8363322f3f58d3ac419ed5eb18ffd9bac6487e0c06a758c79c4ed6317232b58c81bccd630b992358db344f5631e652d58dab44d5631f232558c380ce5631fc32958c7e0cc5630a252158c5da4f9630a492e58d3d44d963371b0648532c6fda274b1bb68952c6fe6264b1859c912c6e16278b1af68962c62cc268b18553922c681620966b858c7f1ca16316ef3058c347c81633c8f37985fcc6178e5f31861797b42de6309712798db8c4ee635ed12b98c2424ce630d5d2398cdbbcf663098b2d98c362cd6630b8b2598c5e2ce6631f8b2998c384cc6630d132198c5c4cfa6308932e98c2a4cda6309532698c5d4cea6317d32a98c2eccca6316f32298c382cf2630a8b2c98c31ccd263170b2498c232ce2630b2b2898c374cc2631fcb2098c282cfc630c932f18cc8bc80616e318f77938c670be763186ae958c66dde663184c5918c61b167a3185c5968c62f166a318fc5928c61c2672318689948c62e2662318449908c61526))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74d984d5953662dd664d986bd9136612e278d98bd696366175a68d98bc494c6291b30971386cd7884a1b31ffb306cc281c81b31f2b3facc26acbeb316eb37acc35ec9eb317ad3bacc2eb4aeb3178933acc34248eb30d2d04af5ed6610da5b599e809ad6653024358a5acc7cace6b309ab29acc5decc6b30a0721acc2fb4fab317bd057e5756612e26d598436935662ffe75598fff9556616da65598bb6915663eda7959847696566fcb26959846692566199a7159859f94566193e615986ba8e22282b3291f06bd5f9662ffe5e598fff9b966ba324e59a3cc9d966134e56598f4b99966153e465986009e96610da5a598bff9a9662cbe4a598f3a9c96619fa5259988b989664c9642598ffd9f166180e5c598f959b1662d564c5986b59d166130e54598475991662f464459901f9e1664b9658598f4c9a16618ba485986f49c16613d250599d7a981663f0240598b969fe66115a5f998b609be6619621fb0a7cccdbbcef33322f2bccc2c0ccf330d05051151e663ffe7b99b6cc96e661c4e6b9986ba92e661a4e7399867e94e663ff663998f9590e6619767d9984c39766662423140b6ccc25c49b331fff3accdda64ab330a1732ccc2fc48b330d753cccc245cb3330cfd34ccd60645971499984009c666131651998fc5986661c26419985499fa6615a65e9986499ba662d624e998be883802ed33086d2b4cc7ffccd337499234cc2c7cf53309752d4cc33f4d5331ffb254cc7cace5330b3b294cc32ecc5330987214cc211cf9330e352e4cc5e8cd933092d264ccb7242dc5749986ba95266622e7f18b24cc30742da944998726827faf13316652c4cd8524d1330c23244cc7b4ce1330e1305655426610920d08b04cc38b41a114099bb8c833f2fe330cfd2f8cc7fecde331f2b278cc5cacee331f8d2b8cd8944ce335eb1238cc972cf63345610f4c56c6618ea6b19870892c665f921f80b98cdba44c9615319869683422c63317a3218cc24b4fa3308431d7a57466d2326d198fff93466a9d275198713954661aea6519b2648349a8a33171305395e46612721f66ac8cc35d4701d69198bff924663ffe711984d3944663d2e6119a70c82a7a823309713f0cc59c4bc330a71370cc2624733d4e198bff9d866cc3256199133833f2cc331ffb230cc301cf4331f2b2d0cc5aacd433172b250cc23ace4330a9b2f34548662ffe6219849c87dda843317ff3e0cc27a4b83316e9360cc273c98330c0f3a0cc2414a8330dc50f325906619fa44199e4c9e06610ea5819b19487fead03352a1067e520663f227019842894066142e601986ba900667c2e7fe98b5596da2bfd3086d37f4c7c749fd317a93bf4c7b14afd30afd33f4da08419b547e984009efa63ffe5be9b0949afa63d624be98b589cfa6128253e98be898fa63e2a43e987009f7a6ce9209f2aef4c24e42ded6de99257983229bd309ab3af4c35ec175955e99d258261acbd36b690bd1517a618ba0d22bcf4c38145c8959e985c685b7ad3d30c0124f4ca804e3d3311728f4c2bf4c3d30a9920f4c2664fdd31ffb2f74c201cddd30d212774c7cacedd30cab2b74c7e04cdd30b3b2374c22ecf5d317412d74c3304d5d30935055a52ba615fa72e98ffd94ba6140e62e98f9590ba613567ce984c3973a61af66ce98bd1933a6175a74e984968349aa9d30c013274c25c489d370e93c74c35d4b1d33e173474c5aac91d347691c075c3a63ffe50e9850b983a6ba527548a074c2b4cfed316d32fb4c384cded30a9327b4c262ceed30bcb2bb4c372cced336ef311451da63f227b69842896da611d60870b5b4c261c96d30b8739b4c7caca6d316ab31b4c2aac8ad1436992e59f5a6170e5d698b5582aaadad3177b26b4c2becead31f2b2ab4c2eaccad30dab22b4c972ce35179698443965a62d0e69698f43925a63e56716984d5945a6175661698b95905a62d367e698575979a64b966e698538939a69b521670bb34c5cacacd30aab3334c7cac8cd316ab3d34c7b6cb4d308873534c2e1c94d31fe53934cb9ac1a4552698436989a64b964269b8d49f1a63e565c698bbd9b1a6160e4c69a7d49d1a611d654698675991a615d644698b559e1a61356586985d59a1a61bb648698b4d9c1a63d0e50698ff2981a63d32406986919fea63df25fa986719bea618ba1f42a7d4c21b4ef530a712bd4c59c4cf5375a923d4c79b4f7534da92dd4c2a6cd753169b25d4c5aace75309ab29d4c376cc753168721d4c7f94fb530d232ed4c27e4db530ce30fa1536a674fe0c00bad4c3004ab53086d32d4d7ca48b530bed3cd4c2664b3531e9934d4c5b0493530de90fc05c6a6180251a98bb5986a61136367ea0d4c261cfd530b872f54c7cacdd5316ab2754c226ced530aab1fef55aa6180266a9843691aa63cda7aa9872196aa6be526aa9869192aa6110e72a98f4394aa63e5662a985d590aa62e567ca98575972a64b966ca98b38932a6133274a98538952a62d8250a8b254c7a0c154544a98bb59e2a619d658a98f959a2a6135648a98b959c2a62d3638a6a854c7cc43f0160a98b948326281530b8d0b8f5fca63e8a0af0af94c21b4de53089b2794c5a6cee531f2b2b94c26acce53177b2394c261cf65316872d94c2fb4d6530d232594c210c2f457329ae9493722a65377490fd658ca63e56432984968c9d2fa530c1d0b36574a612ea0b1eb694c5c8c9a530ad33a94c5b4caa530e133294c2a4c8a530bcb3c94c372cb253322f25645a4a611f649298b559c4a6170e3120a894c21541769612997da904a617a216b0bf14dcf2466015e2985658208adc5317130f65538a63f5a762985e5958a63f9666298709918a62e267a2986b9968a63ce66a2985c5928a63e7272298b36948a6155216b8b114cc8bc184542298ff29f0a616f65c2985d585f6ad8531fad2614c2b2ce85309cb2a14c384cc85308932214c262cf05316b328a4560a63f5a68298b91920a6196670298b59940a61c2660298449900a613167fc985e597f2613966fc98b3693f26645e77c9855195f2614060a22b3e4c5c4c8f93) (ReplayFast.packedGroup 6 0x86d32a2c2bf48a8b1ffb3ca2c201cb28b1f2b34a2c32ac928b0b3b38a2c5deca28b08bb30a2c24d4828b5e4505f65f9162e4a1fd8af22c21b4dc8b6e392722da7a4ec8b5fe92b22c2a74cc8b0dcd045a5191618027a4584b8969162ec26a458470929161102724586939491614aa1fb4b122c21b4848b09873e22c2e1cb88b1f2b3622c5aac988b1ffb3a22c23ec86b15445844285d0ac88b0cfd2222d608475e978458600961161bc2684584da921163d821f88b822c3004a08b09713022c2d84808b08e1055a5fe1618025f8584b89be16b70a4f858fc89de1610a25785861499e162d0a4018a3c2c2fa415317b8584968b2e2b70b168525c25ae16645e1fc2a5c2d4e14e70b60852ec254e1618026385843690e161c527d85988b88fcabb0b0c2936c2d9464ec914d8584b297562eb0b1ea12ac2dfa14cb0b081522c2c209cf30b1fe72cc2c275cd30b311724c2de3e4e30b564928c2c992cc30b1685204c50616b6720afcbf42c3004bd0b09713742d6a149d0b1f913b42c2144ad0b16853342c30a48d0b1fb13d42c845c11d55a8586009aa16c7f24a85a8429ca16140a5285b58298a163d02428584c09f216622e5c8586149b2167c2e4c858b559d216d032548584cc992163d324485b3409e216120a58859b7f9a216138e48858bd49c21613d25438a842dfc149609608586139021618525918bf82dbc14be0b78f91c075bc1618524f058b429dc16d032570585c682c9ace0b1f2b2382c5aacf60b16eb2d82db0e48d416b0586148e03a960b08013982c3684a60b09a13182c3804860b0a133e82c2c4cba0b0c933682c384c9a0b17133a82c2a4caa0b0acb3282c7f2c8a0b1f8b3c82d3fe4b20b51053482db814920b0aa73882c30a4633d510585e39841615ae410586179f816622e5e058b4295ce2dc0b54052702c30a4ec0b0a852b02d2814cc0b68192302cf23cf40b322f2d02cd234d40b5c0505115281618527205854294816622e62059a59908163ede7c0585939d522b80b1fad3602c5c8c980b0e033a02c340cdff15405b3fc99016791e440599179e0161446580586119a016c00a48058bab9c0162d8e500584479d722c00b1fad2002c5c8cfff34f992ffcc240cdff364a90b3653fe62cce77f984db95fe61c3e75c8b3fcd6fe48ff30c293dfcc2614f4215bf98bdb9afe61a3e4bf984b39cfe6185253f98b429d922c7f31e8d21fcc5a14fbf345f92efcc2f1cdbf30ad726fcc30bcebf331172b9c557e63e5665f98b759b0e28bf37cf93cfcd55e4b3f3093934fcc7e9493f30a7738fcc30a4a3f33c5730fccc45c83f309993f7cc5ca4bdf308c7377cc20049df30da13b7cc2684adf30e01337cc284c8df30e133d7cc35ccb5f34539357cc7e3495f36251397cd3d84a5f30977317cc35dc85f33c8f1fc95f3e63ce25cf985539b3e6126e4cf98b779d3e63d7e54f98bb8993e63ee244f9988b963e2f1f37ad9361c563e6133268f98b94923e6100270f98fc6943e61c9a60f9b128903e62fbe7f798bdf97de619be6f7984c793de61b42777984d095de6791e677985bb91de61a0a7b798b8196de61a8a6b79870092de6580273798f8994de61c266379844990de61ae67d798565975e612e66d798b5c935e6104675798fc187ce2aaf3457932bccb57cf771457986139e5e61c3e5979867e9a5e61002497984b89c5e62e4651798ffd985e6180e41798f959f9e62d565e798b759b9e616b64e7984c39d9e615365679b61c999e62f4646798f319e9e61b425a7984d09a9e61c024a798fc69c9e61c9a527984cc989e61426427985899f1e611de5c79868f9b1e63ede4c7987099d1e62e2654799e47991e6159644798fe59e1e67f26587985519a1e6645e487984829c1e61a0a50798701981e62e9e407984479fee62f865fb9b91c9bee61a4a4fb986dc9dee62d0657b98b6299ee63ff247b9869883422f77308012ddccc45cd7730e5525dcc2e84e7730da129dcc2684c7730e0121dcc284cfb730b132edcc384cdb73171326dcc35cceb730a2b2adcc374ccb731fcb22dcd8524b37179b9942d82a8ab3730c0134dcc25c49373086d38dcc5c8ca3731e9930dcc2664837317293f5cd14e4bd735739375cc2d849d7308e13b5cc3404ad730c29335cc7e348d730e4d3d5cdcc64b5731f27355cc259c95730b27395ccfe4ca573322f315cc3694857309053e5cc3414b97309c7365cc5b1c997309e93a5cc5ea4a9730bed325cd57a48973177b3c5cc5e8cb1731f2b345cc798c91731fdb385cc7ceca1731ffb305cc2a8c817316953f9cc2bf4be730e03379cc32d49e7316bd3b9cc5b342cc55739b59c99ce6f5b24739b61c9ece6dc720cfcad9cc5ef4a8716b39843692ce615ca733984b294ce6bab26339867e90ce63ff67d398403974e63e566d398655934e62ef67539845d954e617da65398bde990e28a731fad3c9cc5c8cb2731efd349cc37f492731667389cd1264a2736251309cc313c82730af73f1cc3414bc730d450b5c5b8e63ff64e3985039d8e63e56563984d5998e6130e463985ed9e8e62f465a398ff29a8e63e4a4a3985718aa22e4731ffb291cc281cc4731f2b211cc26acf87309872e1cc2f6c5af56c3984b8930e62f927439841483422a87378510436590e612e2443984369e0e613325839aff49a0e6153a48398bc49c0e6171209b4a81cc3004c0730971201cc7ffcffb30d812fecc2e04dfb3080927ecc285cefb30b972becc295ccfb31ef123ecc2fc4d7217bd98fff96f6687b26bd98fa392f662ece73d985eb94f66196e63d986db9646287b30c013eecc25c4bbb31fff36ecd20649bb30c013aecc21b4abb31fff32ecd7b648bb309813cecc389cb3b31fa734ecc799c93b30d7538eccf85ca3b316ab30ecc23ec83b30bed3f6cc5ef495d15ed98fff9bb66cdb24ed986b79db663fde56d9848f96462cdb372d9256c51b66171a0bdebd6cce92c2dd55ad98b899ab66f7920c22a56cc7ffcc1d172d986ba94b6691b262d9bdac90b662ebe7cd9867e973663ff66cd98503933663e56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48558b369c156a6525055b24c82062c0ab0de10fc45015615567f95869d9f322bf2b779527ca5be56dfca0970a7cad9c543fc9779584b895e563f92679585e4834228f2b08e53dcac2b949b095b958bff9ae56e72a4b95a3b2826bae72b097129cac5ffcc72b4d9521cac2334fb2b0ccd2ecac2cfcdb2b0c291b8f536564c967595988b95656723e6595b4ca916562eca7995867e96656dc727694b4cac7f94932b1fc938caca67ca32b097130cac21b4832b0c5d3f4ac33f4bd2b6445374ac7fec9d2b0b49214a5da56180256958bb299a56922a46958fc09ea56f92a5a9584b89aa56abd24a958bd19ca5619fa52958f9298a563ff64295b56483422f92b09712e4ac5ffcd92b16f1264ac3784e92b165f2a4ac7c44c92b0cfd224acf264f12b1ffb2c4ac201cd12b1f2b244ac32ace12b0a6b284ac261cc12b17eb204ac5e8cfe2b17252f8ac2b8cde2b0b11278ac21d4ee2b3ee52b8ac34d46e096715857e91c563ff67b158f9596c5614d66b158b7592c56197673158f7d94c56130e631584b890c5610da7d158bff97456f22a6d15868493456199275158464954562cbe6515863a9145614ba6e14bc8ac25c4b22b16f1348adc4542f45491586f48a67ae22b17ff288ac2b8cc22b0ce3208ad3854fc2b165f2f0acfb94dc2b2b35054c538561802761586f4958561cba6615859087a628c2b086d3d0ad8914b42b5b39350ac2bf4942b1ffb390ac7caca42b172b310ac5c6c842b0cbb3e0ac5decb82b0bed360ad4054982b0c013a0ac5e8ca82b7239320ac5c94882b0ae33c0ada054b02b77e50fc05a056657248159bf287a62e02b17ff2cf4540562ffe165eb00ac384c802b08933ff2c2f2cbfcb09cb31145bf9619924fe58464831d2efcb1fa923c255f9612e267e5843691f961caa7be5bfb296f9615da6be5845e92f96197a73e584d194f961b4663e584b690f9616da7de5af10977969f4a6de58ffd93796100e75e58503957963e5665e5865591796135679e58b7596796147669e5865d927962fd671e5841d94796117661e585ed907961af67ee5a57297b963fca6ee5bdec93b96a1ca76e58fc695b961a1266e584af91b961a5a7ae585da96b9610ea6ae587088295295cb09713972c2594a5cb42e53172d13941a1142e584b89f39619925ce5ac728257ad9cb09712672c7e34e9cb44e52a72c2eb4c9cb0cc90684513961b9a78e5bc228b1c2b1cb09713472cc44491cb08753872c23241a1150e584b8983961b9a40e585c485ad2fecb09712fb2df594decb0c4527b2c2914a6c97765843695d963db66765a5ac82f6a8ecb0cfd3db2c281cb6cb09ab35b2c2f6c96cb0c29148d5cd9612720c76a9b2c30a4ef4163658fc190d9681d279e8beb2c25c4bacb6a2536b2c23349acb0ccd3ab2c34dcaacb1eef32b2d65948acb41590f565e59612721776acb2c25c4d2cb742524b2c2334e2cb0ccd28b2c2b34c2cb1ff120b2c30a4fccb0dad2f32c59ecdccb1f2b2732c297ceccb0a6b2b32c32eccccb6a6513cc519961c027a6586e882bc2b4cb1f11192b5a99610da4a65867e9c9963ff652658503989963e56426584d59f1963d365c658bcd9b19619764c6586bd9d1962f325465a43299196176a446586d69e1964b3258658bb29a19614ba0bd8a432c244410e970658f389419612e260658670901963dc27fa59d5997e9615e26fa586e6942629f4b09a33bd2c368caf4b5e2133d2db0e48f4b6ac90ffd5ee9612e25ba58ffd9ae96140e4ba58f959ce96135653a58b7598e9617b643a586bd9f696175a5da58bd69b6961b9a4da586849d696199255a5af6c87f92cb4b0cad22d2c24b4f34b0935045a56696884269a58fc09269610c271a58fca94696106a61a5844a82fb2834b1fad3f52d4a94bd4b7d253752cc8bc9d4b09e33b52c2f2cad4b1fcb3352d60a48d4b0e133d52c5c4cb54b08193552c382c954b0b8b3952df4a415e952a5840098a963f5a42a58b919f2961a065ca58b819b2961c064ca58b369d296131654a585c5992963f1644a587099e2962e2658a585499a29612a648a584999c296196650a58b79982961c1640a585659fc961ba65f258fe59bc9619264f258ff49dc9610325725b0a499c96645e472585519ec96c24a5b2586119ac961ac64b2585009cc963f8253258f3298c961b524325862c83242fa4b1fad2e92c288cda4b0acb2692c5b2cea4b09cb2a92c384cca4b0d132292c224cf24b098b2c92c242cd24b16b32492c59b4e24b0af52892c307410316125840090496dc4a7e258700978961c8216f4b712c20049c4b1fad3b12c3504ac4b0c1d18475989611f6462594c09e8962d565a2584f59b0e2d44b74253fc25289614c61e64b912c254ca44b0b533112c384c844b17133e12c2f2cb84b1ecb35c25b096645e4c25870982f2ae84b086d2a12d40e4c84b55c52212c7db4f04b08ed2c12c992cd04b31172412dff14a04970258f8283012a04b0d273012de3e4c3094025b5028308aff8b0c012fe2c25c4df8b086d27e2dce64ef8b0cfd2be2c7feccf8b0a0723e2c7cacf78b09ab2de2c5bacd78b0cbb25e2c261ce78b0d7b29e2c5e8cc78b092d21e2cc444fb8b0d092ee2c7c94db8b754526e2c2174eb8b0c5d2d8c55716180265c5843691716e98a79c5850a967161c2a69c5b1628e25a938b1ec938e2c2194a38b1f8d30e2c23bc838b2fcd0fb75fb16549a5ec58fc19bb1612d2295ca762c7b4ced8b0dd32b62c2f4ccd8b0e132362c5c4cf58b0a932d62c2b2cd58b0b8b2562c30ace58b36ef2a6454b16cc420af0b162c5dbc858b092d3e62c33f4b98b0bb53662c7fec998b1f2b065d5d3161c9a54c59c4b9931612e244c5a1a29e316125a58c5867e9a3163ff648c586039c316140e50c58f95983162d5640c584d59fd162e565f458b759bd1619764f4585839dd161536574586bd99d166282474598889ed16d8725b4586849ad163e4a4b45baa29cd16696653458fc698d16a88a7718a1a2c349cfa8b1fd72ea2de3e4da8b168526a2d6ce4aa897545849699112aa8b) (ReplayFast.packedGroup 6 0x798d8b799663618e6698d8fb9926361ba6718d8fe59463612e6618db0a4906368d1a1f7cbf46c7ea4bd1b17a93746c7e049d1b0b8f3b46c7ba4ad1b0d453346d5064139d468d84369ea362ffe5a8d8bde9aa363eee4a8d85f69ca36533e528d863498a368432428d84f49f236194a5c8d86a29b236139e4c8d929793922e91b0c012a46c5ffcc91b42192246c37a4f11b0d452c46c7e04d11b0ba905c7522361672608cb846c5b44a11b0ad12c405823610da408dbe869fc363cda5f0d8bde9bc368c1a4f0da23a9dc36622e570d857e99c36eeca470db3069ec363ff65b0d84039ac363e564b0d86559cc362dd6530d845d98c364b96430dbbca9a7d2fa1b17ff2e86d7834da1b510d2686d1e54ea1b22672a86cc45cca1b0afd2286c7fecf21b0a072c86c7cacd21b09ab2486c5bace21b0bdb2fca5443610da610d8bff9043617da7e0da69a85deabc1b44753706c21b49c1b78513b06d1e54b729560d85c691812cc1b096525aa518362ffe7a0d91338992ab41b16950f5a5a8363fc64a0db27a9c8363d42520d859c988363d0a420d871e94032f81b0c012e06c21b4d81b1ffb2606c301ce81b5eb12a06c7cacc81b16ab2206c5cacf01b177b2c06c2a6cd01b0bed2406c7a64e01b1fa922ba5403610da600da4fa90036f0ea7ff5842697fd688ea6ff5932593fd6407e77f5988b95fd6eeca67f5867e91fd63ff67bf5840396fd6180e6bf58f9592fd6195673f58b5594fd62dd663f58bbd90fd6160e7df5845d977d6150e6df5bbca937d617da75f58bde957d6c1ea65f5864e917d61c4679f58fa1967d619c669f5b21c87f9293eb086d38fac5ffca3eb1e6d30fad1e5483eb22673f7ac3004bdeb086d377ac992c9deb203f3b7acc45cadeb4d95337ac7a648deb0afd3d7ac3174b5eb0de9357ac201c95eb0c07397ac7e04a5eb0cab317ac5aac85eb0ba93e7ac241cb9eb0a87367ac2a0c1c454cf584009d3d61b4254f584d083802c9eb0e3d3aba513d62f3278f5bf2285e8ab1eb0801347ac7b5491eb09d5387ac2084a1eb0a410700583d6180240f592e59fdd6407e5f758f4c9bdd63f522cf2a7bac79c4eeeb0bff2bbac244cceeb0b1323bac344cf6eb17132dbac31ccd6eb08cb25bac374ce6eb0a7d296254dd666ae08fab1bac200486eb0a133ebac21ccbaeb269f07005b5d618224d758fe68d55aeaeb72352abac5ffccaeb62193cba515d615d21f80bcbac3004b2eb086d34bac5ffc92eb098538bad9ed4a2eb1e9d30bac2ce482eb78753f3ad11d4bceb3117373ac80fc9ceb264b3b3ac972caceb1e99333ac597c8ceb0cfd3d3ac7fecb4eb0c07353ac7cac94eb16ab393ac32eca4eb177b313ac2c1c84eb0a873e3ac2fb4b8eb0c9d363ac7ea498eb0e233a3ac7e04a8eb1ee9323aded546fc944758bff8899af0eb086d2c3ad94d4d0eb7ed5243adde54e0eb16eb283ac27acc0eb1f2b203ac5aacff6b089b2fdac221cdf6b0aab27dac2c8cef6b25cb2bdac3274133167b58bff91ed6d66a7bb5842696ed6107e6bb58b6f92ed62cbe73b58f3a94ed6180263b5843690ed616727db5901f976d64c966db5988b936d62e5275b592e5956d63d3265b58634916d6c56a79b5867e966d63ff669b58603926d6140e71b58f95946d62d5661b584d5906d61ad67eb58b7597ad619766eb58bbd93ad611d676b585ed95ad6ef2a66b585f691ad68f2a7ab5852e96ad613d26ab586f492ad63fca72b58fc094ad6df2a5f98b15ac3004856b1fad3e5ac5ffcb96b17ed365ac7ea4996b17a93a5ac59b4a96b1f77325ac7e04896b0b8f3c5ac262cb16b0d8b345ac2e2c916b1f8b385ac2ba4a16b0d45305ac384c816b0d133f9ac5c4cbe6b0a93379ac303c9e6b09533b9ac5f4cae6b0bb3339ac352c8e6b0d933d9ac374cb66b0c9339a85acd610da4b358bff9ccd616725335b29a98cd63cda43358bde9f4d6fdaa5d35bbca9b4d62dd64d358b2f9d4d63e5655358f3a928d2ca6b5f29229ad98d4f26b47952c9adc4d4d26b7795249ad5aa4dfa971358436944d62dd6613584f5904d63e567e358b55978d6110e6e358555938d61a46763592e5958d618ba1e98b31ac21b48c6b7ed53d1ac2fb4b46b7795351acb73c11f54a358ffd82bf2e46b1fad291ac5b24c46b1ec9211ac2724f86b61492e1ac7b4cd86b09d3261ac374ce86b09852a1ac384cc86b0d13221ac5c4cf06b16932c1ac364cd06b0b13241ac2e2ce06b41d5281ac59b4c06b17ed201ac5ffcffab0b392feac899c9fa96fd5bb34949a29fab086d3beac5ffcafab264b33eacc45c8fab25cb3deac7a64b7ab0c6935eadc75497ab084d39eac20fca7ab785131eac200487ab0c013eeac5ffcbbab16e936eac27a49bab0de93aeac303cabab09cf32eac7e048bab08413ceac3804b3ab081134eac365493ab0a3107105c75610da51d5bf6a98756f2d245e8a0eac7a74b5a97ed5843697b5616726ed5b66a93b56f2d276d585f695b56164666d58bde91b56193a7ad5af5885df2b5ab086d356ac5ffc95ab4cd5396ac2fb4a5ab177b316ac7cac85ab1ffb3e6ac899cb9ab0b3920c25b35616726d68a66ac5ffce9ab22672a6ac5ffcc9ab16df226ac3004f1ab17ff2c6ac2ce4d1ab264b246ac80fce1ab1729286ac5ea4c1ab1fa9206ac7ddcfeab0b8f2faac7e04deab0bc127aacea04eeab16e12baac5c54ceab1f5105a051d561ca20af0bdaac238cb6ab170d0fa15ad561796322ea5aac5d948c297355840094d563da6635586e990d5698aa7d558709975562e266d5586599355617167555a9949555657da6555851087fa28aab088d052a5e556100259558fd69a5563ffe495584549c5563e5251558b3698556131641558fc59f9561c265e5585499b95619664e5584f99d9561be656558649999563fd2465587009e95614425a558b6a9a9563e2a4a55847a9c95619ea41a4a92ac308cc4ab0a23212ad70142dbd7c5586089715616a20af0b62ac2f8c2f454c558fd69d1563da6545586e9991561c2644558b899e1561966585586f99a1561716))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x971294ec7f94c53b16c5214ec3424f93b0e112e4ec22b440516c9d8b4291272993b1e713a4ed2664a93b0bd123aa59276645e4024a24ec5ffcf13b672d2c4ed5cb4d13b095d244eccc04e13b093d284ec7b74c13b1fdd204ec5decfe3b1f7b2f8ec23ecde3b0cfb278ec2becee3b1f2b2b8ec32acce3b16ab238ec26acf63b0bab2d8ec5dacd63b0d1b258ec226ce63b0e5b298ec7b6cc63b087b218ec2dacfa3b1f1b2e8ec7e6cda3b16db268ec2aecea3b09eb2a8ec366cca3b0b87228ec296cf23b0dab2c8edde54d23b6c55248edc054e23b25cb288ec899cac39611d86009047612e27e1d84809787612626e1d8684938761b12761d8f4496832ac3b0c01330ec25c48c3b17ff3d0ed4864b43b55ed350ed0cb4943b0cb9390ed1fb4a43b1fb1310ec597c843b401d3e0eda074b83b1721360ec24c4983b0aa13a0ed13d4a83b0d09320ec5b14883b1fe53c0ec2294b03b0ae3063a5a0761802481d84b89c0763f02501d865898076175270eca00ec3004ffdb09712ff6c7cc4dfdb0b3127f6c7e04efdb0d092bf6c2ea4cfdb16c5063c51fb618027bed84b896fb62ffe6bed8b6892fb615a273ed8fc094fb61a1263ed849890fb614e27ded84a6977b62cbe6ded8f96937b618aa75ed8708831d2abdb17ff32f6c2e3c8bdb4dad3cf6c273cb3db40ed34f6c29c493db167138f6c5b7ca3db170330f6ddbb483db322f3f76de1b4bddb0bcb3776c7e0c9ddb0e132f145dbb6180256ed8bff99bb62e0646ed85119ebb615965aed8b659abb61c264aed86899cbb62cbe52ed850998bb6101642ed84859f3b6b4da5ced85ba9b3b617ea4ceda2769d3b6120254ed8650993b610d20c98a276c3004f1db09712c76c7e04d1db0cb12476c5b04e1db17492876c3264c1db44f505f4503b610027f6d860097db63ce26f6d84b893db62ffe776d8fff95db62cbe676d8b6f91db6129a7b6d8b8196db617ea6b6da76292db6c292736dbc3694db61446636d856590db62d967d6d8f65975b61c266d6d8689935b62e26756d8509955b61016656d8429915b61216796d85a9965b616ea696dad36925b63f62716d8f98945b61662616d8fc0905b61a127e6d8420979b616126e6d8700939b615e2766d85e2959b63fc2666dbda6919b619227a6d86a282782b4db08013536c300494db09713936c2944a4db09f53136c5c5484db0e013e36c2f04b8db1f813636c5b0498db0cd13a36c3264a8db0d093236c2fa488db0d11227a5e1b63f5a586d8bff9a1b63ffe486d99179c1b61bc6506d85e5981b63f96406d87099feb62e265fad87059beb615164fad85659deb6181657ad85c599eb6104647ad85ba9eeb62f065bad8b369aeb6162a4bad84fa9ceb615ea53ad8ba882732c75b1e7121d6c308cfb5b7b4d2ed6c2b2cdb5b0b451fa2536b61af275adb356956b6e55a65ad8bd2916b6645e79ad85e5966b63f9669ad8709926b62e2671ad86b9946b63ce661ad8f9c906b62ffe7ead8b6f97ab6129a6ead8b8193ab6116276ad8f5c95ab614a21fb0b356c30048d5b09713d56c29c4b55b16713556c5cc4955b0d313ae65cab62ffe52ad8fff98ab62dbe42ad84a69f2b62e065cad85fa9b2b611624cad85119d2b63f6254ad8565992b62d9644ad85289e2b61c2658ad86899a2b62ce648ad84059c2b616e650ad8485982b62d1640ad8f9c9fcb616ea5f2d8f7a9bcb63d724f2d85a29dcb62e8a09ccab96c5ffcbb99672d8bff91cb6120a7b2d868296cb6139e6b2d85c792cb6865a732da44694cb6c79a632da1b49b152865b0c013e96ccc04ba5b093d3696c5dec9a5b1f7b3a96c23ecaa5b0afb3296c7cac8a5b0cab3c96c5aacb25b0bab3496c5dac925b089b3896c21eca25b175b3096c27ac825b0dab3f16dde54bc5b25cb30165b8b618024e2d8bff9d8b63d42562db2e6998b6140a462d84829e8b61a0a5a2d84e79a8b6171e4a2d859c9c8b6c79a522d9980988b6127a422d8bbd9f0b63ef65c2d847d9b0b615f64c2d8f959d0b61956542d8b55990b61756442d8bb59e0b61136582d843d9a0b62eb6482d84f59c0b61b56502dbbca980b69f9a402d84589ff362e625fcd84a69bf36ca921f80a7e6c3004ef9b09712be6c7ec4cf9b16d123e6c2b44f79b1f812de6c3424d79b1ee925e6c2494e79b0c9929e6c5ee417f163cda44690f366c9e7dcd94e79b152bb9b621937665b7363e624dcd85989d7363f0255cd866883422cb9b17ff22e6d33d4f39b0a132ce6c2c4cd39b0c9324e6c384ce39b171328e6c2a4cc39b0acb20e6c7f2cfd9b1f8b2f66d58342dbd6ecdb3a693b362d0a46ccbb66c3004ad9b086d3366d669480a946cda4469eb363eca5acdb62a9ab36130e4acd86c39cb36170e52cd8bc398b363e5642cd86559f3362d565ccd84d59b3363ff64ccd8fcd9d33611f654cd85cd99336919a44cda23a9e3362ffe58cdbfa69a336c09a0c0ea466c5ffce19b22672866dfd34c19b17ff2066d6d34181d7f4d843697d363efa6f4d8bde93d362f32774d85f695d362dd20bd8b3a6c2f948e9b16e524465ed36bc9a1e64ada6d2234d69b1ee325a6c5f94e69b6c5529a6c261cc69b0b8721a6c7cacfa9b16ab2ea6c226cda9b0aab26a6c23ecea9b17ff2aa6da934ca9b614922a6c374cf29b0bd32ca6dada4d29b171324a6c2a4ce29b1e8d28a6c2e2cc29b0c2b20a6de264fc9b42552762579362de66e4d8f79939361c26764d8b89959361316664d85e5919363d967a4d851196936c00a0c22b526c5ffc949b6b693926c972ca49b41a93126c7a34849b1e993e26c7ddcb89b584d3626c5bcc989b1ef33a26c384ca89b17133226c262c889b0bcb3c26c7b2ca4a9584d86009a13610da484d8bff9c136e91a504dbf4682fb2c09b3c8f2026c5ffcff1b22672fc6d3e34df1b1685304653e363dc6778d84f295e36d8aa678d84c391e36170e7b8d8f9596e362d566b8d844d92e363ff6738d855594e3611f6638d9b7790e3613167d8d86c59763617166d8d8bc5936361c26758d8689956362e26658d84499163612a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b2b81c396cce070e072381c5d6cf60717072d81c37acd6070c992581c220ce6070b432981c3424c60717b12181c2ec4fa071e792e81c2014da070b092681c5d5cea0708d72a81c255cca070d052281c5c0cf2070d452c81c7e0cd20778992481d3b14e20708232881c2bc4c2070acb2081c2f14fc070e132f01dad54f6996e0384b89380e90fa76038bac9580ec9fa660384249180e2de27a038be49680eadfa6a03841b9280ebbfa7203869a9480e12ae62038b429080ed7fa7c03a0019700ec8066c038f959300e2dd67403851d9500e1976515cb201c226c88070e5b3c01c236cb0071edb3401c381c90070c993801c7f94a00708833001c5ec46ce940039d069fff62f465ffd84c39bff61b0e4ffd8f959dff6195657fd872d99ff61c0e47fd8bad9eff62e0e5bfd84419b7f2d7fb097125fec7c94e7fb08c929fec5e8cc7fb087521fec361cfbfb0cab055d577f664027afcb6fec5a149bfb1f8d3afec3264abfb0c3732fec2d0c8bfb17b13cfec2ec4b3fb080534fec79e493fb08d738fec5d5ca3fb090530fec371483fb1f833f7ec5c0cbdfb338d377ec208c9dfb63ad3b7edb094159556fd86d699bf62cf646fd8f959ebf616b65afd865d9abf6160e4afd84c39cbf612e252fd8bd198bf6c1fa42fd8f929f3f618ea5cfd8b429b3f63f1a4cfd9d7a9d3f62e9254fd85fc85d0ac9fb1f11227ecb114f1fb3e952c7ec2c44d1fb2799247ec31d4e1fb7f7d287ecce54c1fb0a3b207ec7e3414a97f7d84b897df61b9a6f7d869a93df61a12777da3d2823f2aefb4d7d33bec2f9c8efb5b7d3dbec5a14afc95b7d99809adf62ef64b7d8f959cdf63db6537d861498df62d0a291aa1bed5f94fafb291b2ebeccc04dafb52c90f6d535f6e84a757d9980955f62ef6657d847d915f63e56797d8b55965f6170e697d9890925f6df7a3ab4b8bec3004a2fb097130bec7a0482fb0e093f3ec5fc4bcfb7425373edee149cfb537519805d9f612e2567d871c999f61272467db13e9e9f6199a5a7d853b9a9f612ae4a7db9b29c9f6e84a527db4948cc02c4fb0a77213ec3004f8fb09712e3ed3ef4d8fb547d263ec7a04e8fb17f11d5a551f6e6ca647d84b8911f6e84a787da43e961f6c0fa687d85f88ead290fb0c01383ec21b4a0fb09291c54581f66602407d8bbd9fef6652a5fbd8f959bef62f9235c8a7dec25c4ef7b0d372bdec7fc4756967bd8b9791ef614be7bbdba1296ef612ba6bbd8f6e92ef63fba73bd8bb794ef612e263bda91e90ef63f1a7dbdae5e976f6140a6dbd8482936f61a0a75bd8614956f6122e65bd8693916f688ba79bd8feb966f6119e69bd8547926f62ef671bd8fbd946f611f661bd857d906f63e567ebd865597af62d566ebd85d593af62ed676bd844d95af63db666bd8bad91af613d67abd85c396af61b566abd92e592af69f9a72bd869894af62f4662bd868490af61a4a7cbd8b6287f92b97b0c29365ec5a14997b0c013a5ec25c4a97b0917325ec349c897b445d3c5ec7f5cb17b1f9f345ec217c917b177b385ec7deca17b08fb305ec2bec817b1f2b3f9ec32acbe7b16ab379ec2eac9e7b176b3b9ec226cae7b08db339ec7b6c8e7b1fdb3d9ec7cecb67b167b359ec59ac967b1f9b399ec5d6ca67b1707319ec311c867b09eb3e9ec366cba7b173b369ec2e1c9a7b0dab3a9ec24d4aa7b25cb329ec5e648a7b17a33c9ed18f4b27b0dad349ec2cb4927b0ae3389ec3424a27b40c9309ec7f94827b1ff73f1ec2e24bc7b0cb5371ec5a549c7b09c13b1ec2104ac7b0c99331ec31a44da5463d84b89e8f61b9a5a3d86569a8f61a124a3d8f929c8f68b3a1fe4a91ec24e43ced623d850182a8a847b16c53e1ec2b8c3fc95c3d859c9a892d87b6625261edfe74e87b603d2a1ec261cc87b1f87221ec7cacf07b0bab2c1ec59ecd07b0deb241edb0e4e07b57a1281ed1174bfb9603db7ce900f6e0ba7fddabee97f7616727f84b7eec25c49fbb17493beec3844541957dd84ae99f76f0ba47dd8bde9ef761afa5bdda02e9af762f464bdd86149cf768d4253dd8b5598f7611d643dd854d9f7761ab65ddd8fad9b77618764ddd849d9d7761b7655dd8fdd997761a0e45dd8f839e77688ba59dd84969a776af4249dd8b3d9c7763cf651dd85bd987763e5641dd86559fb7617565edd85359bb762dd64edd8bcd9db76197656dd863599b762fd646dd866d9eb762fb65add99809ab7618024add84b89cb7610da52dd8f8898b761c5242dd84949f3761a525cdd85949b3762e024cdd85409d37611da54dd849e99376a2ba44dd8b429e376193258dd8bba9a376110648ddbdae9c3763fca50dd8f92983762e4a40dd86719fd761a125f5d85889bd764f324f5d863a9dd76166a575d852a99d763f12475d84d882a32f6bb09712daec7c44d6bb096525aecebd4e6bb0bd929aed3574c6bb16f121aec2624fabb0b112eaec21c4dabb4555063a5357612e2755d8684955763d8a655dad32915763cf2795d9a7a965761362695d86da9257617f2715d864685d0aa2bb097130aec373482bb0d353f2ec20dcbcbb0d09372ec21d49cbb46e53b2ec2e34acbb0849332ecd5248cbb1f253d2ec5f84b4bb3af5352ec5a0c94bb0d43392ec235ca4bb0905312ec371484bb78993e2ec91d4b8bb1713362ec7b2c98bb295d3a2ec208ca8bb0969322ec5c0cbc91445d8feb8cc02f0bb0b39047e561761c02685d96b18b54a90bb1e8905f05c1761472505d849c98176ff0a405d84ab8cc02ff3b1ffb2fced57e47a016f9d8f9d93e761176779d8f9595e761956679d8b7591e763cf67b9db61c88402b73b0a1335cec2c4c973b0c9339cec384ca73b171331cec2a4c873b0acb3ecec7f2cbb3b1f8b324e5b67618024d9d8fdc9d6761752559db44087ec2cb3b499d0600516763d8a799d8b71966762e86699d869893f32933b08b538cec5ad4a33b0ac10b4a586762ffe419d843f9fa762cfe5e9d8f539ba762d2e4e9d859b9da763d5e569d84f799a761bde469d869f9ea76d41a5a9d84bf9aa76dc5a6c9ca54ec3004e53b) (ReplayFast.packedGroup 6 0x611384c39044e108e7e13b3b185e8abc2708013709c7eb49c270bff3b09c284cac2708733309c262c8c271f4b3d09c59b4b4270a7d3509c7af494270b153909dd04ca4270e013109c5b84842716a93e09c2d64b8270a1d3609c7ecc9827171306255d04e1002541385009904e1022441386ca9e04ec6ea58138f6c9a04e2daa481395269c04e17e650138b899804e1a26401385a99ff8e10965fe386489bf8e3f320a1ca7f1c7eb4efc709532bf1c5d4ccfc70bb323f1c37ccf7c70e0b2df1c28acd7c74ee325f1d7b8ce7c7081129f1c3654c7c70c9121f1c5b54fbc70ce12ef1c7b84dbc70d1526f1c2c54ebc708d12af1c26d4cbc7166d22f1c5b34f3c70d8b2cf1c2e2cd3c71ef524f1c344ce3c7171328f1c7fd4c3c70c0d20f1c28ccfdc70d49123a57b8e10026ee3a971838029dc708013b71c5c8cadc716e13371c5c548dc716d53d71c2034b5c709f53571c2bd495c70e413971c218c16b152e38fd698b8e122642e386499f38e1a265ce385499b38e3e664ce38fc59d38e11d254e38b369938e3d7a44e3a7ba9e38e3d9a1662ac71c79c4d1c71fad2471c5c8ce1c70bff2871c7ffcc1c717c32071c340cfec70e032fb1c59b4dec709a927b1c26f4eec70aa32bb1c31f4d4c567638b9191d8e3cc67b63849696d8e15466b638b7192d8e1c0673638b4185f0aa6c70a4d31b1da89486c7527d3eb1dd18c66015d63993c821b2dac71e7126b1c374ceac77f292ab1c79c4cac70dd322b1c7eccb9a179638f389658eb73a696399c69258e82c671638b899458e1ba66163bf949598a82c71fad3f31c2e2cbcc77ec53731c59b49cc70b833b31c26545639566386e99998e106646638fd99e98e3de65a638fe59b7a2d4c7386b05ac5298e12e272638f8892172a4c71fad3131c265484c7099d06865f18e12ce5c63871e9a892d8c732952631c7c942dc574638bbd9518e3e565022b231c230c88c74f233c31c24b4b0c73a0d2c515a18e2e46486386119c18e1446506384c1988f2c0c709532031c2d4cff470e132fd1c5c4cdf470bcb27d1c7b2cc45177a3840095e8e3ce267a38b9191e8ec3467ba3aca496e8efd466ba384c192e8e2e2673a3ac1494e8e3f6663a38fe590e8e10327da385519768ef2aa6da384629368e3f4675a38f309568e1ac20d58b2d1c5c8c8b471ef33cd1c7f2c68c559a38fd69a68e2e4649a387019c68e1a0651a3914f82a8ac3476c2920d1d6b64b2917ea3b61497a8ecf925948b751c79c49d4717233b51d3b14ad4761493351c2bc48d470c113d51c3244b54709533551dc89495470e133951c260ca5470bcb055158a8e180242a384b89f28e2ec25ca384709b28ed44a4ca392d69d28e10da54a3871d9928e157644a3a3229e28e2f3a1fb4ac51dc28cd1476a252451c7b74804570a3af919428e3d4260a3b7919028e18027f23b411821b2be4763c33791d49f4712d4f23b5129dc8ea2465723851a99c8e964647238f959ec8ea0465b23b1e19ac8e3d426422a591c3004e647086d2991c5bacc647177b2191db0e4fa4733012e91c38a4da4709292691d8f0cea471ea12a91c5a14ca470c992291c2a6cf24716ab2c91c25ecd2470c072491c36b4e2470d35047e5448e1802612384369048ebf867e238f509788e3dba6e23a0119388ec84676238f959588e2dd66623851d9188e19767a238bbd9688ed8726a2385da9288e10ea722399809488e1142622387149088e12527c23852a9708e2d0a6c238fc69308e19327423997a9508e16622d12b211c30048847086d3c11c226cb04750233411c38a4904709293811c5a141931502399809808e92fa6624a011c3004ff871e81150857f0e18026fc384b893f0ecf8677c38f4095f0e2fe22cb8b3e1c21b48f871edd3de1c7f74b78763c335e1c2fb49787177b39e1d9894a7871f2b24be58f0e168e43c386b39f70ed87a5dc386009b70e10da4dc38bf49d70e167255c3b3de9970eecfa45c3b0c19e70e142a59c3870a9a70e1bda49c386139c70e102e51c387179870e3dde41c38f809fb0e2d025ec38fb69bb0e938a4ec3ba129db0e12ba56c38b4299b0e185246c38fc69eb0e3ede5ac384779ab0ee0864ac386e69cb0e195a52c3a16198b0e3e565182a161c7eb4f98717232e61c236cd9871edb2661c59ece98758432a61c5e8cc9871e632261cf644f18722d12c61daff4d1870bb52461c2124e1871fe52861c2aecc18716bb2061c7aecfe8709bb2fa1c29dcde87094527a1c7b14ee870cab2ba1c5aacce8709ab23a1c2eacf6870ab92da1c266cd6871f0725a1c386ce6870a4729a1c316cc687179921a1c5b8cfa8750d12ea1c5a0cda87174326a1c2fdcea870d792aa1c34c4ca870ac922a1c5f84f28724752ca1c5c4cd2870b1324a1c2e4ce2870b3328a1c5fccc2870b8b20a1c7b2cfc872a4d2f21de10cdc870c652721c5f0cec870d032b21c380ccc87166d2321c2a8cf48709952d21c2f2cd487082b2521c30ace48716d52921c384cc48708932121c2a4cf88717152e21c254cd88717d32621c2ecce8870d4b2a21c36ccc8870bd32221c26a49ea1784391ce8a572b0870d873421c32ac90870abb05da5c10e3ce250438f889810eab06404386969fe0e125a5f83993a9be0e3e564f8384359de0e3e7657839d5999e0e19c2478385f09ee0e2f465b8385849ae0e1b0e4b8386559ce0e2cd65383855d98e0e3f6a43838bf09f60e16225d8386489b60e2eb24d8384a99d60e76123f44aac1c7c44cb07518322c1c7cacf307086b2cc1c7cecd307167b24c1ceacce307311105f05460e19760bb4b0c1c25c4830766833f41c3334bd070ba33741c34dc9d071ff1165c5da0e66025683a964859eacd070c012341c21b4f507717d2d41d5df4d5070e292541c24a4e5070b292941c5d9cc50716d72141c2a04f9070d6d2e41c23b4d90774252641c2574e9076e032a41c34b4c9070c2d2241c24b4f1070c372c41c5a14d10708372441c79c4e10709712841c5e8cc10709872041c361cfe071f872f81c7cacde070cab2781c2eacee07))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fad2a05c5c8cc8171efd2205c27f42f85780b8f389602e3f5a680b8b919202ecfe6700b8be19402e1a06600b87019002e2cda7ff384ca97fce2f466ff38f3193fce154677f38ba695fce3e9a0e0cb3f9c25c48fe716833df9c5b0cb7e70b8335f9c260c97e727d739f9c23a4a7e717a331f9d67cc87e708b93ef9c343cbbe70d2536f9c7fe49be717f93af9c34c4abe70ce932f9c34248be71ef73cf9c2c249ee959f3b6319a7ce12e249f385969c7ce15c651f3be5e83422c3e7097120f9c5a3cfde70ccf2f79d3f34dde70d312779c3424ede732952b79d08f42f4566f38fd691bce2e467af3b97996bce3dfa6af384fe92bce104609feb979c7e34a5e742f33179d2ecc3ebd42f38f389f3ce2e465cf3a0799b3ce8c0a4cf3a7b99d3ce169a54f38fa6993ce2fbe44f38b819e3ce144658f384119a3ce15ea48f38bd29c3ce3f0650f385c1983cedc4a2feea079c337cfee7359f2fb9c237cdee75bb3061153dce3ce277738fd695dce2e466773a30291dce169a7b738ba696dce3e9a6b738bb892dce4e3673738bef94dce11a26373868190dce2dea7d738b36975ce16aa6d7385c1838329ae70c013ab9c25c4aae70bff32b9c7ffc8ae70d813cb9c2e04b2e71f9134b9c214492e70c0938b9c2824a2e7094730b9c285c82e70b973f39c7e5cbce70a573739c304c9ce70d753b39c2ce4ace775853339c30a48ce716853d39ccc04b4e71fb13539c5dec94e71f2b0bb55c9ce16727e84a939c21b4c4e7172b2139c36acf8e71f2b2e39c2eacd8e7089b2639c2bece8e71e992a39c2664c8e709e91d95511ce147a787385ee82fb2b0e7086d3439c22f411f9487384b89c1ce13d6507384bd981ce2f5a407385d69fece1b9a6098afd9c5e8cdf6716eb27d9c28b466e977b385ff95ece102667b3860987bfa8f6709dd3dd9c20f417d95bb38fd69aeced0c62b00a5d9c2ce4a6c573b38b5894ece993a1eb0b1d9c200487671fad3ed9d42ccbb676cb336d9c5ac49b671eb13ad9c2f44ab6717d132d9d4acc8b670e133cd9c37ccb3670acb34d9dbacc9367474938d9c3804a367166d30d9c2c4c836717133f59c7f2cbd67322f34315bace10024eb38f389dace128256b3872899ace2daa46b385789eace141a5ab385e99aace18464ab385499cace1856322ea959c2004c5671e712159c284cf9671ed32e59d1d541c016cb38fd6932ce15a674b38b69952ceda5264b38709912ce152678b386f1962ce131668b385e5922ce1b9670b3b431859b2a1671fad3059c31b4816709953f99c2e0cbe675b333799c5b549e6747e93b99c5b4cae676d293399c2a4c8e670de33d99c372c18455b3386f99accec02a1ff2a599c79c4e66717ff2999c7ffcc66709f52199c2bd4fa671f0904e6574ce3d922fccb699cfe4c9a675c333a99d24ccaa670ca53299c7a948a6709a53c99c2094b26756633499d668cec654933ab199c4ce130651338fc1984ceb3464133a7629f8cef1265e33b0a49b8ce645e4e33b2d19d8cedc520a22ab19c2004cc671e712319de264f46760632d19cbeb4d467295d2519c5c4ce4670e332919d598cc46765a32119c7d14f8676d750578570ce10026c338f38930ce3f5a74338636950ce17066433bcb1910cef1327833b031960ce1ae268338608920ce3f8a70338648940ce2dc2585cb019c200480671e713fe9c5c8cbfa7086537e9c31949fa70aa53be9c3694afa7090533e9c34148fa77c933de9d9e4cb7a717c335e9c340c97a70e0339e9d754ca7a7099531e9da34c87a70aa33ee9c31f4bba778d336e9d1b4c9ba70e133ae9c284caba708d332e9c7b4c8ba70b0b3ce9c292cb3a70d2b34e9c380493a70d9d38e9c7d8ca3a716e130e9ca93483a71fcd3f69c5c4cbda70e313769c2bc49da708333b69c3434ada70b513369c7dd42d1146d384009eb4e12665ad385d99ab4e1be64ad386a59cb4e2daa52d38b8a98b4e1c0242d384899f34e16265cd386499b34e1a264cd38b899d34e152654d385959934e1ba644d38fc59638af1a708112c69c35a4c6a568d385e59234e2f9670d38fe59434e105660d386159034e1c267f53868997d4e2e266f53844993d4e1526775384a995d4e2fa66753849991d4e17667b5386f996d4e1a966b5386c992d4e1626735386d994d4e17a64692b1a9c367486a709d93ea9d146412955d538fd69b54e17fe4d538fff9d54e2cda5553acd19954e1316455386c59e54e171659538fc59a54e1c26495386899c54e2e26515385499854e12a641538be99f94e17665e5386f99b94e1a964e5386c99d94e146656538f999994e1656465386e99e94e19265a5384de9a94e84a64a5384089c94e48ea525384189894e3f9a0d48a129c2004f8a71e712e29c3804d8a708e92629c5b84e8a717152a29dcd44c8a70c912229c3564f0a716d52c29c3904d0a717e12429c3044e0a708d92829c7a54c0a70af12029c7d8cff2716892fc9c5f34df2716cd27c9c31d4ef270dad2bc9c8dd419756793840091e4e3ce27b938fd696e4e15966b938b6592e4e3d96739384e594e4e1c266393868990e4e2e267d9384499764e14266d9384c99364e3da675938f599564e131665938f499164e3fa6799386999664e2f66699385a59264e16a671938ff99464e8d2661938b369064e162a7e938b6a97a4e1b2a6e93870093a4e2dc276938b5495a4e19226693be2a82d028d2708013d49c7eb4b5270c6d3549c2654952716d53949c5c54a5270e013149c26a485270d6927a85f24e2e465c9385c19b24e13064c938b619d24ef126549385519924e8a264493b84c9784af12708012c49c79c4d1271fad2449c2ffce1270bcb2849c5f2cc1271fcb2049c30acfe270e132f89c344cde2717132789c2a4cee270df32b89c382cce270c732389c232cf6270b132d89c2e2cd6272a4d2589c2f4ce6270a7d2989c59b4c62709d92189c2c54fa270c112e89c2044da2716d52689c2bc4ea270e012a89c2034ca270b5104fa5144e2e46791385519644ebc26691387099244e9fc671138f9d9444e3e56) (ReplayFast.packedGroup 6 0xb153bf5c27d4afd71ff533f5c20348fd70d493df5c224415a95beb84b89afae8d424beb8b559cfae11d653eb8b3898fae14e243eb85689f7ae3ede5deb86849b7aeb6d64deb86989d7ae120a174eaaf5c223ccbd70d0522f5d6dac3edd79eb8436967aee65669ebb4e5927ae13da71eb8b7e947ae17fa61eb8bfe907ae10067eeb8b5197bae3d466eeb853393bae3cce76eb84df95bae1bfe66eb85d091bae13427aeb86d096bae99ea6aeb850992bae122672eb858994bae3e2662eb864990bae18527ceb8b42973ae1c266ceb8689933ae2e2674eb8449953ae152664eb8ba9913ae1ae678eb8705963ae159668eb8b85923ae3f9670eb84b9943ae3f1660eba135903aec2d67f6babb597dae149e6f6b86829edaa9ed70d8d3bb5c7e0c1845576ba2b599dae3f9e476b84829edae17be5b6b85c696e72d6d70c0125b5dc23412e1736b84b894dae1bb6636b8bed90dae2d567d6b85d5975ae11d66d6b85bd935ae2ce2756b8538955ae175a656b85688e67a8ad755ab3cb5c7b6cb2d70ddb34b5c7cac92d716ab38b5c5caca2d708eb3356585ae1802416b8b759f9ae13d65e6b8f959b9ae2d564e6b8bb59d9ae1556566b8b38999ae14e2466b85ef9e9ae171a5a6badce9a9ae1a0a4a6b84829c9ae149e526b8fe7989ae2da23026a135c7a34f8d71f8d2e35d0bccd8d70d052635c2414e8d70a4f2a35c7f3cc8d777ab2235c5bacf0d71eeb2c35c7cacd0d70cab2435c396ce0d7175b2835d3eacc0d709652035c59e4ff570a792fd5c36c4df570c19040253eaedb561ff8bbd5d56acaf571edb33d5c276c8f570ddb3dd5c7cacb7570cab35d5c5aac9757172b39d5c2d6ca757095b31d5c23ac87570a9b3ed5d1aacbb574fcd36d5c5fe49b570db13ad5c30643cf155ab84b8996aec35645aba5559e6ae2e5659ab84559a6ae3e5649ab86559c6ae1cb651ab8bad95aaac357097120d5c226cfd570c9b2f55c7cacdd570cab2755c2d6ced57095b2b55d1aaccd5757b90ff251aae12e27aab84b296aae124a6aab9267859e295576f2b3955d12aca557176b3155c7dac85571f2b3e55c32acb9570b5b3655c256c99571ff93a55c2014a95709653255c306414f144ab86009e2ae12e258ab8fd89a2ae15a248ab8b689c2ae1a1250ab8fc0982ae124a40ab8f749fcae4c1a5f2bb6ce87f92de570c012795c25c4ee570d312b95c5cc4ce570d092395c7e04f65716c52d95c2ea4d6571fe52595c5be41931732b84b894cae10da632b8fff90cae2dda7d2b845e974ae197a6d2b84d1934ae1b46752b85d3954ae3f4e652b8fbf914ae3d3e792bac39964ae19fe692b85d0924ae1342712b86d0944ae99ea612b8ffd904ae100e7e2b8603978ae140e6e2b8509938ae1226762b8589958ae3e26662b8649918ae3e567a2b8655968ae2d566a2b84d5928ae1852722b8b42948ae1c26622b8689908ae2e267c2b8449970ae15266c2b8b95930ae1ad6742b8b75950ae16b6642b8bf5910ae1076782b845d960ae11d6682b854d920ae17b6702b86bd940ae2ea6602b86b9900ae1c167fcb856597f2e2e166fcb8fe593f2e12e677cb8fc595f2efb9667cb8f4691f2e3f1a7bcba17996f2ecb3a6bcb868292f2e120a73cb86e694f2e3f1e63cb85e790f2ed33a0d08bee5c25c4bb970bad36e5c59c49b970a713ae5d9ab4ab97411932e5c7d248b97611d3ce5c32c4b3976ce50ff25a72e180249cb84b89c72e10da51cb8b919872e3ffe41cbb3259fb2e3d025ecb8b309bb2e16c24ecb84709db2e1c1256cb848499b2e1c4e46cb85539eb2e2cce5acb86809ab2e12ce4acb85f69cb2e174252cb84d098b2e1b4242cba67a9f32e2ef65ccb847d9b32e14264ccb84899d32e162654cb8f899932e192644cb8f959e32e2d5658cb86149a32e1c2648cb86899c32e2e2650cb84499832e152640cb8fed9fd2e3e765f4b8b3d9bd2e170e4f4b8ba99dd2e1ae6574b870599d2e1596474b85159ed2e2e165b4b8fe59ad2e12e64b4b8fc59cd2e645e534baca598d2e2f5a434b8b669f52e2d2a5d4b85939b52e2f464d4bb8229d52e171a554badce9952e3cc6454b8b5e9e52e1b4a271caca5c5c8cd2971e8d24a5c7e34e29742f328a5c5a54c2970b2720a5c3694fc9770452f25c32d4dc9716bd2725c5b34ec9717a32b25c798c4e39664b8fff9192eb4967a4b85eb9af22b4970c013525c21b49497768b3925c38a4a49709293125c2ca484970b473e25c5b5cb8970d373625c26dc989717b73a25c2e84a89709a13225c368488974cf53c25d028cb0970a133425c244c90970b133825c7c4ca0970c933025c30a4809716853fc5c226cbf170c9b37c5c2a6c9f170e133bc5c344caf17171333c5c224c8f170a933dc5c7cacb7170cab35c5c5aac9717175339c5c35cca7170e0b31c5c2b2c8717170b3ec5c7f2cbb17097336c5c7e2c9b170b5b3ac5c261cab17095b32c5c241c8b1746a13cc5c7a34b3171f8d34c5c5e8c9317088338c5d0bcca3170d0530c5c2414831717573f45c235cbd171e793745c34949d170db105fc5da2e10da568b85f699a2e2ef6468b8fbd9ea2e11f65a8b867d9aa2e15f64a8b8f959ca2e1956528b8b5598a2e1356428b85d59f22e2ed65c8b844d9b22e3db64c8b8b3d9d22e2eb6548b86239922e13d6448b85c39e22e14b6588b86d59a22ede16488b86149c22ec6fa508bb3129822e3d1a408b8b429fc2ef6165f0ba5d98249ade1709712785c2334ee170ccd1ab455c2ed3e6670bacf991c2eb33a3294bd85c2e84b61709a13585c368496174cf53985c284ca61709133185c2c4c86171f133e85c324cba170e133685c344c9a1717133a85c224caa170a933285c5d4c8a170d733c85c382cb2170acb3485c7ccc9217170b3885c7f2ca21709733085c7e2c82174b653f05d9894bc176c393705d9bcc9c171fa53b05c3194ac170aa53305c5e8c8c1762f33d05c3414b41709053505dd02c941761f33905de02ca4171f8d3105c5f7c84171e8f3e05db02cb81773632cf95b02e2e464c0b87019e6e2e817)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75fba97d957ee15fe65fb8b7f917ee10ce79fb855f967ee16fe69fbb2bd927ee134271fb86d0947eebdf661fb8555907ee2d567efb98b391a82bdf70bff377dcc59c9df70bff3b7dd1a84adf716ab337dc23ac8df70a713d7dc59c4b5f76b6b357dc377c95f75011397dcf23c98f552fb84b898bee10da42fb86ba9f3eec1f65cfb84df9b3ee2eda4cfbb2bd9d3ee167254fb96bf993eec80244fb85d69e3ee2f5a58fbb9b59a3ee1b9a48fb86849c3ee199250fbbdec87f92c1f7086d207dd5924fef70b392fbdc22f4def70cbd27bdc7cfceef7096d2bbdd61cccef72d7f23bdd95ecf6f764012dbdc7fecd6f7080725bdc301ce6f7736b29bdc7cacc6f70cab21bdc5aacfaf7172b2ebdc35acdaf717eb26bdc20eceaf708bb2abdc23acfb95657b8b75915ee13d6797b8f95965ee2d56697b8bb5925ee110e717b8555945eef8f6617b8b42905ee17fe7e7b8538979ee2ce26e7bbd3d939eec242767bb63d959ee16fe667b8f7f919ee62ce41e0bd3ddb1ecb4f70bff353dc2bfc94f70867393dc2684a4f70da1313dcf23c84f74c7b06ef5f1ee13ca5c7b85f29c6a2d8f70b3938d4531ee1802747b85ff951ee10ce647b99c0911eeb6d6787b8682961ee120a687b8427921eec4d617ceb83dc2574a0f70bff303dc7ffc80f772db3fddc2bfcbf7716ff37ddc219c9f770c673bddc5adcaf77086f33ddc307c8f770abf3dddc5afcb7770b7f35ddc267c97770ba139ddc2684a7770da131ddd33d487770a133eddc244cbb770b1336ddc7c4c9b770c933addc30a4ab77168532ddc384c8b770d133cddc5c4cb377089334ddc2a4c9377175338ddc5f4ca3770d7330ddc37cc83770e0b3f5dc2b2cbd770a33375dc5c2c9d770dd33b5dc7f2cad770973335dc7e2c8d7761493d5ddececb5771ee3355dc2f94957717e3395dddecca57717a3315dc261c85770d873e5dc2e1cb9771f87365dc7cac99770cab3a5dc5aaca9770bab325dc5dac8977089b3c5dc5d6cb1770aab345dc37ac9177473b385dc7a34a1771f8d305dc38fc81770ddf3f9dd0bccbe770aa5379dc34149e7709053b9dc213cae7717cf339dd486c9f99473b85ff9a4eaf677086d2d9dc2ffcd6775d3b259dc7bfce6770ddd299dc30f4c6770e4d219dc2fb4fa77316714c0574ee17fe6d3b9917934eecdb6753ba9ed954ee9276653ba350914ee2d56793b8555964ee11d6693bb35691b6a92771e71389dc25c4a2770bff309dc7a3482771f8d3f1dd0bccbc770e3f371dc377c9c770d5f3b1dc2a94ac770da5331dc34148c7709053d1dc213cb47717cf351dd486c9477783b391dc5b34a4770dcd311dc3424847708493e1dc2bc4b877643b361dc7cac9877176b3a1dc7ec4a8770a511486590ee130e443b842397b6af0775fdb2c1dc7ec4d077176b241dc23ace0771f2b281dc5aacc0770987201dc25ecffb7312106d657f6e18026fdb84b893f6e15a277db8b6895f6e1a1267db849291f6e1a5a7bdb86d696f6e2cf66bdb8f9592f6e2e5673db840d8bad2a7b70bff31edc5bac87b71eeb3eedc37acbbb71f2b36edc32ac9bb70bab3aedc59ecabb70c4732edc7e1c8bb74f013cedc7a34b3b71f8d34edd0bcc93b70ddf38edc2414a3b717cf30edd7b6c83b70dad3f6dcc4841abd5edb8b919bb6e195a4edb8bd19db6e3cc656db869296d8acdb70bff18b351b6e2f9e7adb848296b6eb6d60ddeb56dc5aac1bb54adb9e67825c2e5b71fff296dc304cc5b71edd216dc7f74f9b70e3d2e6dc2ce4d9b7655b266dc35d4e9b7089f2a6dc327cc9b71e9f226dc367cf1b70b9f2c6dc289cd1b70e27246dc2f5ce1b70d2f286dc35bcc1b7179f206dccc04feb74cf52fadc5decdeb708fb27adc2beceeb71f2b2badc5aacceb70bab23adc30a4f6b716852dadc5dacd6b7089b25adc7b6ce6b709eb29adc36acc6b7755b21adc3414fab709052eadc323cdab71f4f26addbcac8955755b8fff9556eb6d6171eb2adc30048ab7086d3cadc7ffcb2b779eb34adc305492b70e1538adc7f1ca2b70c2730adc38bc82b70d6f3f2dc5bbcbcb71eef372dc7fbc9cb70e1f3b2dc247cacb71f01332dc347c8cb70ba13d2dc2684b4b70da1352dd33d494b70a13392dc244ca4b70b13312dc7c4c84b70c933e2dc30a4b8b71685362dc384c98b70d133a2dc5c4ca8b70893322dc2a4c88b717533c2dc5f4cb0b70d73342dc37cc90b70e0b382dc2b2ca0b70a2b302dc334c80b70a333fcdc5c2cbf370dd337cdc7f2c9f3709733bcdc7e2caf37614933cdcc8bc8f3755eb3dcdc2ae4b737769b35cdc5bac97370deb39cdc7caca7370bab31cdc21ac87371edb3ecdc7cecbb371f8736cdc5e8c9b37659b3acdc5d3cab37090522f55966e1a4a459b8ff29e66e128a599b8fb79a66e2e46499b8f889c66e3fca519b8b629866e17c2419b8bd19fa6e75665e9b855a9ba6e3cc64e9b8b6698c6aed3709712b4dd6faccd371e8d234dc7e34f53742f32d4dc23bcd5371f6f254dc2a94e5370da5294dc2414c537174f214dd486cf937431b2e4dc7ec4d937176b264dc7dace93708eb2a4dc7cacc9370cab224dc5aacf13709872c4dc31acd13708bb244dc376ce137097b284dd7c6cc1370d09204dcc444fe3769f30bd157c6e3ce26f1b84b893c6e2e46771b8f8895c6e1092671b8b7891c6e15e27b1b871896c6e92366b1b85f092c6e2f46731b855a94c6e3cc6631b8b5e89c7286371e713e8dc25c4ba370a51368dc2b449a370d093a8dc2124aa370af1328dc38c48a37761b3c8dd246cb2371689348dc7b8414ed491b8b919c46e2d9a511b8f669846e1b5a411b85519f86e2f9a5e1b84c19b86e121a4e1b8fba85f0aec371e7b2b0dc32accc370c6b230dc22ecf4374a632d0dc29dcd4373ab3250ddc194e43716cd0b445486e3ce2621b84b89086e3f5a7c1b8b919706e13a26c1b86989306e1a12741b85849506e15e2641b84689106e8036781b8b619606e1a06681b87019206e2cda701b85519406e132a601b8fe682c3280371fad3ff5c5f0cbfd70b8337f5c59b49fd7) (ReplayFast.packedGroup 6 0x17673d73d8f0c2f6d5ae785539ab9ebb867c62a573d8b9ce5cf0c972973d2ecc18bd62e7aee190b9e1cae62f2be73c7ffcb9cf089f3673c389c99cf0a173a73c2f5ca9cf0d6f3273c5e7c89cf1f1f3c73c5c7cb1cf5f673473c38e491cf17f73873c2c7ca1cf09753073df8a481cf264b3fb3c972cb2cd5f678fff9bd9e163e4f6784ba9dd9efc525767932599d9e4b964767acb39ed9e2fee5b67a6b39ad9ef2ce4b679b779cd9e171653678b8998d9e1ba643678fe59f59ec2925d6799179b59e4b7e4908a6b3c7ffceacf0d052ab3c2414cacf0c8f22b3cdf5c3e9d79678fff9059ab2cf0cfd34b3c301c92cf7c0d38b3c5aaca2cf16e930b3c2a6c3d314167b699859dafccf1fff39945799ed4e60870b733c34249ccf46212fd95d99e1802566784b89999e2ce24667b6e6829c2f4cf0b8d04575699e18026a6784369299e142a7267870a9499e184e6466b133c5bf484cf16673e33c315cb8cf09b73633c387c98cf4bb305af5d19e10025467a2a49de8ac8cf176f2233cee44af417867a5d98797ab0cf1fad3433c5c8c90cf0bff3833c7ffca0cf1ea13033d8c9c80cf0b3d3fd3c5cf4bf4f1f3d37d3c369c9f4f17a73bd3c365caf4f08b733d3c2ebc8f4f17ef3dd3c22fcb74f0d7f35d3c5dfc974f0a6d39d3c5a7ca74f0c1331d3c35d4874f0c293ed3c5fa4bb4f0b3936d3c5a149b4f53273ad3c2574ab4f330132d3c7b748b4f0e3d3cd3c5decb34f1f7b34d3c23ec934f0cfb38d3c2beca34f298130d3c23fc834f09a13f53d33d4bd4f1f2b3753c32ac9d4f16ab3b53c26acad4f0bab3353c7a348d4f1f8d3d53c284cb54f09133553c5dac954f089b3953c7b6ca54f175b3153c5c1c854f0c473e53c27acb94f0b873653c296c994f0dab3a53c30fca94f1edf3253c384c894f0d133c53c5e8cb14f0acb3453c7ccc914f0c733853d5c2ca14f178f3053c22e4814f17033f93c3414be4f0a233793c208c9e4f09a53b93c2994ae4f16833393c7e0c8e4f08e93d93c373cb64f0ad93593c3494964f0a0f3993c33a42ff15327988b9c612c64f17a12193c3954fa4f4d732e93dc1ecda4f09712693c2ffcea4f1fff2a93c2ac4ca4f0c292293db89cf24f08cd2c93c3334d24f0d372493c7bbce24f0cbf2893c5afcc24f0bbf2093c327cfc4f0c132f13c35d4f5a16e2785ff9389e8c0e7627b0139589e13ca662785f29189e18267a278bf19689eef666a27857f9289e2dfe722784339489e18ce62278b5b9089e10de7c27855f9709e16fe6c278bd19309e791e7427a67a9509e130e64278f959109e1bbe7827844d9609eb6d6682786829209e120a702784279409e6c9e17ceb013c2ffc804f1fff3fe3d231cbf8f089f37e3c7a7c9f8f099f3be3c367caf8f0b9f33e3c289c8f8f0e273de3c2f5cb78f0d2f35e3d33d4978f5c0739e3c3684a78f168531e3c2ce4878f0a133ee3c244cbb8f0b1336e3c324c9b8f1e8d3ae3c3934ab8f1f8d32e3c384c8b8f0d133ce3c5c4cb38f0a9334e3c5e7c938f1f1f38e3c5c7ca38f175330e3c37cc838f0e0b3f63c2b2cbd8f0a333763c5c2c9d8f0dd33b63c7f2cad8f1f8b3363cf23c8d8f61493d63cc8bcb58f46053563c2a94958f0d053963c2414a58f0b1f3163c323c858f1f4f3e63c25d4b98f69073663cd93c998f44a93a63d486ca98f0c9b3263c7ec4898f0cab3c63c2b44b18f5fdb3463c29ec179948c785ff9c31e818e50c784379831e1aea7806a063c5a14fe8f17232fa3c2ffcde8f658727a3c2bfcee8f16ff2ba3c219cce8f0c6723a3c5adcf68f0abf2da3c2dfcd68f4cf525a3d701ce68f09a129a3c3684c68f0a1321a3c244cfa8f0b132ea3c324cda8f1e8d26a3c3934ea8f1f8d2aa3c384cca8f0d1322a3c5c4cf28f0a932ca3c7bfcd28f0e3f24a3c377ce28f175328a3c24ccc28f0bb320a3c37ccfc8f0e0b2f23c352cdc8f0acb2723c28acec8f0a332b23c5c2ccc8f0b2b2323c374cf48f1fcb2d23c7e2cd48f3c8f2523d8524e48f322f2923d1814c48f1fa52123c2a94f88f0da52e23c3414d88f09052623c357ce88f084f2a23c5f3cc88f16752223dfe1cf08f0d392c23c33dcd08f090f2423d638ce08f16c32823c2e0cc08f09832023d4b8c15457f87860097e1e12e26f87b48393e1e89527787a93995e1e6c9e6787a90d91e1e11367b87854d96e1e3f626b878f9592e1e2d5673878b6894e1e15a26387840d90e1e19767d8784c39761e1bb66d878fc09361e1a1275878bd19561e124a4a9cb2c3c2ce48b0f0d753cc3d461cb30f7e8734c3c2d1c930f0cb738c3c36dcb50951878b309861e3f4e41878f3396a12fd0f1e712f43c25c4dd0f5c072743c7a34ed0f0e4d2b43c7e34cd0f7e072343d981cf50f16fd2d43c299cd50f09bf2543c2f7ce50f0dff2943c24fcc50f4cf52143cf23cf90f0da12e43c284cd90f09132643c2c4ce90f0c932a43d6dacc90f0e132243c344cf10f17132c43c2a4cd10f08652443c3194e10f0aa52843c3694c10f0d052043c2414fe0f17532f83c5f4cde0f0df32783c382cee0f0acb2b83c28ccce0f170b2383c374cf60f1fcb2d83c7e2cd60f0a4f2583c7f3ce60f44a92983c5d7cc60f69072183d486cfa0f1fb12e83c2944da0f0ad12683d7f6cea0f0d092a83c5b34ca0f08492283c2bc4f20f16892c83c7b842ded69078b759241e13d671078f959441e2d566107844d9041e15563626bf03c21b4bc0f0ba73703c7dfc9c0f096d3b03dccacac0f3c8f067f5981ebe165a84a303c2ffcf40f1fff2d03c7f1cd40f0e2f2503c35bce40f1fef2903c307cc40f091f2103c35d4f80f0c1339395701e17fe6c078fff9301ed00e740786979501e10de640786ba9101e18267807859c9601e2d0a4764b403c2ffc900f1fff3803d5feca00f0b473003c2f5c800f0cb73ffdc5adcbff70db737fdc35d49ff70c133bfdc2ce4b50957fb85ff99fee3ffe47fba5fd9efee133e5bfb86099afee2d0a60e8a5fdc2ffce7f7168529fdd37ecc7f70be521fdc304cfbf717e32efdc5bfcdbf70b7f32f4537ee17fe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f778bf697dde162a6f7785f693dde2daa77778b7495dde1b2a6777841c91dde1c027b77848895722b6ef099506ce5adde10024b778f389cdde2e465377858a98dde143a43778b6a9f5de18c65d7784319b5de1b2a4d778f329d5de1bea55778700995de178a5c54a2bbc2ffcf2ef6d33067b565de100269778600925de3f5a71778436945de17fe61778b41905de17067e778fc1979de2cda6e778be7939de2fda7677858a959de17da66778b6a919de13d27a7786ca969dee04a6a778700929de2e6255c8b93bc2ffca4ef098b313bc2e2c84ef0e133e3bc5c4cb8ef0acb363bc374c98ef1fcb3a3bd8524a8ef322f323bdf6dcb76d4477b83b9e1defb6e5877a1db9a1de19664877b6129aedae0ef6149283bde264c0ef0b8339aa501de14267fb7858997ede19266fb7870993ede2e2677b7854995ede159667b78fe591ede3f167bb799179bdcab76f4b1706ef5aede2d664bb7ac149cede112653b785c198ede13960c22a1dbc2ffc966d7db78b91976de3cc66db78f91936de13c675b784c1956dec0c665b7ad99916de184679b78565966de2d9669b78f65926de1c2671b78689946de2e2661b78509906de14a67eb78f6997ade3d666eb7858593ade131676b78fa595ade179666b7869591ade2f667ab7848596ade10966ab785a592ade3de672b7a3cb94ade14ea62b7a79b90ade13ca7cb785f29d2dab96f0d2d365bc3444996f0d3105645d2de2ffe54b78fff992de2fd244b7b79b9e2de182658b7863f9a2de3cfe48b784d39c2de3d2e50b78b9b982de135e40b786f79fcde167e5f37a24e82a7ade6f0bff3cab53cde17fe7737b19b95cde2fd26737859c91cde1a727b37848796cdec9ae6b37841287992966f1fe9399bc2064a66f7467067b58cde12e2433785ff9f4de2ffe5d378fff9b4de2fd24d37a89b9d4ded46e55378704994de1212453787139e4de134e59378fd39a4de18ce49378f339c4dec5460d26a89bc2ffcc26f17ff209bc7ffcfc6f08172f1bc38bcdc6f0d6f271bc7bbcec6f0def2b1bc7fbccc6f0c1f231bc247cf46f5dc32d1bc30a4b4cd6a378b42928de1802723784b8948de17fe62378bff908de3ffe7c37a01b970de1b026c378fc8930de10a274378604950de14126437850b910de3d2e783785cb960de3f2e6837852b920debb867037b512940de18526037af338cc02806f0bff3febc5ffcbfaf1fff37ebd955c9faf08253bebc7994afaf094533ebd375c8faf43d73debc31fcb7af0a7f35ebc79fc97af173739ebc26bca7af0b3f31ebdb274153d43d784579f75e3ffe5dd78b8f9b75e17be45d6a6ebc2ffcebaf1fff2aebdb65ccbaf0bbd246b5175e10da79d7b26b9675eafca69d78fee9275e85ae71d7845e9475e197a61d784d19075eb0e67ed78ffd97b5e100e6ed7850393b5e185276d78f9595b5e195666d784d591b5e2dd67ad7865d96b5e2fd66ad7841d92b5e117672d785ed94b5e1af662d7a57287f9285af09713e6bdf70cb9af5dc3366bc233499af0ccd3a6bc34dca9af76830f565935e17fe44d78fff9e35eeaae58d785de9a35e1bbe48d784009c35e3ce250d78fd69835ee02e40d7863e9fd5e2cda5f57858a9bd5e1a064f578b6a9dd5e143a575786ca99d5e1c02475786209ed5e1c825b57b7519ad5e15120df4a5abd5e84e6af46a129abc59ecc6af16ab21abc7cacfaaf0aab2eabc23acdaaf16eb26abc972ccd59755785ff9555eda660ddeb2abc2ffc8aaf61573cabd3884b2af6d9706ef5a55e2d6249578f589c55e17a251578be894acac2af17ff20abc7ffcfcaf46572f2bc31fcdcaf1e7f272bc5cdcecaf09af2b2bc2cfcccaf619d054f5195e3ffe7a57b12b9695e2dae6a5786979295e2f5e72578b379495e576257e4b12bd315c84af63b33e2bdb65cb8af0bdf362bc277c88ad4c578b7b9d15ea0ae5457b1b29915e11ee44578fff9e15e9f2e5857864f9a15e17ae4857a6e49c15e185261e6a82bd7e5cc0af0e0f202bc2f3cff2f0e252dcb57e5e3ffe6f978b3b93e5e12e27797bee195e5e199a6797a7de8297a8f2f1e913dcbd63d42d215b9784369ae5e157a4b97ac399ce5e1c1e539785e798e5e3ff6439786749f65e3e565d978bcd82f62db2f6d3326cbc2e64eb2f71972acbc7994cb2f6ad122cbc3094f32f0b152ccbc91d4d32f16d524cbc36541421719784009465e3ce261978fa29065ed9a27e97857897a5e132a6e978fe693a5e2daa7697858695a5e2e2a2956b34bc7eb48d2f17ff3d4bc7ffcb52f6517354bd9c5c952f65a3394bc5c4ca52f1f53314bc2ccc852f0d0b3e4bc7b2cb92f4b17364bc5e94992f322f3a4bc378ca92f0bcb324bc20ac892f0e133c4bc224cb12f0bb3344bc2a2c912f0db3384bc2e64a12f0d59304bc2564812f16e13f8bc7b84be2f09a9378bc27349e2f08d13b8bc2074ae2f0c1d06fa59c5e194a471784d29ec5ec62e5b178b899ac5e3d964b1785119cc5e1846531785c19668ac62f0801218bc79c4fa2f09b32e8bc7eccda2f0b99268bdb58cea2f0d592a8bc35c4c42d651784009145e3ce279178b919645e2e06691786a29245ee82e711784d29445e1446611785659045e2d967e178f659785e1c266e1786899385e2e2676178f599585e179666178bd99185e1c567a1785cc9685e15466a178b319285edac6721786ac9485e3d9a621785249085e18927c178b709705e1c026c1796a99305e14423592ba0bded34a82f65a3320bcc8bc882f17133c0bc7b2cb02f0823340bc2e0c902f1f8327145c05e100250178f389805e13c6401784c19ff9e104a5fe786119bf9ef1324fe7ad999df9e159657e78b6599f9e3d9647e787099ef9e1a265be78b899af9e3da64be78f599cf9e10e653e7869598f9e121643e78f799f79e1b325de78fb19b79e3cca4de78f6c9d79e15b255e787249979e3f8245e785789e79e1c0259e785a89a79e151249e78b8a9c79e2daa51e78bfa85bd2c3cf7ce720f3c35d4fdcf5ae72f73ddb9cddcf09372773c5bbc95cd76e7b37395b9ebb860d1eb373d2b9c8dcf) (ReplayFast.packedGroup 6 0xd2f36b7c35bc9adf1f1f3ab7c2c7caadf1f8d32b7c25d49b91456f86ba9e5bea26e596faf379a5be147e496f84af9c5beb0e6516f8fc6985be185a416f86149f9be9bd20a06af37c25c4dcdf5dc32737dc9bcecdf0c452b37c2914ccdf0caf2337c5cbcf4df0c2d2d37c5a14d4df0c292537d08a41759726f8600949befb86626fb512909be3d027c6f8f93971be1a4e6c6f9980931be1852746f8616951be66ea177ab237c300488df09713c37c7ffcb0df0d813437c2e0490df1f913837c2144a0df0c093037c285c80df0b973fd7c245cbf5f1e7537d7da8949f5f66833bd7c5a14a06d57af860099ebe12e247af85ff9eebe2ffe5baf8fff9aebe17ea4bafa03b9cebe99ea53afa00798ebedd5e43af86c09f6be17025daf8fc89b6be10a24daf86049d6be141255af850b996be3d2e45af85cb9e6be3f2e59af852b9a6be122e49af8f3a9c6be182651af8614986bebb8641af859c9fabe2d0a5eafb01b9a892dd5f0bff2757c5ffced5f1fff2b57df2bccd5f0e2f2357c35bcf55f1eef2d57c37bcd55f1fef2557c307ce55f091f2957c5dbcc55f1e752157c304cf46d7caf85ff972be2ffe6caf8fff932bea15e74af863f952be14fe64af8f3f912be134e78af8b9b962be135e68af859f922be153e70af859c9b272a15f0bff3057c7ffc815f4b2f3f97c5f1cbe5f16d73797c34bc9e5f17af3b97c21bcae5f166f3397c35d48e5f0c133d97c30a4b65f0b393597c5a1486f94b2fa0679ccbe1826532f84b898cbe3ffe432f8bf49f4be16725d2fbc979b4be12124d2f87139d4be3f4e552f8f33994be1a4e452f86ba9918af25f16852c97c7eb4d25f59cf2497c2f7ce25f5d332897df6dcc25f442f2097cc8bcfc5f0de32f17c2f2cdc5f17cb2717c7f2cec5f0e132b17c344ccc5f17132317c37ccf45f0e0b2d17c2a2cd45f0acb2517c5c2ce45f0e4b2917c232cc45f0b8b2117d30bcf85f08232e17c2e0cd85f4f8f0b36530be1002742facd1950be132a642fa0c799e3a885f17233c17d2c5cb05f0acb3417c7b2c905f09cb3817c384ca05f17133017c224c805f098b3fe7c292cbf9f1f4b37e7c2f2c9f9f0b533be7c7fccaf9f0aa333e7c20048f9f4dcf3de7c2654b79f678f35e7c5b54979f171539e7c3804a79f1fc131e7c3084879f0c913ee7c5bdcbb9f1ee136e7cd64c48e94dcf8fd69d73e2cda55cfbce79973e2dee45cf8f5e99a5af39f6d330b7b5673e3ffe69cfa0e79273eed9e71cf85eb9473e196e61cf86ba9f70a839f1fff3f67c32fcbd9f0c9f3767c35d49d9f42d72bf25db3e3ffe56cfad6799b3e3d3e46cf858f9eb3e12ea4856ad67c25c4d59f086d2567c35d4e59f7dc32967c22f4c59f0cbd2167c25b4f99f0b6d2e67c257cd99f58732667c7fece99f08072a67c7cacc99f0cab2267c5bacf19f0a3b2c67c32ecd19f083b2467c22ece19f46e52867c3424c19f0dcd32ce5033e17fe7f4f8fff97d3e2dfe6f4f863393d3e2d6e774f8b5f95d3e16fe674f84cf91d3e1abe7b4fa23b96d3e2cea6b4f861492d3e2d0a734fb93b94d3e869e634fae998377a869f08013ea7c7eb4ba9f172336a7c2ffc9a9f7db73aa7d4e3caa9f424f32a7c377c8a9f4b173ca7c2b2cb29f16cb34a7c272c929f0e1338a7c344ca29f089330a7c292c829f1f4b3f27c2f2cbc9f084b3727c7fcc9c9f678f3b27c2a8cac9f166d3327d668c8c9f0b153d27c5b54b49f0d953527c3804949f524f3927c5aa49c41524f850e9893e3d7a4e20a127c7eb4f89f0bff2e27cc8bcd89f0de32627c2f2ce89f17cb2a27c7f2cc89f0ddf2227c384cf09f0d132c27c5c4cd09f0df32427c382ce09f0a8b2827c392cc09f08cb2027d9e3cff1f166d2fc7ca574df1f59a327c7c2c54ef1f4b332bc7c20342da9678f85ff91e3e132a7b8f85c196e3e2daa6b8fadbb92e3e2e2a738f9369879f2a71f080131c7c2ffc871f590f3ec7d6cccbb1f768f36c7cc8bc9b1f0bcb3ac7c5f2cab1f1fcb32c7c377c8b1f0e133cc7c344cb31f171334c7c2b2c931f170b38c7ca574a31f082330c7c2654831f16d53f47c5c54bd1f08f53747c38049d1f0c2129315da3e1002568f8b9199a3e17fe468f86119ea3e15965a8f8b659aa3e3d964a8f87099ca3e1a26528f8b8998a3e3da6428f8b999f23e16165c8f85e59b23e12164c8f84259d23e3de6548f85519923ef61e448f84ca9e23e2daa588fa3879a23e1bbe488f8b8a9c23e1c02508f85e09823e409a408f86109fc3e16d25f0f84879bc3e161a4f0f8be79dc3e2f9a570fa5ab99c3e1c4a3c32a387c7d94b41d7b0f8fd696c3e17fe6b0f8b3692c3e1406730f86ef94c3e1002630f8b9190c3e162a7d0fb5079743e2daa6d0fb5bb9343e1b2a750f87009543e3ed2650f87209143e1b8a790fa512837d2b21f1fad3487c2e0c921f1f833887c59b4a21f460f3087c2ffc821f09a53f07cc8bcbc1f0cc33707c5f2c9c1f0ddf3b07c344cac1f78933307c7ccc2ed1460f85ff9e83ed41e0ddead07c2f94d81d6a0fa58b9283e162a720f85659483e1396620f87099083e11267c0f8b999703e3fe674f6b607c5f8c981f17a33a07c261ca81f0d873207c2e1c881f1f2b3c07c32acb01f16ab3407c226c901f1f9b3807c5d6ca01f0aab3007c23ece7ed400f84009ffde1b925ff7a8599bfded9664ff7b4ab9dfde2d6257f78f5899fde1c2647f785e89efde2fa25bf786f99afde15964bf7b75983802e7ef1fad29fbc21b4c7ef172321fbc2ffcfbef25cb2efbc377cdbef5d3326fbdf6dcebef4b172afbc2b2ccbef16cb22fbc7b2cf3ef09cb2cfbc384cd3ef0d1324fbc5c4ce3ef089328fbc7b4cc3ef173320fbc292cfdef1f4b2f7bc2f2cddef090b277bc212cedef1ef32b7bc7fcccdef0aa3237bc380cf5ef59772d7bd93dcd5ef0c69257bc7a64e5ef0c99297bc5ca4c5ef0b1d217bc2fb4f9ef1e9d2e7bc59b4d9ef0b15267bdaddce9ef16d52a7bc365411d164f78400913de180278f78fd6963de10da68f785ff923de8aee70f78487943de3cfa60f7adbb903de2cda)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff353fcdbbc94ff098b393fc362ca4ff0b8b313fc5e2c84ff1f8b3e3fc384cb8ff0d13363fc5c4c98ff08933a3fc2a4ca8ff0953323fc5d4c88ff0ad33c3fc5f4cb0ff0933343fc2ecc90ff16f3383fc382ca0ff0a8b303fc352c80ff0acb3fdfc364cbf7f1f3337dfc31cc9f7f0af33bdfc5c2caf7f08cb33dfc2cac8f7f0dd33ddfc26ccb77f1fcb35dfc282c977f0c9339dfdcecca77f0d5d31dfc7d74877f0cf73edfc24e4bb7f730127585b6fe17fe4dbfa41f9d6fe149a55bfa49f996fe12ba45bf856e9e6fe6dde59bf84c59a6fe171649bf8fc59c6fe1c2651bf8b89986fe152641bf85699fafe1ba65ebf8fe59bafe19264ebfb0a49dafe645e56bfa35f99afe2d0a7abea35fc2ffcb93d7abf861496afee6024908b55fc25c4957f0c13395fd32fca57f0ccd315fc2e8c857f0cbf3e5fc2efcb97f1ff1365fc2ce459714cbfa45f9d2fe2cde54bf872a992fee6ca44bf859c9e2fed17e58bf84ae9edf2d17f57af3fb7522fe9a7e70bfbf9f942febbd260bf872a902feaf5e501ebf9fc2574be7f36ef379fc2ce49e7f098b3b9fc2e2cae7f0e13339fc5c4c8e7f0ad33d9fc374cb67f6149359fd77a4967f533f399fd157c19f9533f8fc698cfe127e433fb9d99f4fe18525d3f8b429b4fedd224908a69fd18fcea7f4bb32a9fc2ce4ca7f7b7d229fc2574f27f0a4d2c9fd24fcd27f0939047b524feaf5e7b1eb89fc2ffca27f17ff309fc31fc827f0a7f3f1fc79fcbc7f09af371fc2cfccfbd4e3f85ff9d8fe2ffe563f8b3a998fe3cea0a7ea31fc2ffcf47f5a5f2d1fdf57cd47f6fdf251fc2794e47f0be5291fc5f94c47f703f211fc304cf87f17e32e1fc38fcd87f17a3261fc2e1ce87f16ab2a1fc23ecc87f6b69221fc2574f07f70df2c1fc2ffcd07f57af241fc24e419ed703f85ff940fe2ffe603f853f900fe8fbe7fdf84be97f7ec73e3300b7efc2ffc9fbf17ff3befd6f7cafbf0a7f33efc2ce4c33947dfb7669ef7e1272739eadefc2ffcd7bf662525efdb0f4e7bf0e3f29efdd37cc7bf0a3921efc2994fbbf16a52eefc2e94dbbf4b5f26efc2ffcebbf095d2aefc30a4cbbf168522efd2d5cf3bf46a12cefd5e84d3bf17cf24efc5aace3bf167b28efc377cc3bf1f8320efd3dacfdbf0aab2f6fc23acddbf0a9b276fc7cacedbf3afd2b6fc5b2ccdbf25cb236fc59c4f5bf16eb2d6fc344cd5bf0a71256fc2944e5bf0b73296fc2744c5bf6b6b216fc33e4f9bf084f2e6fc31a4d9bf1703266fd82a4137174dfb5af9537e1bca64df8b729137e8d4278df8b559637e155668df869d9237ec6be50deb86fd11cc10d950dfbb669837eaf5e40df856e9fd7e6dde5f5f84c59bd7e17164f5f87099dd7e2e26575f856999d7e1ba6475fb0a49ed7ee7665b5fb74899922d6bf635f25afc30a4e6bf57a129afc5a145afd635f84ae90d7e1caa57aebeafc2ffcbabf17ff36afc2dfc9abf0c7f3aafc304caabf455f32afc2ce4b0e5455f84b89e57e3ff6595f85039a57edcbe495f8f959c57e1356515f86969857e2dd6415f86bd9f97e1a125e5fb61c99082dcbf1ffb272fc281cecbf1f2b2b2fc26acccbf16eb232fc35ecf4bf6c3905d65697e17fe6a5f8bff9297e17ea725faacf9497e1472625f871c9097e12727c5fba2f9717e16fe6c5f863f9317e1826716eba2fc25c4a8bf0bff322fc5ffc88bf739f3c2fc29fcb0bf090f342fc30b490bf491f382fc7d94a0bf17e5302fc5f8c80bf29953fcfc5e8cbf3f098737cfc361c9f3f1f2b3bcfc32acaf3f167b33cfc306c8f3f09ad3dcfc3734b73f0d0935cfc3444973f0b3105645ce7e2ffe539fbc4f87ddac73f177b21cfc23ecfb3f1f2b2ecfc5aacdb3f1ffb26cfc2e1ceb3f6c55047e5567e17fe659f8bff9167e933e799f86169667e18fe699fb94f829fa933f086d38cfc2ffca33f17ff30cfdaa7c833f0cbd3f4fc2dfcbd3f0c7f374fc304c9d3f7b1f3b4fc2e54ad3f0bb5334fc32ec8d3f2c453d4fc7cacb53f17c936845aa7ec53e4a9fbc4f9ca7edd9a529f849e9ec7ac53f0bff214fc5ffcf93f691f053f5727e3d626c9f8b589327e1bbe749f84009527e3ce2649f84a89127e1aa24664bc4fc304cd879589f85ff9a27e2ffe489f8fff9c27e3d42509fb1939827e18fe409f853f9fc7e3cfe5f1f84d39bc7e3d2e4f1f8b9b9dc7e135e571f86f799c7e167e471fb71682a7af63f0bff2d8fc5ffcd63f1fff258fda87ce63f16ff298fc319cc63f1f97218fc5adcfa3f086f2e8fc307cda3f16bf268fc2dfcea3f0a7f2a8fc267cca3f0e3f228fc357cf23f16752c8fc7e34d23f411f248fc30a4e23f1685288fd5e84c23f5cef23505047e13ca7e1f8bf29787e2fc66e1f94ca9387e2f46761f84c39587e170e661f8f959187e2d567a1f8bb59687e155644eeb50fc5ffc943f1fff390fd607ca43f0be3310fc304c843f0c7f3e0fc79fcb83f09a7360fc7a5c983f17373a0fc26bca83f0def320fc2cfc883f0a9f3c0fd39f4dd99581f8bff9a07ea03e481f8f3f9c07e167248eea80fc25c4c03f086d200fc7ffcffdf1f112ff7d07bcdfdf08cd27f7c3334efdf0acd2bf7c5a9ccfdf0d3723f7c7bbcf7df0cbf2df7c2efcd7df0df125f7c327ce7df1fdf29f7c297cc7df0d7521f7c7e34fbdf1ead2ef7c59ecdbdf1e7b26f7c7cacebdf0cab2af7c32eccbdf177b22f7c31acf3df08bb2cf7d44a4d3df0bed24f7c5ef4e3df08b528f7c5ad4c3df0a9505f0507be10da7eef8fff97bbed1de6eef8f7693bbe13da76ef8f5195bbe3cce66ef852b91bbe173e7aef849f96bbe2ebe6aef86ba92bbe185a72ef8fc694bbe185262ef8b4290bbe175a7cefa439973be2cf66cef8b55933be3e5674ef8555953be11d664ef8b75913be4b967666bc77c7cecb1df31cf37ce5a3be16724b6ea477c5ffce1df1fff2877c31fcc1df09a72077c7a5c9cad7f6f84b897dbe3ffe6f6fa5b793dbe199a776f869b95dbe3dde676f865f91dbe3fe27b6f864f96dbe14be6b6f86ba8ead296df1fff39b7d91bca6df456f31b7c7a7c86df0e273eb7c2f5cbadf) (ReplayFast.packedGroup 6 0xb34157a0e5d059e8325cb47a0ce29dee8369075ba0c2a6dae836adb30d565d062e56e7418455a9d061556c7418f95a1d061956fb418b55aed061136db41872da6d062eb6eb4184f5aad064fcecb41a355a2d065056f341869887fe366836c6b69a0c2ec5268325cb71a0c3465468308ab61a0c201506830cab0bad7f507da82bd4186e3b75063f8e9d4185d397c2bda8357e556a0c24f59a83513746a0ed505ea8317af2ee16d5063f1a76ceeaa0c2ffd2a8317ff72a0c7ffd5281a54185ffb15062ffe85418fffbe5070d02b9418502b65061a0a99418482ba5078282a941863fb250614fe89418f3fbc5063d4eb14184d3b45063d2e91418b9bb8506135ea14186f79a2bb82830bff40a0c7ffdfc8381815f20e5905bc830c9f4f20c7a7ddc83099f5720c2e7d9c830e274720c2f5dec830d2f5b20c35bdac830c133f33659061802e64184b8a990617fec641ee20a19063d02fa4184c0ae9061c12da418484a69063f4eea418633aa9063cceca4186baa29061826f241859cac906b70ad2418614a49066602e2418bbda890611f6c2418f95a09062d56fc418b3daf106170e6ce8ee20c300538830bff7620cb59d5883a4416620c5e0518830b477a20c5b5d68830d376a20c32dd288316b77220c36dcf13da44185ffb11073f0284418b7fbe10610deb841860fb61062d7e984185bfba106109ea8418be7b210618528841c1c0bc1069e02b041fd40b4106130e904185c3b81063f0ea0418f95b01062d56804185d5bfe062ed6bf818555b7e061bd6cd80cfc0c3005df03097157c0c21b59f030c1347c0c2ce5ef038d815bc0c7bb5af0316a34bc0c7a8dcf030a4f53c0c7f3d8f030c2943c0c5d7df70383815dc0c2eb5b70317ad4dc0c34b5d7030dcd55c0c3425970316eb45c0c27ade7031f2b59c0c5aada703176b49c0c2aadc70325cb51c0c59c58703626b053860e062cf6fd8184bdaf6063e56dd818b55a76062e56ed818b75ab60611d6cd8192e592b6b1b03e5817ac0c371d6b031fc76ac0c329d2b030ba7788079606afcaa581849eb16073302858184d1be6061b46b981ac39b66068abe095eccc0ea605d3038f01289b6a6066602c9818bbda26063e56f1818f6dac6062cf6d181f0c0a460696ca789ef0c0c25c5430308cd60c0c33343d5981818600bfa0612e2be8185ffb7a063ffe9e8186c0bba061702ae818fc8b3a0610a28e818604bda061412b681850bb5a06172e96818fcbb9a0614aea68196b3b1a061826df00c340eaa055a01fa818bf185e8b750317ff6d40c7a85350363277540c7a9cb13daa81f380b2a072502b280c540c3735e5036e6704b86ca0617fed28185c68377b250370157140c7ffd45030c136140fa205050309a37e40c368d79031fa76e40c2e5d39031e9f7640c35d55903655f6640c7fed19031f2b7a40c5bad69036c396a40e920529030a3f7240c263413bda48184b8b12063ff684818503be206dcbeb8818f95b620613569881871693083d103c8815440c2e3415bdc8818600a220612e2f0818fffac207de02d08186c0a42061702e0818fc8a820610a2c0818604a0206142eff01852bafc061aeadf01859ca7c06ef5e7f84f780d5c155e037a676780fdc051e030b8d0fb77dc063ffeb701a054b5c061aea9701a36c9e27bce030bff5380c5ffd8e031fff4380c5985f60309475d80c2d1db6030dc74d80c7f1dd6030a275580c329d96031ea74580c2e9de60308675980c299da6030c134980c35d5c60366255180dfe7586030b394180ccc05fa0378f95e80c2bf5ba037b594e80d1e55da03168526ca6b40617fecd018bffa34063ffef501e880ad4062cc2d50184a3a5406168ee50186e3a94063f8ec5018513a1406194ef9018f53ae406174ed9018433a640614cee9018609aa4061aeac901859ca2406be16f101b312ac40666025f04e880c5ffd2203589f7080e50054203165f6080c2ffd0203be017f00c304c1abdbe0185ffb78061abe9e018fffbb806163eae0186bab380704028e01859cbd80612beb601f300b58061caa9601aef4924fbcc0309715300f68058c030c094300c2825f40364ff5d00de464927dda01e500a68075402ea01bcb2924fb5403093d5a0072807a4028a01849ebc806b87ab2018be39edf3a403493f4900c24e5c40373655100c231d84030a773ee16080612bafc018bafaf0061672dc01d600a70063f4eec0185cb9edf35803b4016600d70f5180317c77a00c2f9cf6f9b4018b53b5006152e7b7cca00c3005c80309715200c2ffd880317ff4200c7ffdf0036fff5c00c7a05b00309814c00c5d85d00308e15400c3825900309094400c389de00309a75800c7e9da0030c674800c799dc0034e3f5000c304d80030b394000d9064ffff1edd2fffc24f480456fff85ff93ffe2ffe77ff8fff95ffecdfe67ff864f91ffe153e7bff8f4f96ffe133e6bff85cf92ffe142e73ff85eb94ffe1a5e63ff86b790ffe12ea7dff8609977fe9b926dff8526937fe3ffe75ffa77f957fe15ba65ff9b77917fe167279ff84c5967fe171669ff8709927fe2e2671ff8569947fe1ba661ffb0a4907feb7927eff85fa97bfee7666eff8b429673a9dff40bf3b7fc28e4adff09392fcb59bfe12e246ff85ff9ebfe2ffe5affa71f9abfef1fe4aff86049cbfe141252ff8f4b98bfe172e42ff8fcb9f3fe14ae5cff86099b3fe1caa4cffaa7f9d3fef23240beaa7fc2574b87964ff859c913fe127a6a24bc7fc3004b1ff086d347fc2ffc91ff17ff387fdadfca1ff0a15307fc385481ff0e2f3fbfc7bbcbeff0def37bfc7fbc9eff0c1f3bbfc247caeff0c1333bfc39548eff5dc33dbfd699cb6ff3d91361c5adfe17fe4b7f8bff9cdfecafe537f8b6b98dfe1a6e437f8b9b9f5fe196e5d7f8b5b9b5fe1b6e4d7f86099d5fe1caa63c2aabfc2934c785657f85ff915fee27e797fb55f965fe2dfe697f8437925fe2d7e717fa31f945fedb7e617f8f71905fe3f1a7e7f871f979fe2fd26e7f85ff939feccfe767f8526959fe907e493eb33fc2ffc8cff0ddf3d3fd74ccb4ff))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab61844bb2d862d2e8b6184cbbcd862f2eb361842bb4d861826936186bab8d861672a3618614b0d86a64e83619980bf586cc4abd61a5d98385bbac30bff4eb0c7ffddac3ba8156b0e95059ac31e8d46b0eb405eac30a055ab0c7e95aac308654ab0c3195cac30da552b0c2c158ac3170542b0c3415f2c309055cb0f5505b2c3e1614cb0f5985d2c3094754b0c285d92c30b9744b0c7e5de2c30a5758b0c304da2c30d7548b0c2934bb85e16184b8a858617fec1618fffa05862cc2fe618704af9861212de618713a79863f4eee618633ab9863ccece618609a39861aeaf661859cad986149a5ae6eb30c30052cc30bff7330c7ffd4cc38a616330c5e050cc316d77d30c2f5d74c30d376d30c32dd34c316b77530c36dd54c30c136530c35d4aafd8a6185ffbc9863ffeb261fa60b49862dfe92618433b898610dea261860fb09862d7e826185bfbf186133ebc618427b71862f9e9c618526bb1861852ac618fc6b31861bbe8c61871fbd1861abeb461a71fb5187c0c2946185f2b91862fc6a461fd40b1186130e846186c3be186170eb86194cab61863e5698618655ba1862d56a8618bb5b218617d68861844dbc1862eb6b0618555b41864b969061c16093f33c0c30c015030c25c580c3086d4030c2ffdff43ed215fd0c2d95bf430ce54fd0c34e5df43090f57d0c33dd9f43c1a147d0c2575ef4308995bd0c5c65af430e194bd0fb685cf430d3153d0c5cc58f430db143d0e0e85f7431f2b5dd0c5cadb74316eb4dd0c7e05d74382c155d0c342597431feb45d0c3785e74316ab59d0c7eada7430d5b49d0c341dc7430dc151d0c25e587430d1d044160e8610dafda1872daf6861c0edda184bca7686123a0882f6d0c21b55b43b9a166d0ebc851b439f217ad0c7bad6b4309eb6ad0c32ad2b4316ab72d0c5d6d4b4308fb62d0dc0950b430b9d7cd0ecf0417d9b9a18b95b6686115699a18555ba6863e56a9a18655b26862d5689a18bb5bc6861c76b1a1855db4686188e91a184f5b8686170ea1a1c55087ec38343222f40d0d9e4dfd43c2a15f50c5cadbd4308ab4f50c2aaddd431f2b5750c32ad9d4316ab4750c5daded430e5b5b50c5d6dad430e3b4b50c2aedcd430c475350c27ad8d430b874350f8a85f5438aa15d50c7ec5b5430b194d50c2865d54309795550dc09595430c0339b162a8612e2f2a18568aca86bfb6d2a18684a4a86195a9a20f150c34c545433121134a70a86180282a192e5bf2873142bca18b98b72861b629ca18fc0bb2861752aca1c250b32863e568ca18b75bd2870582b4a18bf5b52863fd694a18655b92862d56a4a1864db12861ab6b8a0c250c226df1430e5b5c50c5a65b1430af9063c662861802e8a1d790aa2873e42c8a18b75a22863dd6f0a18f95ac2861956d0a18bb5a42861136e0a18bada82863f62c0a18b68a02863f02ff218f74afc8617f2df218bdc85a633e4309717790e3c841a11af2186e6b3c8615a2583ac790c3005ee430d2d5b90f4c85ae431fb14b90c5dadce431f6b5390c23ad8e431f2b4390c32adf64316ab5d90c206db64317ab4d90c25edd6430ac95590c36b596430e114590c7e05e6430ba95990c9ad4c065d3218600a4c862da2e321afeda8c863f02c3218708a0c861592fd21870daf4861356dd21b019a74863d763448f690c30055a4309716690e28851a4344a97a90c88bd6a43a1216a90c972d2a4338a77290da41d4a43089b6290c326d0a431f2b7c90c32ad7243081b6c90c5fad324382c17490c7ec5524316d16490c2b4512435fdb7890c7e0562430d096890c32b522430e117090c24941591a12185ffb04862e5681218455bf8861556be218f95b788619569e218b55bb8863db6ae218b3db388618368e21871dbd8861576b6218623b588613d6962185c3b98870842a6218492b18861a5a8621ae5bbe8861b5aba218487b688619ee9a218bd1ba8862dc6aa21b019b28861a6a27c8c510c2575e443d3c15910c5cada44308ab4910c2aadc4431eab5110c7cad84430cab4110c5aadf84309ab5e10c5dadb8430e5b4e10c7b6dd8431f3b5610c27ed98430c1b4610c5d6de84317075a10c27ada843173b4a10c2e1dc8430a5b5210fe08588430d314210dfc6c4d29f821f7e0ae0862f62d821868ca60863e32e821c410aa086e04ac8219cf285e8b1043086d7810c2ffd60430b9d6810c34f520430b437010c387540430d1d6010d969500430d257fe0c9a557f832ced6fe0c243d3f836033067b7bf0612e2afc18436b3f0617fe8fc18fd8bdf0615a2b7c1afedb5f061a1297c18656b9f06124aa7c18564b1f061a2287c18ff2bef061c22bbc18487b6f0619ee9bc1843cbaf061772abc18fdcb2f06ef568bc185cebcf06501ab3c1870e980cba7830c0149e0c972dc783f1c151e0c5aad878308eb41e0c2a6dfb830d5b5ee0c7d6dbb8308fb4ee0c37eddb83e5c156e0c7ec59b8316d146e0c7e05eb831ee95ae0c3265ab8317b94ae0d758c1009e5c18600a970610dac5c18b98a17063f02f9c185d4ae7061932d9c18fcea67062df2e9c186fcaa70615f2c9c1869ea2706123a4faaf8e0c27ad63831feb68e0c286d23830ddb70e0c25ed43830b8760e0e0b0503839ec17f60c7cad7d83176b6f60c226c89559ec184b8bbb0617feaec185adb3b062ef68ec1e160bdb06195ab6c186e6b5b062f4696c18684b9b063cc6a6c18692b1b06109286c18564beb061a22bac18bf0b6b06121e9ac1867bbab0648eaaac1b3c9b2b062e268ac18589bcb062fe6b2c185c5b4b06b2ee92c1b21db8b062f86a2c1b4699668b85837f1b06d660b061802fcc184b8af3061a62dcc18b98a73061b62ecc18684ab3063f02ccc186e6a33062d8a6054fa60c304d69830b396a60fe30529830ba37260c329d49831eef6260c2efd09830a4d20e77e3063ffeb8c1d860b63063d3e98c185cfba306144ea8c18697b2306149a88c18614bc3063f1a61e6d860c21b5a1830d754860ff505c1831eed5060c2ff5818317fd4060c200dfe831ea35fa0c293dbe831fcf4fa0c30a5de83) (ReplayFast.packedGroup 6 0xa551860fb15462d7e8551d828be547d622b951b312b6546f1de9951dd88ba54754a2a9518436b25461caa895184c2bc5461646b1518491b4546173a915185f6b85461c3aa151868eb054618528151a350bf9462d56be518555b794611d69e51849dbb9473622ae5184b8b394617fe8e5186afbd946af42b6518b3db59463e5696518b75b99461976a65184c3b19462f4686518471be946f742ba51995cb69461a129a51852aba946dfba0c74d528c261594a3086d4528c2c8de4a309235928f3245a4a30b9d4928c2fb5c4a30e1d5128c347584a30c294128d1a85f8a316ab5e28c2aadb8a3096b4e28c23add8a30c015628c25c598a3f0514628d5e85e8a3167b5a28c7cada8a316eb4a28c32edc8a309875228c5e8d88a308e34228c338df0a30a715c28c59c5b0a37ba14c28dadadd0a31ed15428c342590a309014428dbf7469e9f05185ff8357b60a30bff6828c5ffd20a3afe17028ede4540a30a296028c5d1d00a30b677fc8c335d7f231ed76fc8c2cdd3f230ab777c8c2edd5f230d7567c8d98951f237f9d7bc8de724a821b7918bffb5e4727229791c5c8b9e475622a791843fb1e462cfe87918f53bee46134ebb918b4bb6e463d2e9b918b9bbae463d5eab9184d7b2e4613de9590c5c8c2ffde7230aff59c8c207da7230d7f7ec864e4617fee3918bffa8e475fc2c3918f7fa0e475622097efec8c2ffd7b2317ff6ec8e96453b230a7f76c8c7a9d5b2309a766c8c5a5d1b231e977ac8c5cdd6b231eaf6ac8c26bd2b230def72c8c34fcd419a5918436b164617fe8591d588be64618ceb9918fcbb66462d6e99918437ba646183ea991872ab264743228991848ebc64610dab19185ffb46461bba919185f6b8647d6226624d0c8c2ffd8323ec9140c8fac45fd2366255f48de3bdbd2346a14f48c5aaddd230aab5748c23ad9d23093b4748c2615ed230c015b48c25c5ad23086d4b48c2ffdcd238c915348fd2458d230b654348c357df52357a15d48c59edb5231f2b4d48c5badd523081b5548c32ed952309874548f7245e523089d5948c5c75a52317a34948c24b5c5237ba15148c342585236fdd4148c2b25f9230c755e48c2a844219dc918436a7246c6320becf648c7b9559230de54648732468f66086cc648c3935a921f491dd88ad24736220d22ea48f924529230c2942487924617fea4918591b1247d622bb10c248c2ffdf1230d5f5c48d38fdb123086d4c48eec45d12346a15448d5e85912366254448de3bde1230d235848c5aada123167b4848c79edc1230b7b5048c2aad812308eb4048c7cadfe230cab5f88c2eadbe230cbb4f88c261dde230cdb5788c5f6d9e23f7114788d2ca417d9f7118436adc463e06d711844ea5c462e3ae7118bd1a9c4611c6c7118671a1c463fcafb11bdd087b13762308876d88d9c14150d9b11933ab3d83d6234e3f06af6ac463ffecb11859ca2c467ccef31184b8acc463ffed311d7f0a4c47e822e311f688a8c474a22c3118704a0c461212fd118713af4463f4edd118f33a744724220966f688c25c55a231fff6688ebf851a230c097a88c28256a230a176a88c2e5d2a230a577288e48441cada5118fffb14475fc28511e488be447dc22b9118717b64461ade99118f77ba446123ea911c9088347b9223086d4488c7ffde223afe15888c5bb5a22308bd4888c268dc2230da35088c2db582231e9f4088c33fdfc2358735f08eff85bc231e854f08c38f4f749ee11d7f0ab8473822ce11eb08a38463cdef6118f42ad8461c7a4764eb08c21b52c23afe17308e28454c2309ed6308c5a8d0c230dff7d08c7a1574230e3d6d08d8485342308877508c7cad542316eb6508db0e4f2d18a11d7f0bc847c422b211869bb48462f6e9211871e9fe13c423afe15108ef04584230e3d4108ccc05f8231fbf33126f046b70adc11a0acb860338231fff7608c327d58230b9f6608c2f5d18230d2f26e47d0463ffeb411d7f0b5046db929411d7f0b90473fc2a41184b8b10475fc28411cc08be0461c12b8118fd3b60463cce7c62cc08ebf85d023c8115408c393419fdc811d7f0a2047dfc2f011d7f0ac047c022d011852ba4046b8c60e56f008ebf8540230e4d6008c347d00230dff7ff0c5edcc5e5bfe186f2b7f86eefa6c38cff0c39343f7defe18726879bb5fc3172367f0c2ffd1fc317ff7bf0c7ffd6fc308c36bf0eb7852fc30d4d73f0c328d4fc308a763f0c2a9d0fc31f177df0c325d77c30a376df0c24dd37c316af75f0c33bd57c316ef65f0c34fd17c3173f79f0c7cfd67c30abf69f0c7afd27c309bf71f0c227d47c3586761f0c304d07c30d757ef0c2ce57bc3af616ef0c7a353bc36a2576f0c24f495cdade185ffb37862ffe8de18fffbd787e3c2b5e18514b57862e8e95e185b3b978619aea5e18f6bb17861bae85e1871bbe786166eb9e18f9bb6786156e99e18f5bba7861826a9e186bab2787adc289e1a5d985f5be3c30bff58f0c5ffda3c31fff48f0e9b85c3c30b3d50f0c5e9d83c30d9740f0c22ddfdc30baf5f70c5fbdbdc308bf4f70c35fdddc3177f5770c21fd9dc3169f4770c304dedc30d755b70de19dadc366254b70dfe75cdc333012a0869b8617fec6e18bffa1b863ffefae1c170aeb862dfadae18b33a6b8618aeeae184dbaab8614decae1870fa2b861b7ef2e18fbfacb8615fed2e18b3fa4b861b3ee2e18609a8b861aeac2e1b133abd8305c30bff7e70c5ffd79c31fff6e70f638539c30d857670c2f1d59c30de76670c2b5d19c30c2f7a70c24bd69c30aaf6a70c7abd29c30daf7270c7ebd49c30c6f6270c304d09c30d757c70ebd8571c34bb305977638617fe98e18bffba3863ffea8e1cbb0b2386102a88e18413bc3863fceb0e184ebb4386145e90e184b7b838615dea0e184f7b038617de80e1840fbfd86143ebf618609b7d861aea9f61d7b0bbd8697660b6ed7b0d98956ec1cf6185d6a3d862f5af7618716a2a036ec30b396bb0ccc04ff09976185ffb9d862ffea7618fffb1d87bac2876184c8bed861a8ebb6186b3b6d8613ce9b618bf3bad86182e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16975c68c7a5db1a30b374c68c5cddd1a31eaf5468c26bd91a309ef4468c37bde1a30d3f5868c2cfde6a1d0d185ffa43462ffee0d1ffa8a8347dea2c0d184d7a03475622086effa8c2ffd7ea317ff6fa8c2cfd3ea3ab110b5f7bd4617feaf518bffb3d463ffe8f51d7f0bdd47a6a2b751843fb5d4618fe9751853fb9d462cfea7518f3fb1d463d4e875184d3bed462d2ebb518f4bb6d46166e9b518b9bbad463d5eab5184f7b2d461bde8b51869fbcd46153eb351b506825fba6a3bd5149a8c2ffdc6a31fff51a8eac4586a3939141a8c267dfaa30e4d4ea86f54617fedd51d58885bfb3aa30bff76a8f35455aa3ab1105bf7354617fe8d51d588bd5472722b5518633b55463f2e95518b5bb954610de) (ReplayFast.packedGroup 1 0x4e68c2ffdd9a317ff5668c7ffd99a3afe14668f4345e9a377b35a68c21fda9a30c7f4a68c29fdc9a3167f5268c79fd89a31ea74268c269df1a3))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b39 : f 39 = false) (b76 : f 76 = true) (b84 : f 84 = true) (b86 : f 86 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b119 : f 119 = false) (b125 : f 125 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 73, 78, 153, 169, 172, 193, 212, 238, 251, 252] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 78 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 172 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 238 ||| 2 ^ 251 ||| 2 ^ 252).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h238 : (2 ^ 238 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h252 : (2 ^ 252 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h73, h78, h153, h169, h172, h193, h212, h238, h251, h252]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : CertH5.Sinz.extAssign p w 126 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b39 b76 b84 b86 b96 b106 b119 b125 b126
