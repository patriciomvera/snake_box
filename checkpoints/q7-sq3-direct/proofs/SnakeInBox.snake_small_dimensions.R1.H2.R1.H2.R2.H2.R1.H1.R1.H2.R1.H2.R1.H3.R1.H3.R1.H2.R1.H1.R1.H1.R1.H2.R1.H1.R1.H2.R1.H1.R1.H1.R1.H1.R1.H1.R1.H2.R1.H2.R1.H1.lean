import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465))) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118208171532423)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 31337759285257) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 134702859460757)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992909299906)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964745)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333810761)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327135158293)))) (.fork (.fork (leaf 64327672078421) (.fork (leaf 64327403610133) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 134705007239381)))) (.fork (.fork (leaf 134704738771141) (leaf 119311307415701)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 1761367)) (.fork (leaf 48934106488855) (.fork (leaf 65427317907539) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584074776) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))))) (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 144474900589715786290544798)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 130307497500845)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 62129856913457)))) (.fork (.fork (leaf 70926084186217) (leaf 62129722695729)) (.fork (leaf 70926084186193) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 134705544077493) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4260111) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4342047) (leaf 4325665)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4276563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4325719) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4596271)) (.fork (leaf 4440453) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4522391) (.fork (leaf 4571543) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4473253) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8008fff2ee9a102809880f3a079f81e981e9e87aab2fb0491429ca3ffcbb9088c7024c01d480ee00f0643c281e22d9a412450cb48fff2ec0214800a420a46075b01d700ef0079e07cb03e5c0fa40fa643ea01f541f5e07d8024a1760c1f368cff2ec221848184e133746cba1b390d020d0e068b81a380d3406a206ab0359c0d0c4e7c45b7016f0170c07d043c724620bb0c5d9703dd2164aec94100108dc1e0b450ba11f0e86c10010a1407c1447d0782d11b604d1040b215a015d68aaf02271245829ca28dc3e0d068273e415c00b820a3e7e955bc345b7175f10eab6e0208028492429ca3ffcba9e881f0222024fc1d7c0ecf43b503b581db4534642e081d85b6980612030804cdd1b2e86cc46cd21b39170c05bc0340834180d080d0e0753a1d910d1c069506b381b040dac0689069781a700d880d26034311991231b6f220802849247ff974d9104c093b024f01d441dee0f0743c303c380f12078a02e083bed170c05bc076f21e016c2a85396d00a4cdd14ff19920a72dd3243fc8281ed03c14e51ffe5d2c43f0a1f901f9f6cd20a728fff2df81749918ee5b341ff50fff2e1483fdc1ff60ece07d381f801ffe04e42e2683f59147c0a0f07ff82dec0c340b8703fa21e510a728fff044317148b96a8a062b49b740919ec2b6f69bc83e398cd80f7e4298823e89f214e8e0a728fff2e5d0d88c0a728fff2e69a14f00a7c118d425e01a450d248d26434a21a041a0c06840687035580da40dba06ad836f80d5206dc206421b940de00dfa207d83e39092485e0432d23ffc11f44f872790973207d168cbf45f58333c535c1a411fbe0fdfae5d814e50cb4dcbc4298823e8a92053ad29dc34d48236e8491462b8326c0cea8ba7024d21a491a4c8d0603420356c0d527bd61ffe3e3a1fff52020a728fff02a082a1ca9004b9e0a728fff03db30a010dca06f0071b03a5c7ffa2b6f07efa1644140e06241b1415a4db9448cf70543dc91829ca1781b8c43e8b45f7972200c728c562e48a14f8231a86914693a1a040d0a06a2035096d6832d232d91ffe53c1054f229b81f1c8cce69feb6168200212450a72865a46d32369d0da8ade84340834180d0806800348834b81a7e0d4f035e0361c1b5e06d9036f035181a3e118d04eb85b592a92c8cd029d014a8149c089a024d232fd0a100816462b080d5817417811ffe0c070603018e51b4cade8434081a441a6e0d5a08c694f04153c8530278b0f8e829ca3ffc12ec54a6633a9cd0829ca3ffc0ae00a3e0507926840f6c8a062b49a4cdd1b2e86cc46cd21b390d020d060342034380d1c0da606bd034980d700db6034304b9c1ffe5c2d03fa216f80f28cf0c1f1d4f0d1d87016489e10196a0a72db39029cb70910ed96cd20a72dc2143ed5b34829ca2e18b7e6857002de170501e5e07952ce0b6d300a040a06051f4e54829ca17810cb484e4051f17019186e061c061d81ff8178c05e42c78a281ac94c14e5b7f45bfc2c21b4ddd0a040a06099bb26848cc81ed21fdcc6649e1d0539453f81500b382d69347f724d8ddcc44b5cb38285c11fb70fff061b01da41f8c0ffe03fe22e180a7287964503814e5ad26dbc46da6018480c2013376d430365d0d988d9a4367216f00d020d060342034381fd6868e034a8359c0d8206d60344834bc0d3806c4069301a188cc8cf0c08c4029d80a39605a0b821fb20bc28cb647ff96ca0b71c85f002f8830d80cca0666076b03c381f8c0ffe03fe36c240f2c89862dd701fb1088551feb6980a3e0507954dd0b20059503f8a4b5cad26ceff234281848266e8d9746cd21a040d08069a0351036981b7406a01d82014e50cb489d70312018e518ac0cbf42950e7c9c4243ffcb702878207a703ef81fde87fa2d03b6c240a040f2744c38147a8cad6df90f400f5bb5810401424923ffcb6d28826049d024ec1dee0f0743c481e28b6120ede44c316db41df6d444a2df0a3e067f967110a0539421ffe5b4b07fd03fec1d9e0fa703f001f84b61207944261028fc08820a0f26b194314080284924e08a6d880dca0490448fa1bc0b69a84b5047f11625424d42a024956c2029cc1005092489872d9ea104408900449076d03b6cb67c8a0f051f033fe98ed6c54753c283cb6708f9a07e7531583f35b348249232d9a30c0a3eb6670a07b38305e1465b36ca518ee0c7e063f833fcaa263b942d8a8f2f896bd9c18200214e51ffe080f022201d440eaa0eb703af01d941d9c876903b6167050a040a060757b6c28919e1d820a728fff2d84a3af81dee07a007df01f811f8c07e60503d93782b85263851f5b0682820309eb49c14e5140e05e0432d23ffcb5805af62d7c230d8186e061c061d81da80f0d6a9ead268c1fb5eb07f9b40f0401424923ffcb5d68826049d024ec1e0e8f0e03c55a4187ff96b9d0ff88cffb57f0cb647ff96afd19ec0a9b067f819f819f40ffb076783e9c0fc20cce43a523a5d0e9886e20372837381c1c06e4039e16b0d0ae0133746138365d1b3486810342126841abc0d2603db246347f7968b61ffe517a55a98fd687ab4e7b8200a12491ffe5a8f42c816ac5104c093a049d812781e0e8786078701e2ad21417810cb48fff2d4a9681cb5428c37030e030ec0ed407d607e381ff8178c05e42c948ff7824923ffcad26da9a449f03b3d1db7457e1ffe5a9703f0da3aace0a164ad0141785196c85f0033283b580b2554da0bc28cb66d3a217c0186c0665076b03c38b5035a4e231a8d26434203668266f54daa73207ec499ba365d1b3486ce434081a101a1c068e069301a1898061f220bc28cb647ff9681cb49685f2033203b6c0f1407fe07fda5d99ad268746437101b841bee10772d28169790ae02a05a2df0fdb499ba365d0d9c86810687054bc0d1c0d6703430ebd023100fe668c4ccea88c6a34990d080d9a099bda028200a12491ffe5a3f4413024e812760f0743c315a4db40252631df70fff2d1503fdc0fc256936d1624cdd1b2e8d9a436721a040d080d0e0347034980d0c0fff26018f8e8a97bb7487ff9498c7eb410050924d9c14208811200892093e03b514d19a652840042b804cdd1b2e8d9b43673457d0d0206850687139250b2a0d67036081b000d0c064007632462097920b2f02dd02abc15d6bf490b410fff03b301e081fde8ff6b383544b1fb7053942b8018480c200c27099ba365d0d988d9a46cda1b3919fe0a3e0340834180d080685068701a380d2a0d67036081b580d120d2f034e01b101a4c06c00343167112310118d2ced22db80b784f0c230b160603c05675d0b200987b3a309872ce8afcf40b2a078065e48efe829cad66c08008491667582cbc0f00bf1305dfa2e380b7431221fadad03876f22618170d385609248cb66cc0a17100b8a076503c081e981f7c0fbf03fc01fe8ad26d597430901840184e133746cba1b311b3486ce467f828f80d020d060342034380d1c069506b381b040dac0689069781a700d880d26034301648b3280f2744c302e18b3202eee2310118d2cc4966291cdc8738437101b940dc20e769a9109871777053945b7016f09e18461607f3b245514ed602a0800d97c420503cfca899583e0bc0865a6caea17a00c780c7a063d83b5c1e1e07d907e7165781fb48cff2cb503cb9130c0b869f390a3e04c38283c9aa28b6e02de0e4cd0fecc67448c4215c815cd34960b833dd6080084916c9ba203c088c088e044783adc0ebc0768020215a4db29e55e50ec1053942b801840266e8c270366233fc1a0c0a3e034e01a941af4098727302283c0b784cee4763b64e518cc158f48dc04fa83160159458dc17810cb4d8f045e7030dc0c380c3b03c201f581f8e0bc602f2164a4b1181e56b24c0fd742e0cf8482b8033fc0b2404e4273e363c516dc05bc07f53642823105914031ca36995bd08681069b81a91c35c14e514f4054105438bd383b4c868e434084ed1156cec220a72868043412341d0d020d06034201a380d3406a206d301a700d4a0d2609abae1ac231a0a7a053f0afcd09f2d4a7447d0245d08dce2129edb33b209248cb66c68a14900a4a0eef03e603e68ad26d8d46c6aa4cdd1b2e8d9a436721a040d080d0e0347034980d0c118d08c40261c760e8b6e278507c2a97307ce878f2261819fecb2aaf5485702be716228b11a5693499ba307c184e0d974366236690d9c8a3e0340834180d080d0e03510359c1b4c06a506bd01ae01b6c06860973962d1b1181e4219fe05922a7e162809cf88a0f02de02e1893420f2643c62159408008aeb455782ad8761c08164316022b858dc10c8130e4e7c450782df8170c49a103c63623c13b63b04096ea1e490dc42f0257980ca218a24165476081e4a1e3e8cff05c34e7c8200214e50bc0d843454f815400aa20552055315a95183e0cff051f16160b0a4843202ba0261c9cf88a0f05bf161b40fb8d695454384635557286914813a9fd82ca8997861de34cc43d8abcc008a8062c194402c6d628886bc46bd21af90dc406810683034380d4406da06a712dd85b702b9c0b72515347ddb3575f9ed39f10b780fbb4248a164815d68d67435a21a041a0c069106c38a9750d8430d654c105396b49a4cdd184e061203080365d0d988d9a436721a041a0c068406870343c0d1c0695034d01a881ace06c106d301b580d120d2f034e01a940d880d260350036d80d0c118d097384620b02a8cff273e22db80b784f0a230b01f79922a8a7602c9580a867f96040a9f8040048cd0491829ca146814ec0a7b028e028debfe410010922d7f30f05b5fec11b6046c026f02059093485680575a10b1166c4d1aa9f95fa2080084914f05a236c08d80816424d2115497041001121e047c099a22059156c08970575ae9dc0b5806440b414e7c4507816f0934207c6420035f4d121e047c1d2f04cd1102c8ab607af24795112e083b5d3b813b87eae05920c7304004248a782d11b6046c82ad04004248a102408c80465046703bd8ad269337467f8365d0d988d9a4340834180d08068e036081b101b6c57ab673e2196916dc05bc0f05a3bfd0ae40ae6059f22d7916b685a04673819a48304c9e66d0d5e991df48cff02e0ce7cabd2351147dbd5aa1183e56a907db13e7916dc12f94242828f809c80987029cb5e410a820a870973a16f00fd2ca6c5ced87c4829ca17810cb48cff02de01fa5a5b007c4447d0283cadfe853002a295d2d0a7c118d4348a1a491a4c8d27434a21a041a0c06840342834380d1c06a206ab01b041b4c0dba06ad835e81a0e06a906bf81a840d7206dc27908fa2d17de05f605f582fb89e4405080c25a28b919360cbf54d701fa10b2a16d64200226dc0c580816431ca236c3c1685a0421905f8016ac34cc422a1233aba401ef1a911434a0a14572707b3229b80a6c0492432d232d9a7fa42804372837e81d2e0e9e025023339199e0b9e0992232fd187e0c9b2b95a10c89e28859027cda315876f41b7a3b4cb91143473357028441781a770d3fd2b89876990d1c8d1e468fa1a041a0c068406a7835680d8406b0028413c847d1685f605f75462829ca1969ae14868106a7835680a100a2e464d91b7820021a38122e88db09fe221380a72865a429504f2ca7fc32fe0800853942f021969adb2853c029f04635097806914349234990d288681068301a101a1c0d17034701a881aac0dba06ad81aa40db84f211f45a2fac9e44050805172326c197ea9ae1db12113911b604163c1705396b6a81ef1a913434a0924850a2b5982a790a4c0a57029615ad41eccc2804372837e81c0c070c070f81d04094084ec045b114a913f684e10483a1bd11bd486f643710371c1b9c0e0e06e3039deb55414e50a634ee20e348e36471ba1b880dca0dce0370839d80e10152f83330a3ea897569347db217067b843ed919fe4e7c45b7016f0170c0fbb478fa261cad3207dc45931742829ca165463ae8a371f0d07dc45932b54ab46a10050924881f049f81d5a9c1410050924853947ff957c919ec0a7e02a082a1c25ce86d946db236dd0db88681034201a141a1c068e0351036981a0e0d9a035081a50acc088260463812780ea207710783a3c380f1409872b3322db80b823933a71d566429658efb9c99a283c147c05ba9ca1561e42b810c9872668b6e2b1da261caca68cb64332819980ed207859dff565158c5baf7865b3592cac908cc7033201e2277fc3bd81f340fbf9dd15645477781e066d0c1249196cd63f2774217100b8b568609248cb6429201495d83c3ffc0ff80ffb076703c181f4e07e107f795889151e054a02a602a686c3c84c21b22037dd1bf48794437101b940b720746039e09ab03fa43ffc0b740794451fd26c87ff958500ff80ece078303d3c0fc20fef07eb34a129c9c261cac1c8f3f03d301ea8a8b21e86ac0c8eb703af01d940ed2076c03b021705d0bc1785ac0285f003c294a983f6557f0abfc85c1a71d52a147e7d38f877783bd80f020788077d217040b2c52fa2a5494551d0d410011ffe55e142040231c1dde0ef603c083c190f0a07882af183be90b2c05c1a2bf05702a55b9338200a12491ffe55cd4413024ec093c07710783a3c380f140987295b215c06c2a8b6e067f816e81dbc8a3f9c2b05e1465b23ffcab6285f00332819980ed207aa03fe2261caa6c85701b0aa2db8147c05ba03cb356e4141f54de0b20059503f8a9bd08d542722050781106926c1249196c8fff2acb217100b8a07a607df83fbd1fec09872acba15c06c2a8b6e067f82eed1cdc8738437101b940dc20e76038403a3c147cef1ea72a1faa1ffe556c2aa421468ab168f3b07a7a3d68a89807a144c3d584aabba261cab048eb703b60b0000ec08cff02e0ce52aabc14e39a8748b6e298c81249196cd186067f954526cec15c2a25c3ffc1ff60fa703f09357d0ae0053947ff9498d170e36230f290fff02c80ebdcaa6a851a2aa61557c1ff60fa703f09357d0b2854521fbf098702cb01654aa9ed43a45b714c64aaac87daa6390cff2aa921178aa273432aaa00fe69cc10a0fa32d07e8635509c8a98a43ffc1e9ed44c02cb07a1aaa2a3cec0f555486aa848f9a03f25521865b23ffcaa6ad443433301ff1130e55364507828f80b7432f70f2d53990fd954fb2a82954c109880755a8ab0492465b23ffcaa428524029283cec0f980f9a07d3a1f68a8868987067f82db9963c3ffca9c689872a8d22a7c1e7e0fcfa9fd551147ad01f98a8868cff05b70ebbd147c54272a5f05e06a84217a819fe4e7c45b702e180b82319f1e3f5459245a14da27c8c10011ffe0408020483bbc1e0c87882a21a33fc16dd39f208008fff02c80ebdca9e2840803b803bbc1e0c8596a96154ef4262545587ff953991e7607cc07cd03e9d0fb4544345b7531caa722261ea6e43ffc1ff60f4f03f001f849abed44342b8544d8200217810b2c0595245a15314a8868a9f02a8015440aa40aa603f303ed915d48cff06b3a283c147c386503408ad5123bc3c7e16dc54c243f34f91867f94c64a9724f9142f0a32d918fc0c7f27438f2fa7c8a3f6d1fcc85b90507828f8a328ac9e66cd152f8200210241dec078829b1233fc16dd368616ee3bbba2df3f5208010fff28b7a2db8a94289871f4f0fff2a4f2261c78343ffca93689871f4d053947ff8261c1d9c07e003ca352181f1c8a372a4383df90a728fff05bd951610fe8d0d2447d014c4a7fb4fe6a1d2d87a0a728fff02a084b9d16f607f469fe8f8e865b23ffca8f08cb647ff83318a8e43feea8e8866503fe2170a96ad5140170f45bea8da85c22a33151a8a8c745be1e5e0ea7076f54458249224fc1d4e85c2a2df0ebf03be03f3ea2a43fdaa28414e50cb48531047d050d172228544446d8326e78bc15c295ad4e54a8608b6ea2cd07a09cf74f9a42e10790a35509c8a94fc3ffc0f0452d71fdf0b6ea4c70570864d05e1467f81704a88a85f22a061766a98752e684438ede87ff950c10ae054322a1ead854783c3ffca874b6151e0d0fff273d8d8540ff80ffb07d381f841fdf357e1ffe36151d9d0fff2a1421d540ebc0765076721da4a56a1d8209c9509a9b345d9a1ffe541e446381dc01dde0ef603c094c2078341785196c8fff273d94e39a81485f2063f031fc198c0cc703c503fed0c340a3e067f81704195cd16f5fb007468200a3ffca7025403441303c1d1e1d4ad61ffe53ff43f0a1f9298754e669f54326dd32c1b6573b6068103471da68248a14e50cb4846e205ca245d0a500a4f0347232fd0d020c9b062b81a440dbcfdf60a728fff051f1498da72685c105bd83e9c0fe88886050794f3112ec053c08c6a1a450d2486944340834181a1c0da606df01b70a70e07b647c7219690c584f9b25bd0fff29e281ed98cea4f7343728fff69e1c3ffca7803e3a1fbe8591a4a740c99fdd0539447d014c4a7464f3329d694ee19f374ece0a728544605ca357911b6eb5e0a72865a69a9014a82730b008197f06de46df236fd0d020d06034201a380d0406a803574f27829ca196908dc40b9448ba14a00d1c8681036c81b7a9b0c32d91ffe0666297907fc87ff94b987f7c3ffca4c6d26502e08794a7cd4fa687ff83f591f6e07ec03f503bec1fb74dbe9ee686e507ff8fff45bd23f7e1dad4d1a1ffe078207df83fbd0ff20ff629bbae4ce97343a5da1ce1d320a72b61507db81fb00fd407a203b00281c9f3cd36842c8016540fd0c6aa139152fd85b714d910fa836151f3705394503d3609c998efaa7cd8cbf9c9983be81fae0760097ca1214130e059a29ab016f03f4c14e50b520cff1c9e309d829ca196908d80a56048ba1a390d020d4f06ad01b640a103a7021b30401424923ffc082004110222011200892093e03a901d701d9e876a076d03b6ca6648b6e2999a15c1b0ac17043b0c14e5140e532b42c8016480ec28886a2b3532729940ec6a966076182cad15f857f11aa84e4452fd54d3233fc130e05ba0753a28fdd7d41105424c1249196ccf699f230ebf03be03e681f7e0fcf9f23530d475f81df00fc80fcf07dba17067cd54bf5118e0752077781e040f0a0788077d21704a2debf5e467f81658130e3bae1d5dba1e824934b20a5714be20b840442a2df0cb66977219940ccc0ed603f621704130e0a3e0507d240824934ba5127e076142e0d2cca972a3fd80fd485c19f4d52e028b993e45a2f888861fb70b6e02e0816f025f287e948c694b28a4a6b93c0a730f2742e14fa6a8b994b3d0f2c89860221028f9fb1d3e45a2de84421e5f0edb04435166829ca28ea928414e514fc0541054384b9d0db286da4340834180d1c0d2f06bd01b100db00492695a212781e1c0efb42e0d263820021245a54c07612950a2db80b7812f95b1701fa557e6b9db18170c15840b412490b8252a1449f83b5a931d45cca2eb3bfe0a728fff03fe03fec1d9e0f06078381ea01f4e07e107f79498919ec0541054384b9d0db28db6434081a100d1c0d3b06b383668a4e8d27b42b8022181ffe517a45b702dec6c5c07f455f9ae76c7c743ffc1facce57051f0283c9342492f0f6d0fff03ca228fc0984526507eb2e2c916dc0441050786d88381a4d631c280ff3c54f415c0170e0886a2df0fff26afa15c0a4b8079445c3d25188c6822181ffe518345b702dec0fe8b62829280b7a5745eb7a20885460e3b2c38720ec8caf782f0a32d9a306d19645ef81878187c06650333017b00cc4523f03f6233fe74f414e5534c8cff29022150014ec0a7b02dd01e598d0a2de95577836991b4e8681068302abc16de0d3f035201b281b5e06de06a3035d81b3e0feb43e4228d81efeabad02849484913de521a104ba681cbd3c11c80a580490437c2371c1c4e051144cbbbc58200219691ede862c281602059a3960cbf6649130dd34684cbd046f01131e52c16e80f2cc68516f4a997055de46962356016681b4c8da7436a21b550d020d06034201a14155e0b6f068d834b81a6e0d3f03520353c1acc0d6f036501b400dbc0d4606ab835d81b3e0dbb034f01ac41fd6d19728e4a18b00f908400429ca19690a62502c040b3472c197ea08f6638011c0986e9a34052781130fa0c3118171f321208008491432d23ffc13ae0f6f43e4346b90ae251b3465b8311873e40b8f1ca582059084a084e0c9b812690baa3981163d0539432d232fd36700a66423b040042bb215900acc3f41456702059137c041528d103dfd190f1bf60922850a028414669192e18f3428b212c423f472e140dc86e28ddd146a9d015194467fa86082f0a32d9a2f8a9a668c4033fc978e8c7e063f8ee500b743cbe772a14e609248cb64292014940fb4ec1e1ffe07fc07fd83e9c1fde4d5f42b8517aa7d3345bc7edc3ffc0ff80ffb07f7945987eb41fe41fed3e9a1ffe0fa747d701f6a7d3432d91ffe5166433203b6c0f140ffb42cb0261dd77c3ffca1da515e429001de01f4c8faf051f4f8587ff945651db4078927ba8ffa87ff945490ed4078627c10ff79d5d876e877bce53850784b5c08028492689f211200892040c051f14515a24486e5037804608230237790de086e20372839d8a20544261ffe50f8289283c181e0e0f4f07d381f80a1f286e506fd03a5c147c2b6f1fcf2186836c41c70289481e510b23429e76ee0490448faec75d90c12499f4c893ba23f0708039101cf1fcd4261c19fe0a3e02f0a77dd28b606e5039c03a5c21f28bbe430d049f90af88afa4a1201d1909d489d64371030780c02b7c673b805e1438f01c882a168afa43008ac782f0a1c200e44073c1cee015f115f484ea455f39dd837250ef87ff81d441d6e0ece5fbd13de057ee3af7460fcf01839101cf27d243ffc0b2050e242cb0f0786fd237ed0dca0dce039e0542d73b876121ffe50df42cb0ecf87ff943710b2c3e9e0b2c0fff07fb83fe81d9c0f0607a783e980fc00a3ea1a108fa02dc4f5d87ff816501fbe92d7285381e5109840a0f030d1358ca1748548054b135a47f8a8490448fa1b940dc80706038401cf1d8ac100509249c700db10704591643b5b5d208ad900920891f437281961763a3b2503780105111fc45a20941053947ff93f680c340a0f26b18d878a108508f15b7870450dca06f01b11832d91ffe4fee16a1b42141efcc19f032ca1961191c734a1ffe0e9743a62fef00dca0dce039e0542d3b080f7e67f2d05e829ca3ffc150e053c029f04635603c8691434a21a041a1c0da6036e141b90a900a9615b7ad8d41d2ecfeb037290a003db432d91ffe1c700e08a1b940de00e9727f581ed9748206586830233bc81f6cb1e0cb4beb8196d05396814233d814f40a7e0973a703438e01c11436ca1b691b6c8db7437281a041a0c0684034281bc00d440da603528356c1a0e06a127f70b50d1ffe0f8e681f0756013af1e220c6406340200212490bc08fff28150205911ee502c03db25b5914dc053604cf0128146f03b637d1708ae04db89f7844d013384f343ffca042ab6f474ba1b9485004d9b0f6d1c11437281bc09fdc2d434298014e51ffe0f8e67ff11aa84e4446ac16f4aabbc1b4c8da7436aa1a041a0c06850697035981ade06d9036f0367c1b7606b11d5b91a300a889024052787362347414e50c480a4e02a2235791abe86b14340834180d0a0d3f06a301b549256863944cf411b829301514833102220d2286924340834181b4c06a581ab0fff06cba36690d0206840351034980d400db608c684b9e7da414e59c960a3a0ecb13ec09b30936d46cba36690d020684034701a881abc0da606dd034980d400db608c69366c09228539432d2275c0c4848cc6466818e50a74049a462b012c421c68cbf448d22e3c1674336a1f1c853943121233a46644b9d0db28db6434081a101a760da606cd04db453cc139a9f3ccf800fd539dc2781a2be9152e3a2e455f9e31a7c8b3e103e7428fe6ccc326ddbcc10050bc28fff0553815501f340fbf03f0a261dd07c33fe73e414f8231a8691434921a041a0c0d5603690356c9e444f210c290cff9ca74f80051f4f8183eb4f70a7b5bbb98249232d90b8805c504c3816589ecccf6f1775054c054d0e8ee7b641f640ff53dc20dc8073c1cee36a184c3ba178737262b5cee414147b7415395f941249196c852402928261dd83c22180b2c0a0f1fb1239b90e7086e2037281b86781c100109228539432d211b8122e868e468f2347d0d020d06034201a441a5c0d3706ad0365c0db2069606ab81ac80d840dbb035804db474e44f36429d029980a644f22065fa126973e405c906430e9dd0b44883615750491429cb3c7832d4365d0d988d9b436721a041a0c0685068701a381ab606aa034301420080089174c25a236c9ec411b9dafc17810c08064e0a310544481205651149e0cbf5dce0e9d424d4b21065fce994283256522c7616391b5121b940de00dfa8cf513376c2b0b267609118d08c4014e5146f1a8a0aca062c031ca1631188e5c0a0802ceeb0bc30401677785e1829ca33d814fc05410973a1b651b6c8db7434081a100d0a06a206d30341c1b3406a19dd108860819a1b940dc80708039101cf1cf741785196cce9545ef817c00c3c0c3e02f6028f8130e0a0f274f01fb1266e3615674401e590882172e42c8016540b3407f145b783fad3ab00f6f6760a1b850dc886e20372837bc0e3407310737037e8412e99808ddd04004200a124913ae0f6f675421b941bf42097596d224d80df0945c444d11e201b8e0896040b23dfd0dd40e3b02120fd200ac211dc082906f9072b0397c57a6849042cc0f65c09003f4823c40f7f8200a18680b2c08860818a1b940dc8070803913aed82f0a32d99cf885f2063f031fc130e4e870797a28f8141e2df007eda4622740c28fc2ecc8746437101b844b8906ba0b74b14e09cc84e542002eef42f0428fa73043ffc1d5c0772079f03d380f508f5703d71397d9cce0cff051f1398116dc05c105c3016f00f448f1766d107a5828d014e519fe4e6045c303c5d146e1e72130f37929cb40cff051f0261c141f33be16dc05c11b0a87a28a350139573df248a93421e32130e0a0f1a61cd0c8200a1249119e046814208ede8343251a139144b5c9c7e875c03bc03ce81f2c0faf04c3828f8141f244a0800c8b4271ba203c08880751076b936783b0410010a7285e06702214680a804e2542a8015440aa40aa6075f01de81dee07e203f28261c0b2aad529c1c0539670e2261c141e2849422083a9d146e1d6a0a728987270b33855146e07769b3b0efb9b330401424933675141e08cf02340d66876f417810cb4863c063d031ec1db40f0f03c48261c141f35469bfe8eda03c48261c147d3666080085e066f7215400aa20552055303af80ef40ef703f101018130e059503ee228f899ea14e69bd4876a03c3136787ebd3684130e4de3077d81d84147c0a0f9a194dc042ca8283c147c0ec65424a11041d4ecdd902dd38b2832d232d9183e1337432ca365d1b3486ce43a321a040d080d0e03710359c1b4c0db6034301d281d3e12e725e481d917608075843124b038200a12490a72cd9d4467811a00b2a0a0f051f03bf96b343f3d1424a3b790f00843202dc8c509266e8d9746cd21b39448086810342034380978068e069301a1a48ad199099bc231c0ea40efa44c3828f8141f284a0c592cca3d8a1b86141f356e9ad8b01e02c88b7a575700da646d3a1b550d020d06034281b641b7606b10507828f89b0a854e0f87361e8249232d91ffe061a26b183e39756e07b65d88a1b941d2e2b6f0e380e9040cb2865843200325c74dc85260fca8b50d09408a6e02509cd487ff83f7d0b28fe7a1bde86f9437101b940e940e366c5f06fe4f8721ba01d34adbe1ffe3fbf1fad054c777106811a9f05e0432d334310bd005e9031e031e818f60ed707878a7881fb4cd4603f92165472389dc915b501b940e100e8f778f0b26027201001934207b8618283cb90b743aad460f896297e7a07f642b2818b09a50918d4348a1a491a4c8681068301a101ace06c4068382d792310047c09740aeb85579347523108680434121a041a0c06c1036202d79121c16820a728aeb46b3a1ad50d6c8681034201a140d00069106c381b500d200b5e54180246d0a8286ba0800853942f0333cc99de8a9f02a8015440aa40aa6075d81de80f400f9603f101018140e053954f1107481f6c87dc45930ac45150eef1a09880f3a079f8a78a45a44b5e671c1d54904e3abe1ead245a0b732456080085ba05578f0b112348aeb446da5bc8200a178592244bc74553815500aac0be703af03bd81f8e081b040f02f680bdc4ccd42c80e8e50dca072202c90ae787dbd3068755accc642dd03edd4752088646e50790640cb30a115fc46aa13910110498364cbb0f650b8f02e44c378200214e52fb246960316131ac1f0e85310822a36991b4e8681068301a900d7806ca06d781b641aec0d9f09739324816de0aaf03ef332650ba21cd1462302e3c9906057645671321040b4124916ce872e4371037bc1cdc1c14366d4c82020022dbc155e4c7f2641815d90acc3f414567020599908859c04cf8bf7844d0b0682b8cc7883108311832d874720bc0865a47ff8339c193c85d54607bf43820021245163cb97a045782059093485c8729739f20e8e2326832d8955a415f0c970248a14e5196c8f874298930710b520ca60557930d8199c8ccf1585130dd124c05c80822a36991b4e868106830346c0d480d5a06bf01b400db20d4606ab81b081b5c0b2f0973873459886057642b30fd050b1440e2080085395d8002059105c394b4226016850c4206444527828d8fa0d2cd0da3412490e948e96474d21b881b8e06e806f7839b80e8a06fe02482247d7ef6676209248fba42ca8e4715a5a06e508ab01be408824c1b048faaf8023142dbc3ef427be45f4307c98003a394a1201b940e0807220747815e40cb28fb7499ba365d1b3486ce434081a101a1c068e069301a188d388f8742dd04620231b197e0800859511d4a3ee90c24133746cba36691b3686ce434081a100d0a0d0e03470359c0d820da6036b034981b6c06c0034304b9c0b340aaf25e882cbc0fbcc6a625ea81e412310118d02dd1185815d68ace040b2236c624085a045c78644822083e1d8e5c3b040f650b6f02b282bad086411881d8201e4190461eca0aca05b92db5040142f0b2cdd099004c9026501d540ee00f56040d0103817b60bde259ea1640973407a565d98eab516df2db20b2a059607a3a1e89155e133745b7815941b2e8d9a436721a040d080d0e06b3836981b6c06860575a4b9c086411881d8203c5d91461e660b52059a25c3a1758194c4b411d56b2db47af28f1742b801104139c8e0e4371038f80e54072e056f1306a5b58eab596da0f1765ba92de1175c044104e726a591c1c86e20717814e113df22f608824b6f65b889ce822092dbd139c85b2047f87c3c3844110475b4273a0b7405960f450492465b23178183e09cf47072383d0e10870943710371c0dca0dce06fb81c381c5e0e7f03a5037981bfe0e36039c01be80e900cce432c2196519bc0c8e033702a79348c0bbb4250214e10b640c5b15d1a22e81176095a448f88ee860f819610e909fc1139f10f0659c01e89743e8c1f917f061a743f4a1225812164170544b9d208e1b6609228539432d218900c728da646d3a1b550d020d06034281a441a5c0d66035e01b640dbc069606bb036ec0d624b10429d014a80a520cbf424d217503dca08af025a22c7908f208f615af0491429ca19690a888a67029a0ead909348cbf444d81728129e8b3b160d28340c7329e203b003be81fae4af9424281104860a89ef9181079142724af3831d231d90c420c464b772e0a60e90fcf40fd087e96576016e1d56c14e5183e4a9d54190a728521a1c11648c01b940f788e97028e124a009d489d644d712a941ecc862c03e2223e80a624ab81ca7a256c9584cace10d72369923bef9ee092285394244818900c728da6436aa1a040d0a069103588eab824d417810c4806396513a36990bec06811f45a3568180e565208008539453f04b9d77de86d9436d236d90c9c0681068301a107d168d5603528341c76be89f7446d10448200ae90409c22b84020a2ec0d107e08b65093049255b612a312a5ec97f4370a37190dc886e206e381b940e340e6e03a301cd01d2e4a6775ab053942f0270453e1c1c0d0e3801b940e6a0738074b929a81eccca630316129b00f888a37047d014c45bd0063943108fa2d0c080c07028c235691ab68681068301a380d24afd60a72854158a704925d6aae904126c06584e7a91ee454f412450a7285e047b3218b094623e8b43020301c949407c4451b814c411f4394f4aca2256c1ab48d5b4340834180d1c069208c684ab824d410010a728a7a02a082a1c25ce8634036ca1b690db886810683034380d1c0d2f06ad835e80d8806d8034a05650605c13fc5cf2810594d4c14e50bc0862102fb01f11146e08fa2513a2a1c60104b9e0c728da646d3a1b510daa8681068301a100d0a0691036c836ec1a3e06b108c6814e5146e08fa1d372245d0a4ce95208008491429ca19690ae0059202cd1259493e4888f1d7ba309c0c24133764d08365d0d988d9a4757a1a041a0c0684035d01a941b6c41d203b122abc53fa0cbf48f2014d0ac7d277d93c6076e42dd0eab53d6e0c27099ba365d934241d2034083b990efc8da6760949c6640b927157e7a3bfe9386843224ec0eab570d849bb5f9ea40d861384cdd1b2e8d9a436721a040d080d0e06d3036d80d0c12e708c41271883a449a103c92ec103c652686182ce8e54bacd76609c849a124dd0eab570d849bb5f9e854f92c4c16e9d6b4307c266e8d9746cd21b390d020684068701a381ace0da60693036d80d0c12e72182907484b14c97f1f9e926809228879245b782abdd84427be33b432d938229f0e0e0681b940ddc06f00380038180e180e1f071701c640e4a0e4f073301cd40e700e7e03a083a5c1d3c492160cf819610cb28c8e0667233bc19dc0a9e45dda14b0e8fc32d92a5e88760370a37190dc88dcf43710371c0dca06e8070701c680e8c0705038c03a5c1cf60658432cad92c153c8cef029c233390cdc691a0a7285e0432d230dc0c380c3a03b401e109294494703cab24c17c520c1f20e9096290fe0bf3d055783fa90aca0aeb435aabd390d080541036a13578219125140f2ac91644f7c3058248a46219260868043412341d15cc41d21206a1a041a0c068403f82fcf40d740d7a0693016011fd49cf702e4049aa334baad8973a1b650d020da63ab10539431202939205c38390e1286e206e7039d80e909bda9226139a231a491c03f72ec108abe1ed20b72461607bd21594b6d41924833e1966919e3dba5802b40e7e7a3c9a7594f61a0922865a429081488148c0eb6077701e781f2e07d414f103e6d91f88432247f81e390b74118849b13aad8f87071c036c523ae0b2448f742dd072657f821e3a755a8c1f099bb07484b148d9747cf323b10d020aaf06b3bb089f9e87d0829caef2057a6ab6402482726408f007ba42350eab50f828c1f099ba28d81b2e86cc4340834181aac0d5b050d2285d0a2a864004cb826b80cb29836139d04e48d1f053a2f63395b0a730539432d2365d1b3486810342035781b4c0db602a2218e50a5455de91601e460b74eab60f2085e0645822f38179e0f5607e381ff855e248271faf0400420548a98e588765dd85c10019150840a026203cfc1eb42af1219307a1a3d71228d153e07a01c87aaffa449216407472b948094f05ea124aa9712037281be40e100722244984c782df81d66153d05927449488c43aa81d7855e204e4233b07608200a1785908088270264813280ee00bde098f2afe51c1c87084384a16580b2a06e20372837380f448f47496b837dc0e02070e073f81d101c6c0738037d01d200920891f4235011e0155e485803d2a2dbc0aca3933460f84cdd0cb2865846cba1b310c800c970340834180d8206c48cc50539462f0658c11fe079c55d9a84953d988c5b06678128408e405d11fbd8ae8d09fc8f36432c211500a600a4e060f8758c430c73aa904c040142f0a32d99052855402ab020781f7485950ade0ad492b3c17a8569684484199c86e50231237ac1cbe08b6141b048495788e68109c9197215fc12d7141e210050bc28aa702aa015581dec081b040f02f680b3520561f6ea3a974170c2705b7ba1e8249214e5741ec7d942a0829ec900e07de63eb82dbc72668c1f2383a24da3dec12490a72c6d223f391fa875aac70743728307c1f0e86f9038881c50146c091f428483ddd11fe04a04f8dab7a50c48065506d32369d0a24868106830265cf7a414e51f0e9c64755547e44e8a2485a37741249196cbad543728379c0df20490448fa23bd11fe0a5a243547c163da812490cb487de45b78e4cd183e13376383a365d1b348936052f014b009580681034203ddd34648dba06db019c825cf19ee0924c7b4449b11ed48f6e86e5039a8ff1514dc1d253d990deb037c9b2ea3d40f87a383a3e1d183e3a1e45b791ea03ef41785196c85f205f3031f818feee520a7285a9236091b488e5c4778453d029f8150c12e7634b01b650db48db646dba1a041a0c0684034281a881b4c0d5b035481a8413ae4785637721b880e941d140e3203ddd0bc086242288c1ff82492eb550dca0de7037c8124157a688ef423c023fc0a1404a042843acc8249214e58eb43ad543728379c0df2049055e9a23bd08f008ff0285012811bee9f1b450381b88192e05b2234b0997074de871a0e9403699153c868102980353caa4414e5196c84a1237721b880e940cce46678281c0cb4c6960ec991aa88d584685132e0abbc74de9b464d9c032fd1b4c8da7436a21b550ce80681068301a100d0a0d1b0697034dc1a7e0d4f06b3035bc0da006de06a30367c0d3c06b104eba11d8248a12490a72865a465b2307c266e8d9a4342034981b6c12e72383a12848ddc849a4371014c80e940cce4e8a0333c197e8c5602ea089251d1e874843a4a1b941b9c06e803780ff150e120df602752124113f4667675aa86e506f381be40e100e8f0248227590cb2851011df0400634b0764c2fb2057642b30fd05159c0621040b2f65409a012e705fba7325d37c1249196c8dde06f78381c1c1c0e1a038d039b80e84074602482af4d095404a90239012a017768a9e445f216c809f809fa0657a7379139c8cdb04f704d68537032980bac28364cf4a1cb91cbc8730447f81b881b8e06e9038d039b8366c8e9606f714ef865b306b0835441b3235908388199c8a6e065301758506c8a9e4397253a80dc46cda0e588e5a43710371c1bee06f875eb068e52fabf5a834a2eae11a1c06dc25cf0ca6141b219613d8a1cba080084915e162246908f408f7505b079042208495513ac89db028804d686cba36690d02068406d3036d825ceb7a6147d19da0a72c67e0cb5053942f0218a436708bd6429401909d3741b651b6c86810342036981b34133774df053a0294080bc65fce7c865fc1249118c94e444ab41a4a32e2fe72140414e50bc0865a431e031e818f607c9451bb90d829ca28dc0a381ee616dc46664242be2983caaff05de24f0b108d8890216be85a242e8aae8829ca28dc836ab40e0924853947ff90a010dca06ee0378037e80e000e0603860387c1c5c0719071b01c941c9e0729039a81ce01cfc0741074b83a7856de455f07fb83fe81d9c0f0622df81e518c2a843202dd0e4cd0c24133746cba36690d9c86810342034380d1c069a0351034980d400db603430463413ae461607bf31878153c853607c721281146e04a18b9b0539432d232d90a4c0a5a06672281c72eee2128bf814e60a728fff22eba15148be28b6e1c99a4cdd1b2e8d9a436721a040d080d0e0347036981a4c0db603430463425ce118822fda14b01efc851c50a10492429ca128129c888b6045f317c809d80a078adb0c5e7f8d04924e381177c094088b622f52307dfdfc32d974820659432c23378199c8ca6033b033b8412ebfd809d9053947ff812840a580f7e428e016e88b9a3e3a0924853947ff82a790a6c0f8e4250228dc094205ba1c99a4cdd1b2e8d9a436721a040d080d0e0347034980d0c107b48c6846210ca412490cb48cb647ff811048b340a9e4298029b80a6c0f8e466721281199e04a122d122db80b7c393343fa24cdd0d988d9a468301a101b7c0d2606db10fe883dc100509249b621fe081241123e99a842541b738200a12490a72852602a29158409d80a0722c406d880920891f425481281116c08fe045f220f8e4e41969196c8fff05b70e4cd266e8d9746cd21a040d080d170351036981b7406a006db0275c25ce456d452f014b0199c8f7e4339032fd190c39f22b150492432d2128129c8a097445b01640189e06394623832fd0ce4a1d20924bfca53ef443c4293015148a1e452145b702e180b78327a1c99a1e541e5c0612099ba365d1b34868103420345c0d3406a206d3036e80d400db604eb84b9c08008492429ca1969196c8a072294a54bd10ec0dc646e3837a8120e452a02502128414bc052c066723c690ce40cbf4ed9250d573e4041a089d283729cb065a5c6581e49164c0624031cae211343a55de196cc1d21d1cb0a1c0b200cce6274a307c20c8b86c1c99a39d90edc06e203a30f5d1d6b418e1133c5002090a445802002124589e484650233024bc0f080f0f020283bad89f88b6e1c99a4cdd87bc8d9748e71839865b307487472c28706672fcd489d28eff460f816e5c99c32d989b441d21d1cb0a1c199cc4e9460f816e9c99c1249196cc28d452d812b039ea04ec05dda19610cf0074644ffa1b88117606e1749904004248a14e516dc05bc1c99a307c0c2444b042228223c0ed00ed7020201d651d8e9337447d0365d1b348d9b434081a100d0a068e035d036d80d5412e7225b210c812349e0b429e011b80a110f7a71960762459302abc0b0486354a6905e0432d311758944863c063d031ec0fecb90d447d015c823108b5e48c906828249217810cb48cb6622da30dc0c380c3a061d83fa986e408fa224791180117c88b602502297888de333a0864152f579f8bd3858ec06e14371038380800853945038b1e409e084f261d622059132e08960340815a0139e869104d70afcd08588d1e422a0341808c28d7602ca90ec83f84e32c2da287f042c80159488c008be422a02c6d0d788d7a4340834181ace06822db50539444b0281c27943e3c0f92133761b5211b1e16414e50cb48cb6453f828dc0a3805ba1c99a18480eb20f8f03e481ee5266e8a5a06cba3669199c86810342019c80d3406a20350036d813ae0cbf4623b8848249232d9153c85300537014d8199c84a0466782e780942442a460f8e4cd16dc3a3945dda1642193c14e587ee8b6e05c3016f0726686122205b0fbd14fe0a7b051b814700eb20f8f03e483bac0f8c87b9499ba4c911b2e8d9a499a230fc0d020684046d81a680d4406a053f10491432d30fd464f40f26478da1e541e5c13374366236691a0c068406df034981b6c049a465fa4b9c193671428658152f8657076e593c8ff0408821c8b0e1a9c9e82002124525ae43d8423281198125e07840787810141dd6c3de1c5922db80b72258a5f9a8eff899ba1b311a0c069c06ad85064c25c17810cb4c35621d0210c8521a152f421f01b85865886e205b7016f01c743933430910e9486d48c37061d030ec1fd48f8f57a7023e886e42c7621d621a040d222bf3468f234181aec43b203f82165408a4b61608008b26055782bad0b0485687e890539434701a680918891a4237014f9c42417810cb4863c063d031edc60417810cb4b8cb2195a2db80b78438d21b5218f018f40c7b031f01f250fecb90d447d04621145c93ff0d05053942f021969186e061c061d030ec1fd48f8f43f8223e8164c319209aba29f8150e437202792225812b488be4235011500aca0917458da415834741a891a8c8681068301a000d220d1e08c42bf385b7016f07266933746cba36690d9cbc2c512001a040d080d0e03e321a381a4c0686046d84634231013e9123504004248a14e5088a088e03b403b5c0804040403acb0cfc7196328c43b121848266e862406cba1a040d3406a21d3f2997c279419692a5e85ba1c99a1840266e86cc46cd234180d08069c06ad836d8137c0cbf6196216f01d8e8c9b2b293ba639310bbb4e38074957482f4967e7a7496080085e047ff81310098a04c604c70263c0ea80756076f81dc41e760f3f03d303d3d0f5207aa03d603d680bcc0cff210c2307c147c12d7029ca283c130e0592217530c0c85d68b8620e9423da14021b940de00dfa070301c301c3e0e2e071b01ce00e820e972176b0bb81e2c8b86210e107480cb0c2870e7ac28da0ef8539829cb08a883be3c5a08028492612e30a010dca06f006fd038180e180e1f0717038d81ccc073803a083a5c85900f1645c3011044e600490448fb087083a4059a0e380660075aa8414449b012a009521c8d390d0539615c214f00a7c118d4348a1a490d020d0603510356c857285bc03d22c7d079bd074a10043cdd09248539432d30a0d0a4c429545b7016f00f4888fa214c81281116c429f4340835680db21535428aa11b014cc0917465fa54a868f41a380d44091a4219022f9112c277e0942052c0a9aa76683cd507481e8cc2872146a12842a6a8681035141ff9d6aaa0c8521a3a4c13680eae832cc1249196c8a5e03383af8854f229b80a6d09fa0dc8152f76230492465b237e80e000e36039a81ce01d2e0e9e02502333909420b9e0a9aa1a040d1c06a206ab0886c0ce28c3f213182eed0cb29d255dd3054bd0e1c2db80b7807a4447d0245d08d4424e12b50798429cb0935170c05bc078b21e911e6e8531047d014550d5c8684035311e5844b04f1a0e903d190c58423d078b23cdd0a7285310a28a47950d0206a546d3034180db412e7435d0401465b29649088206e5139807c38381a1c70038c839980e700490448fa6600082899d4447f01981e44c14e5196c8b8612c9308700cb286e5074b8ff1514dc0f374667228d8191c1e6a0e8c86e20370853f5d20c14e525ae41ee453d029f80a8212e7436ca1b690d020d06035101a94147c4205428281e6109e0863009f341f642190261c83fcc1f007a32189027843c59170c25925fe087c380dca0735039c41d084c38e1b01e2cc1f007a3216e98a1507490b2b06da130e0a3e02c91077916dc0b8602de03c590f488a0f0ba1a2bf88374843202cab1a9851b8f37a0e8a283c83a40f46429ca54410c480f37453d814a418ec91e02a6b059559b5386c1e2d0492541e274584e601c7002502ad90123e84905c2803cdd0f348478047f0ae5c08d43fc54cdf21498192e0a174e1b18f382b282bbd2f828c567eab0b6e646f091a446d93e983a523a690dc406e806f7c1ad8507bb94837f3af5838d306a071b439b90e7086e20372837dc0df2ebd6092497104a8205ccc25042db9b0ac1d190e9086e206e7039d80e121d842e7b40c9029ca3ffc829e89ef04ed9062c805a053942a2235790d0206a482a504004248a14e50bc08fff053d04b9d0c6406d9436d236d90db88681068301a101a1c06a206ab01b480d4a0d5b068381aa41b340694206421b940dd806ee20b0027dd0c080bd65db12225880dc08be4e75812691fbe895b044d0d6cc45bc100109248454045701189117c881642ca02558082a229e0934881645d30115825a414e50a88951281ab0fff03db2ec450dca0dfa0386010010bc08fff1ffe900581fbe84ec031203e39825892e7436ca36d91b6e8681034201a140d440d07035085b5913ae0bef163c8fa2d102c8c070302023dddf7c14e50bc0c111434081a441a7e411a02a22357d0d628d060342835180daa16d6431ca2fbc0c52fa2e09228539429905ec509348d46425083418541a825e0922853942f023ffc0d440d5e0369036980a8886394627818a4412e8614425082fbc1f1c96d6429901a85093486851a4f053942f023ffc150e053c02a0046350d22869246932349d0d020d06034201a140d440d560369036980d4a0d5b0354836680d42133707eb303210dca06f02064903540f6cbffd07efa18900c7296d64314bb7c82f023ffc0c58063945f58fa2d0c0809f7422a0189008c485941fbf0590816b0fff03840704509d48b7b07c7226b80fe888fa0c25a14610a10864e02370ed7c30a414e511f4053108bc891787ff902c932d2afea080284624463302951bee8dfa437101b941c1c06e40a85a13a9107e5c0e09248fff02312231912ac0591025023f7d08b23f905fca211407f1c86e206e322dec1c0e0e0e039001d185fb88dc704eb2bd101c7e101a026b22b7c15762bda1ffe402c03db242f4231a4080437281bc2039c14e51ffe1c1145b702dec1f1c87f4451b823e80a623b174973ac021629c4d800a728fff03160d88e035c3ffc112c089b39d90491429ca19691ffe403a45b702dec7fc287f4602784b9c575ebb175d178369d0a680a6707efa3418197ebf51024d273ad0d2c0d4606dd8e970112ce9de0bc08fff036ca1b691b6e8681068301a141b4c0d7a035c818e10c48062207efa2bec17ac859402b50118908a82c6e1ffe40304973a1b650d020da6031c218901fbe85947f19053947ff8ec5d0a623e3a0a728fff1d88a1b940de00dfa03860387c1d2e401e45438463575703ffd1fbf0fff1ffe83f7d802c04ec1b14100107fc2fff208028492465b2296c0a5c152e5dc10128172128676033c03168116c08be4ff9813d0082884e134b90fff02760fff116dc0b7b03fa2c07c7c741650abb412450a728cb647ff871c0748214cc47c72b7dd0cb28594064b833781fbe8cce4653019d80fe884fe504ba23e8135c04a11df78eda8757018050a890fff05b702dec0fe893b016298b7a057363f5118ed09ff4280212e913ce04e104eb2241d1c1c86e20de90fff02208de8916dc3b107f430c5e045b07e5908c488a6165d0dfa071b03a5c76eed8be4b24bba77791393345b7028f9fd7c1d291d2e874c474d21b880dca0dce0374037bc1c1c06e4039e01bf9fd343ffc7f3e84c21fd3afe8156de8e9752eb1ccf87ffbfa1829ca3ffc7f443ddf0f2925c47f150b6f0fe90441762105ba0f290fff1fc70fdf8372837e9b0f4178573b80afa42be213a91576e7760802849242312af7ce75c1189628c73ae7f082b6f7ef33ae7030d3f76829ca3ffc76ee2b6407bf228d87c741d291d2e86e2037281c800dc8073c5b973f580ceb119339d705b20ca90cff030d028f875ce0a0f1fb5a1c811c8c8e474371037380dd00e7603a401c28dacc10057eba8afa42be21b880abc0e0e15da04148507a9e785dd215382ee41b880dc2ad4e110e1dba0dc20e7656c711a21235068e4bca8d1f85d3849a88f20275dc42419691ace92780d6b084e137f05e0432d2311c0c440cbf436ca99906db4eee47cdc236c95e41005092488e7023911b2844d08168316022bccb2c178117aca9ac4a178d9a8200212457dec84090463824bc1dde0efa5f898fc791cec8e77439e239ed0dc40dc7037281ba01bbc071a03a301c081c3c071803a0037e80e180e9706e78ef2079ea1dba20c83bb705078fc310e948e97437101b941c1c074603723bc7873721ce10dc406e5073b01d281d1e9ab2774c26ac5de401d191d1c8e8f43a421b881b8e06e506e701bd01c5e0e3e039501cb81bae0716039901bc01c6c07097d5904014249214e5785686e5037601bb80de00dfa070301c301c3e0e2e038c838d81ccc0738073f01d041d2e0e9e03a80f5d10e8c874843a4a1b881b9c06e8037081bd01c7c072a0397039d80e120df61f42a307c7d668469049d81de01dee078603c483bed266e8d9746cd21a040d080da606db04b9c0b2a0efe450381969196cbeb45f4383339199e0cbf462b21ae9d820ee78249232d97d5c85240292b2c79de40283c0b2a152f1dcd05cf53b083b991f4f02eed7d3ebb0342e602e6814be69060b30fa72175c05d679130cb645db8fa5c199c8ca67b3f04014249232d90cc00b9e033807b31153c84b604b78a125107ef9a20bc08bd6430a2a7e46cbcf24918b49a5a09248cb65d7b8f9f90a48052503bcb2c7829caf9cc140ef97e09228da6436a21a040d080691068f8f6d424d41005092488cf023403bdc0f0c0789077da24781dbc85ba6c2b05e14b9ea6725117c88a744d3017d1194e0c1e0b6d053942f0219697c8c863c031f0ef2020c80f2e4a978283c7498173d4ce4a1ee1132e1d8404d701f250a6207c0451b829380a189c3627ef040042f02f8e90aa0055102a902a981f2c07e2029ca16542a5eeff2755abe0b42190ef2020c8059505078e9302e7a9d841f170f8a5f14412450cb4852102910291df01cef347ebc14e57b68bbcc1d25816e80f248f1b478d21e310c480a4e0316014c4217a1360031c236991b4e86d54340834180d0a06a4035e01b641aec069909738eae5d8bc12450cb4bdf51ef1a14840a440a47083201654141e152f07cf2e9042e7a99c947afa4c94132e09ae027ca1890638a1a920a7285e0432d2187018763b064832036990d0206a40507854bc748219c947b7226b81f1e853109f30595196d0f6d17bb0f74e146e051c0507854bc2e7a90640ec207b98507854bc2e7a90640ec23bcc8200214e50bc0ba4b0bec8283c2a5e173d483207610773405ba03c621e491e34862c0557829380c481360031c215d91b4e856605670341817ac881646ab8321ddae4235c245414e52a5e394203f421e45141e173d4832076106c30301e03e221ef11ecc8a4e0312018b00a623b17431c25b60973c12493a6a8598049b04c210b6abc9242b704829de1823fc48fc17810db28db6434081a100d740d9e06d30366817ac8621031c22c585008859c207106d9436d236d90d020d060342034ec0d380d9a027321395273c3ba209c10fff1d56a2dd91b1ca5f539c10539465b2f1387a4207ce03b003ed81fb40fd707cd8ee984d58bbc8073b239dd1cf4879143710371c1b9c06f20703838381c4c0e3a0396037a81c7e0e5e03890395c79e405981e9203339199e05950507854bc0fd0bd25460f818600c2c3ca007b322818217a301e1e9f032bd0cdc0cde0d233c898200a12490a72865502848f22512b6093605d7076253a5005c802360cb1d096c096f02da222f915bc8896040b8f29508ec0a4f051307bc9e3386598653019610c2cf24a080085e0465b2f3f10aa0055102a902a981d760f9603e601f880fca3ba61de403c7d0b743d050667232980bac06584657a2eed183e064005c70a6c8575414e5199e05950507854bc0fb8aa9d09738281d55ccf3e979e6ebde79c085201dd30ef200f1c85ba1d56a307de3541005196cbce206672a82d0c8c05cc15c22ae01195e861802d882d39169e8b07021105628653066ade39cf1a9183e1064430c018581cec8e77473d239ed0dc40dc706e701ba01c0e0e0e071d01cb01bd40e3f072f0395c1b9e3c840248a12490a728cb642ca8283c2a5e39335432072c4790e05981e4903339199e05ba03ca81e49155e3ca0141fa2818217a2b0a1e44a256c126c0bae024d274a00b900a9e44b7822f9112c0624160d065a44a7a755c0d2a905a23e9049253680eb5579188936032a83238792c0482056f05b68200a205c09c204d6139d040146530175816ce85b542180ade862f09b404dc8eb560924bb7b09410492465b23179e40c1f6477903bd2755b3c7306672ae48541685cc0657a2eb8570085b1025023139169cb61b02289cdd865301758195e8bbb5d81a2d1833e28b6742408ade832c21965194c0401465b2283c50c83ba61356233392a5e0e764647033780c8a066e037102a79348c0e070707014e109d489d65368027e809ac883f117d040142492233c08d0093b03a881de01dee078603c483bed4d588e764371037bc68040ede42dd0f0e9183ef0b60a728cb6432c21965194c0cce43bb23238146e0eea42370f0b0266e05956b653c050d9d0539437201be40e10073c07478281c0bc2bc03460f819610cb28ca702fa2192077fa3c1943c4bbc79e0ba1e19de3c1005092485395de3a233c08d0075103bc03bed0eec8eea5a0104cdd146c0ede4367216e808dc0d0e111ead039d7b8efa108643bfe077dbbc79dfca3bddde3cad510fb88a8756493bf31df921e240fb23aad5d883bd283c33bd19de3a1de05f98efb20a728a7a0e5412e78200a1249119e04901dbd040142492ef1d119e046803bc03bdc0f0c0789077dad0081dbc853942f0a41900cb08ca702dd017d10eec8bea051bb62a82dd0f2e83eb03f5d755abbc802dd0795829ca16e81e368a361e3514fd7621152f3c7f053e569d06242dad1c961faf040145d7023fc680485b4420f391284cd01330ed2c261c2a7ca816130ee50e20ee8df746fd21bf90dc406e5037401d180e780e9a4b39153e1d792a8140dca0722039e0765d5f3c4bfc0dc28dcf437101ba13f9c10010bc0885704db015d917ec2f5a080084292833106474833aac0bc30539499ba4ec1146e1f2a75e828c5467f832bd53e40746474723a3d0e9286e206e381b940dd006e106fb81cc81c6c0df6509d06e146e7a1b880dd00e0e073dbb6d85f78614829c22d888f00639862b0174833ac124912f6097f0941053947ff827593b080f8e47bf214c4a9c417853994157113ad0d5e4358a1a040d0a0d97036c81b555d7c181028c4178117d60bef13cd05e045f7817d8287411c1d12c1005092485e1465b29649381a1b620e3807c380dca091f42482ad900e180e1b071701c64763a09da1d998652c3938adf7432ca11d008e2083e02108108833ba977f457ba12d80dc40c1b16a1a39d80be88cde05fd9d248200a1249196c88fe042f8128109d484a90384a2a791b9c053843a4033bd6fbc11d008e23ac157b1977f8200a2be90af88422313904014723aaf390dd00421038509d6829cae9f42a241005762219c9481f338f8282ac829d85a72c4832417810cb48c3a15f71ccf0e588817d2ce41594575c33fd963c178157a0196a0c5886ba09248dfa039c3af38200222b8109c1020090a8226c58341104141ea12650702eee0ed00ed74d8519270925059575df122f17770dfa039c03a5d6144283c19fecd0615f4857c42752275908620846082905e14370a373d32e886e2037401c801cf61d97057d215f115760c1b0be9091f4384a373837d41a04a1a42dbc793412491bf4070c070f838d81ccc073803a08748c250428b9192e7c6e080085e0430301820136c17ce0be0815d91074205a080285e1440b8108815ee8c1b15bf05b81dff064914bf118d75533a850cb5062c74c90491429ca19690a740a67029a0126953fc32fe149e151219fee87a09a409a63a2f0a361eef04004248a14e50bc0853c029f0ea54102c88ae04fba26e810ae0bd6458f2257c09348946044d82c1917ec484e0800849142f023ffc1134121344cf820e817ac8b0644a3025e912be095e058f218204fbc1a450d289f350340834381b4c06dc2e7d062409e30d5e4358a1a040d0a0d97036aa5aa829ca29588b6c14e50a6a0ba70969065a4c9a0326c65fc565c2f0412450a72865a42a2214c814cc049a465fa1728e9347524200414e50a6205444294814a8452690520800842a137f0491449301290128e04a5046b0cac4235c484e092285394f870e53d5a86895b02980480424d41415d20c1a011a0e86864be721a040d080d0e06d3036d80d9c5dea0e8c87484371037381cec07096c3106e503723a30871b01ce021f28bbe4249232d953e6912e433c94f095a9aa06980fb0508200a1b900e100722039e099380828b9dc16f904e98267050e8200a1785154e055402bd0fb78a1209cf9c998e8690f4485965a753a15477b03be90b2c0a3e726b040142f0ae4ec73e68aa702aa08ea41f6e8a0f044312a18249211080af492a1439021c850e448e46454b828380dc40dc70372837381bee074a06eb81bc00e7010f9437d02ef9092084aa25e10a3e73b505394623014a0d0ec7e382f042be90af8b9e94423018055ad4100573c604e8421884148200220bc9fe4178573b80afa42be213a1157e0c1e0be91b370bc308fa601105395ca10281c737884321cde83e6c1fae39bf1ce701fa10b2ab82a0882152f43c8a1b851b9e86e203740b7a50e8c0e7b16f4041900fd286584653ab7982208b14c3c8c1658ed5414e5730a8cf7033e029f8150e39b45ca18f9b832d2e618197e86d946db236dd0db88681034201a141a1c068e0351036981a0e06a1034a0e62c13ae04e4733b0f6643f421419c87c100109228a0f14f103d99721e386c03f421e450c4804f2563c8226c102c849a423c8246960341f1272822e0a42c8016543ab01fa272863f5e141e29e207cd83f5dcbb414e50bc086290d9c22f590c820a5619b5040042128213c58f4311cc0fc12455c14b86c0f87016400b2a079143f42b7a5603c272206d32369d0da88681068301a100d22069606bb01b081b5c0d1f1ca7a256c0934b95923130624029497ab8200214e508d805c8048ba1098102c84181ca5ac0c8aa141249094084a111da2482820021060082c2c1a0dc886e514f9a44b914dc53de0b2ce4d6727e85960507a5d3829cae1b00f228a370f890fce07ed21658726a854602a4b2c7850782219504417810cb48fff02b80e2c918ee063c063d031ec0cbc0ed7076d03c3c0f120f5b03ec83f380ff40ffe02f283fe9130e0a0f72370595579f3914428d014e519fe3915451b87c99c360f2e896b833fdc804216c20a42469539628ba0b2a2b6a57d70b8602de03cb962ac1fda092486f006fd038d8412e84a0445b014d83a9422fa0a7284e4051f0e1941e5cb8e442190462110ce38d2434021a090b2005950340834180fe48da6034e0356c71ca89ef04df0189018ec8a7a09fb87c98eac07b89c600e3440f70b8d242c8016540fe4862c0822a10011b4c86d4434081a100d0006b502bc2b1f09744c75d206cb2090dca38cb03f922c980c48e32a0b2a55da0a72b8c74543a86d8200231d923d6922e46d321564159c45ca2a5e86e143722373d0dc406e503740c5580e8c0e97073d81fd920c805bc4b39053942f0219691ffe3862461b030dc0c380c3b065f01da00ed4078403c303d580fac0fc703fc01ff8178c0ff744c38281c7124b89703caae2588c4433fdc36c1a010d020da602c90638829cae2050a340541053d848dd1b4e8d06069b0351871040795451d0147009e0ac7909a30cff70d90400467f8e1b40f2a8592031c236990da88681034201a000d220d1f035a846352e0c36990da88681034201a016f6c28fc141ee1960a728a76051d028dc09f29241137f0b8602208db15455c3ffc6c2a07fc07fd83b381d9e0f06078381ea01f4c0fa703f083fbc25ae0a0f1b260de88147ce1360924891f4e8b2d3b829ca3ffc09c8382244bb013086c3c879446fba37e91bf686e20372837381c1c073c164105cf520c80f8e43db276100a620a3707bf229387058918843402426527ae8681031b1513829cae0a458a615121abc86b0434081a100d000691068fa8509be8a2bf80b24053947ff8e051702c07b6564121b942aecb6236ccf109908c4357287ff81e516ffe8cf615b7a3a5d0dca2c8203db25f646ae4918f4316036990d020d6f057d860210aca07f442df1ccf82002100509248cb647ff8db150b7c07f44bec8159458088aea42ad02ad850ee84240427010946fa407b6564121b940de00dfa0380038d81d2e0a9e4537014d8199c84a0422902e7c117c895a44fd011c4082886e146e7a1b880dd00e0e073dafc0884cb70887ff83f7d59aa8b261391046200f28853947ff831782fb237ad467b0152056deade95b1a81d291d2ea9ba06d321b880dca07b64340838380e50073c031601a905f808b2e07c7226b808c485312acd049247ff82abc15d4856503fa216f8658e9f0e0e8b0c8e4fbd412491ffe054902a502a580a8a378d07efab355164c272208c401e51155e17d90575215940fe885be0f8706d89369414e515fc374c42a0812491ffe04e402c905f646efa07b65bb72229814b626e30a709f9687ff8d5c92132062c08c7a46201b4c879443408db151ade05be057d81fd10aca602208008cb647ff8b2090dca070c070f81cd41d2e075002760d8a00f28b6c542df01fd158088565057522ab80ab40ab6143ba1090109c04251b8184a05189e09ff504ba22d814bc05d92a01040047ff8d9a9090a36b942c805f646bfc36c542df01fd158088565057522ab80ab40ab6143ba1090109c042602128276c66b4370803db2b20c08028492462f037e80e180e1f071701c941c9e0e7e03a0813b00afc371a4229012b014bc36d802c4210510c4c86e1496f9d108249214e5196c8fff02502825d116c0c4f143a24a051f1c8660053d04b9d14be86da46db214289f0c14e52de4b69f433e029e8ab24325c0cac09db024921785196c8fff19ad0da7c0f6cb6de4370a37190dc88dcf43710371c0dca06e8070701c540e4c07450392839ec5f8089d642bf018380be886544e88013500cc00a5f4ac2812b02c441005082884501b50a1b941bf40492462f01bc00e4a0e4f073f022f90afc08b60250212b014bc04a902c4218993a2084d50707a47ec423c100509249c700f8706d883a2c091f4250223f8096a0414422828499b38ada59192e040047ff816482fb2338219ad0da510b7c065603fa2159415d4855a055b0a1dd109c369f03db255d90dca06e4038401cf1b0c417810c5813600b7922f5925ce8609436d23418368c99786d1a1c700e08a6d880920891f437281bc0a63410050924b66202e00231908c4845002290c5110dc406f206f78381c1c1c074617ee22178082886e446e7a1b940dd00dfa073d81281686404b50477848e87ff8d5c8580807b643fa255d90b7c704a1ffe079457e6362282f0216406c4291884becb34f82f0a32d91bbc8ddf437821b881b8e06e5073b01c581c9c073e074301c201d1e10640b9ea32b9143c0600066f05615b1d410c9b16c1785196c8658432ca3378199cb63d5403074a474d21b880dd0071a037f0d87854f4178517ae06005c330c5e064b218980b480b470b130dde4378a1b881b9c074a071b8adbc54f4b80029cc3ffc088236260f2905920becb5fb829ca3ffdb11c14e51ffe3622451b8f8e82c9362082c805f644e7ad7ee092484c0025f04a08378037e81d2e9a7609d4a87c13ad0ccf197f09871af3a16400b2a26c214d30d6c81f740fe603bf03d1c1f3e07f107ef03e781d8c0cff051f014e56be80a070bec8d7f5af4cce09a00c9cf46886040042f022bbd0af0b29e42b301071682414e514fe05410bec8283c4e0c32385a2182bbd0acc29b0302b07924507a7069ad80d6c865182ff207dd03f980efc0f4707cf81fc41fbc0f9e0763028f9ae7c1249170c1d160bd42495520669d814372812d80dc87592141e0cff1ae18a318481a8b8602de0c8e125ae311e429ca28dc3e2c14e5086404410a97ac8e10dc286e4563821b880dca0a7f0737037e81d2e2c28160207ee8212081683a88bfc877f4100509248539457f0d0710a340a7f02a08b0006b32841204130233c08d00f0e03c50283c0a728cff1acd03b79146e1dda170ca1060924b570429003ae81dde0f3e07cd03eb80fb409371ac2a10c819fe152f4370a1b880e34286442830d5c83d84100519fe0a0f143221c691c6c8e37437101b941b9c06e106ed039d80e1006f10a8a01189116e885e339305920becb56082f0a32d96aae85f002f8819941dac078503ea8d57c141e172e42c905f6466b41188695f17c265cd0432067f854bd0dc886e5160203fad0b78ae3a0bc28cb65a9e217c817cc0cc7076d81e200fb00cff1a9f03cbd141e35434219054bd0dc286e203a30b01164f4d5010b7834451fdd17664b97903185c30cb64bb3433fc09248539465b2d4390b8805c503b301e041e9c07d207df812700bbc8e6e439c21ce50dc406e506e701b841bb40e76037c81c200de2351a0793a14700f7c90640507854bc3b08275a4b880a0f0231254500b2408b743daa4264684e16f215e9a2de87f3c100569d684851a83a1044141e0441514934f005c30af3d56d406e5037c83a3c69e284004200a1785154e0555077b03e5c5a5a044108ab016482fb2335a19b834ed92e21df38200a178509925c520af0ac7c267b34cb03b701e381e2e07900753816482fb234e042190ca2963d4d331141e28c6166d299785e60328802de0cd6862888f264371015942de40dde057521e31155c08b6166095148507af02829ca28dc0a380a0f1a5e0d30c1f0e079c59b504014249210400822044802248cffc230cd2d10ea4075c02c905f640b7807645a21934582de0d2b40ee807ba1a228f7b994f22ad82bc42df80b780f871a3e8d26168d0349b421f054bd68de86e146e3217380dc40dc7073701cd03a4a177a4cbc2f301944346f82492d224691c952f4370a1b910dc406e5038d037e8924412494cbc2f3019440d14425041249126c3480178129978096a2f301a3d04811a2d410c80f822c040f8d077003cf0d1143d2c124968de34511a3121281096a2f024a97a1b850dc40dde685d040142a28d1a0288c88761781221797f2c124912de07c103e32bc090864b0120924b45102502d1690dc4071a054f22969a2ac1b840e02074a18a2054bc937437781c0e0e0e03a3344286fba37e90dc406e50703838380e340746037201cf0153c952f6865059216022cd688c441005226a8cb646e321b911b9e8dc7037281ba00e040e97073d83339175e04ba422e0bf712e7a906417a2101a8200ad09c08288dc646e3837a8684a241a0802842e229b04014249212d408c4885a020a237191b8e0dea120f2c000200a124967ea33c0420902098118e08cf023401de01e1c078a067f814e5140e340945c30c8dc76f4283c147c2841076f2164866b4118865670a3f123d0539428232e086ef21bc10de286e20372837381cec074a074781ce4b0841005092484100208811200892044a049f024fc0ea4075c076b03b6c5bea0a0f029ca11851bbc8ddf437821b881b8e06e5073b039380e100a0719e681d61678633d2051f070450b782c040ec90a3e145203a9d23108592213333c302f0a41905f808a3e04eb213880be886010e880b0e82190110465663a9e0a728a0719daa1f4819fe33b7160203f9d0b78ceda665e0a0f59b73398429001e781f2e07d503ec0ce9d6754078e467f8c8dd63d412144b88b28d56d533a4454d8ce5c8034ce800f1cb28d028f1df38200ac8dc56d42bcf4ee481b940e100a0f666d0cff671d049243a523a69245086e20374037780dfcb32e10be271e09248cb65997210c8665e33814292014941e7c0f9a07d701f69963ccdc82f0410050bc2b3584553815541dec07e407e78b4b4579e91560372816480df20e8f66e1146a53afb34e82492283c08c488c644530cd6823100790428f0af4d24aa84b50250237dd229886e20eba01c540e4c0caf57ac8287c52fc6ef5188e5f7e0bc0b34a43c28283c0b2417d9051f05cb92310a73d034325f391a1c062926c9334343d70af3d0dca07080507828f898f4ccf5141e1031437283a3c147c5d9a56d42bcf4ee481b940e100a0f0200ab351655685ce0228045580828afc208c5323764f1332543b803bbc1dec078503c40cc99646ec9e6141eb5b665928485196902e18663c330047abb28e824921f901f9e2d2d15e7a4558147e05920bec8b0100dca0aef43ef21be40acc152605078110457a6b2e604632567811fe07b24453012812b7815194b0721514947416482fb22c040577a159865cc0a0f197b228fc08825cba0882159e0818aca4c0dca0bbe45dfa1b901d1e0b9b1975228fcbb3432d957d60cce42eb07b482f0218b0218218155399852d8973c17810b2417d913af82bbd4b4e5f2e4b8866b60e8c8e8f437101b940dc2073812e22b9d8249232d90a480525079f03e681f5c07da05c332c79961acacc78f4283c147c0a9e4a98ad43994e0cb01646eca2a0bc0b2b24973a1b651b6c868103420359c1a0e0d9a02c902bbd4e665f2e59eeca7a141ecaa60bc0865a431102799238e05fa241f08c64914acd482c905f6415de85660c0aa2c58162e275a03cb03cbc1e2eb5b60800b2980bc1040042f021e4159ee05920bec8bd184e7a26e515df0e6e439ca1b881b9c06f1629107ae57f30b860f1d26c2459307629602016f079341148118c8dde46efa1b881b8e0724071d839380afc05e142e7011485b004a8a170c3a9a170c1dba08642c0005c3016f00f2c0790079783c9c1e2e076e076f03c780f1c3238479322bf8649c0a0f04ed816482fb20565057522ab8156c325a4a35210d0392a9804296b04004200aa1dd147c2f024212010945e6004144940ab3050c587b3e0a7285e0433e04b9d0db48db646dba34180d08068506bd036680d720afb0507828f85e0485920b89a11504c06456a14de12825fe41e4a0922865a42428c75d0a400521029102918148e0eb6077701de01e74079e07cb03e5c0fa407d403ea83ebc0fb00f9b42de01f410b2405651905a10c8231086804683a283c57fe0a3e034081a101f3c8d67035c0bc0915d48afb022a015693cccc50815de8f9e46b3a1ad10d6a8681068301a100d0006a406ad035bc1a8c06d4057d8283c63ba0f5f451f0c7cd135c07c1447d051598f0a54bd0dc28dcf437101ba01bbc0e0e073d84190139e89970922a13c1112c06220230a1151397cbc094cbc08b617982fe58200214e50c58118f492082a1d121410010bc0b19f420501310098c098e03aa03b7c0ee20f3b079f81e980f5207aa03d603d6863881e8624a013c20b240539432d216f00f48974342b28283c147c0afe18d4a10c815de8d67435aa1ad92f828681034201a1418ac0691036c81ac00d200cbf429516ab97812997808a830ef03cc218b009f492814352a466c973c17810cb4b18e45e7030dc0c38076803c203f5d0b780fea42c9018e11b4cade8434081a008c44c6291dae26c242c9076082f021969628285e8063b818f018f40c7b078781e241eb607d907e701fe81ffc0fda42de01fd962ac84320433810d82310868043412283c147c068106830359c0d8206c402c90159416bc8aea45ad223d8121c0aaf02e8842c5167e87f2425082e384cbc2f0242ef2bcc01cdc86e262890400563b0c534102c847c02b402d791b0eaf3d0d8908db055b01681432e91df0d83046244632114008a404014b760492857f2cd582002124516fc05bc188f21024118e0464023281198119c0770077783bd80f02078503c402018124e0efa4f5b83bfd625205923c2104320507816480aca17d9057521568c4dc236c432c08db055b0b3e820021781613a8a9f02a8015440aa40aa6077b81e800f980fbe07e301f98100e040605e383ed91f76b10848c6ac410348cc40961f492e7436ca1a041ace46ee09228aee46b3a1ad90d020685034881a41502410c810de0a0f051f0c27c0fb8a65e187781ec561d495720db304014a6a8bcc05e04845a5e630491429ca1969619a30d3429d014d0197e8c47186a0c3580934869143408345c0d440da60227031bd09f013ca08d805c9167d11a90d8505395868214a48db41245093495720d230491429ca1969124c08f605338c2d00a888d5e46afa1ac10d020d0603420361c0d180d3606a30347c16b6844e048ba2e9c08dc1253197f0539432d214a8197e8c5705d382d6d56b20d874362a1b190d02068403428359c1b4c06a606df834e815d4b07f18df0afe05932aba97d2210c8141e04015841a1de41e7c0f9a07d701f680f9cabff051f03e7d50c8871a471b238dd0dc406e506e701b841cec070803788be9d7e04c20060e6afcc1f6f2fcc1df7049142f0219690c620cd704ef027d9197e94c144b3019d5181e26fe5f7e2ff117e6010010922853943f4a1fa109c80591180f0c07c60a08a7e0973a1b650db486dc4340834181a1c068e0697835e80d8806d8034a0c0b827f8841604170245d11ec049a42e412ad8200212450a72ade95577836991b4e86d44340834180d08069106970361c1b5e0d760361036b81a3e302e09fe21058105c0418048ba23d8093485c80eaba2c190b448a560527818843224100109228539421301094109e0917423601269174c04b445afa2c790a6a0629193f08fa60350539454384635262ab7a608008491580404b9c5bd28da6436a21a040d080691068f8245d11b6046c023704ff10934884e326f04004248a1b650db48db6436e21a041a0c0684068701a381ab606a9034a0245d11b6046c023704ff10934850804271449859329a697e601fb01fb607a2051f010055fa4881717812100510bc04590249299785fb886e206fb839d80940afc0422916db86ef0381c1c1c08c644e7213a908a40618030b0406826b4100524502f02532f0bc845e601052231086804683a1a190d0206840687036981b6c06ce5f83085e5f81059257430a3e339304014249232d90b8805c507a701fe41fec07ea42ef239b90e708739437101b941b9c2bff051f01b841cec0708037883f79339284624463221789104100509248cb657c10bdad0b8805c502e301e081e9c0fbf03f523f9d0bbcac53163b0bd205e9c0e6e4737a4cf10dc40dc7059301b841c9c0fde57b2a10900ad00414457721140155c161a08028779079f03e680f9c87d1566b2b1d858a60a0f17b2a1090147c2864438d238dd0dc40dce037081bc40828952f022808c697b121fb11fd6af4817a70164899e4100159cc205a0dc438fa5c300a0f17ab2bd680f0007a507f701f7979acbd40200432d917360cdf0b0b0fdb07db810015e728efb43c02b1d85e8c205a1ace86b6434081a140d22069057e7053949d8a24082c905f6563e4178517ae060e026b2287865741a210d128681068301a380d24afce5e6a87a256382b14d7994b14c5db2ac70457f2cc3979084148228023191bbc8ddf437821b881b8e06e50392039d81c9c073e0384015f85dc25cf6092485e14370a37190dc88dcf43710371c0dca06e806ef038380e2a071a03a30376c2aec0e7b0463222dd5c9490640b9ea114812de0ccf027522a7914be8a1e16ba101a8200a178508c4a65e06ef2377d0de086e206e381b940dc20724073b01c581c9c073e0384015f820c8173d42752bb84082889c602fa213503a20060105872161508a40b9b052f970d8200a317808a01162042301619161c8b9b0c4d04004200a1fa55bd02c76051f020590848047c16f481fa15d062e1102bf0ba7c1ecc862c0637a30fc5d6404144a978114008c494a246ef2377d0de08b9b02e701b881b8e06e50b86a39d81c9c073e0384045acb9ec12490a7286e1437221b880dca0dde06fd0118508a404a046238256c230886810347024690978136b5a3304925739254bd087c06e146e321b910dc40dc70372837781bfc0e3a0393039b81bd40702070f01d001bf4070c13558118509d80452167e812810a6cb5ce0924ae63445b0b9c92a5e845c021f01b850dc886e20372837781c74072606fd01c9420f0b616196c9228132f055d92c72163b0372859480dc80708039e033392e2093230537167e8200a3d990c580c6f461f8b8c424500c4717250105108a008c646ef2377d0de086e206e381b940e480e76072701c200afc173d44230b0e824921969196c86e146e321b910dc40dc70372837780e340ddb0463222dd112c095b025c025bc256694aa054f22e38199c85260956981f82f0a54bd08b8043e0370a37190dc88dcf43710371c0dca06e80707038e80e4c07050392839ec0afc1064058722b190c020bd704e389cf820a8b3dc5bc407e943f42b14c5bd0b7a60e488725437101b941bbc06e40a9784628507828f84b149064439e239ed0dca06e80819a373ca97c2a1c25ce86d946db21a040d08068e069d8341d4f641868147c196215361006543704618218857c873b05f4865b21990110ca7a60d220d1f034f046354f641644ea7436990da88681034201a441a3eafce09248cb6467f8b7290b8805c503b301e081e9c0fbf03fc83fd80fd485de42e0839b90e7086e2037281b841cec072215028765d5b0410050924adb242080104408900449049f03b581db6076156de8283c230c37790de086f1437101b941b9c0e7603a503a3c0e720a3e27592d6803e701fb01fb607a2077d83edc141e2d6d45bf016f00fd288db16298b40c147c2d714a97a21d80dc28dc6437221b881b8e06e506ef037f81c7407260737037a80e040e1e03a0037e80e180725074b8b5f80bbcad755355813b05b0a845c59fb05e14230a22d85982857e0563217f8587c1249196c8b9b02e702ed8199c84a045378b5cc5a583d9a0c1c32ba116c090709750401569603d994db055da579eab6a0372854bc147c70460bc28cb642e08b4d85aba85f1033303c38141e0886051f2bdd8200a12495a988412049d81e28141e0886051f018683822945b057d21b940de010f942c21ceb8249232d95a848524029283cf80fb40a0f15fe028f8e074b4f9110c0a3e0507a9e995b5077245a74b4e2096c128257f60a3e285b2a050ecbabbe8200a1785154e055403be03e680fc80fcf15d02bcf8229110d829ca19695a32091b49cc21a391a3c8d1f42948225c0d020d06034201b640d2c06b004a7a15110b92456e0a7285e0432d214f00978118d49c3a1a490d2886810683034381b4c0dbe036e018b018de8622062382f59508e32fe17ac8d9746cd21a040d08068e069311dd82492118508a404a045d7814d943a410010a72ace6453f02a1c25ce86d9434081a380d440d67048da20dc0832041c02bc218d84f34b321231a8691469321a510d0206840687036981b3406dc59b10a3e50c11dc90832258a82c905de9127c3e7d164ca77209248bbf48eda39b90e7286e206e7037dc0de204624463211648c9c10010b241e080bec854f02bc4b270594cb2e2092486e1437221b880dca072606fd01c94591a12825950846c0200212450b241e080bec8246915deac7c02b3042c5102c9815425802c593f8c246d0b2478220a728977025e046352162869143408359d63e43fb90b785d9a0a72ac8e425e046350d228d26434081a100d1c0d67036081b201a0e0d7f5917059226a705ce02bf12a2832d23ffc11b60ab6024624e58165e4e360cd8168a0dca06e4038401cf02e7a9064143e04ea82c902b38577cada8a97c100109e4841a09e106804683a1a040d08068e06932bf3829cab1a5164c286d54d322a1c0a8476c20fe00f4707f30b14c25ae0cff1622a37dd1bf486e20372837780dc8152f0231211500b2417d913ad22bbd162c0566302b04004248a14e5150e12e7436ca36d90db886810342034380d1c0d07034a119a961ca4b5c087c2c2f024921189118c889e02502256c116c12cc1ecf0401429cab0810dca06e4020a21090140e152f1612a37790de286e206e701d280e722c0c4249232d90b78551a29980f6742c9047a1156c47f60a7286ec03780276c140e2c140819a23190b7808a743f721285604428f82a5e8dcf4374039ec20c8258a42de01fb9580e8539425e0890160344ec00b2417d92679059202b285f64577ca0c048d4164936142bf8164c26c2534d08860f9d08860f4505911fbf040155fb05e182c887628264924283f4a1e45231a769a09248cb646fd01ce020ee85c402e285dc95f1a560c2a28abd12def040142f0a2be93bae15f22a2895544b891156825a92da8229011408054186831ee0401437201c200e4404ea42be22be908626d36130c051e123f05ce177f0c3728110e97576b040142f0a1c811c8c8e474371037380dd006e1073b01be80e140414448fa217c366e13aa5714ab6a080321d291d2e86e2037281c800e78ad82200cad4a086213aa196c8f3e07a701eb8cf1431d95748196a0e208711438921b880dca0dce06f7837e80dcc7bea5736469213fc8a8e0a03177a2f9d06e50391018682bcc2efd0b9c5d920bc0863a463b218a09b741249196c866005cd87d6c5ddc1785196c8c8f032313148249237e80e701dce177f0b270ee48ad4956d406e503912b60865b219650cb0864624f50492465b21758175c0cce425021918abc41b850dc88dcf4cc621b880dca06e803a303a5c1cf6966e196c867e067d0cce82dd016e03f4c1b9123f486e506fd03a5c3bea43e614767bea0bc2ab530d9b810050bc28afa42be22aec0abc1de50be90c9b02d8219d50d8a86841b7f2b110fb929fb08030dfa039c03a5c4b8a43e65686843215a2246350d22868106b3822181f6c85ba15d704411e3f2b24460f8283c5632918d4348a1a491a4e8681068301a140d4406ba06d3034681af406a10312096610c728b8e031605ea82dac8b1a44cb8174417768738437281c204eb414e556302b1948c6a12f00d2286944340834381b4c06dc53ed2aff1e3f049149daa189036a08c7642510ac406d34283d581c1a040d2206bc024d218b0115e2c6e0cb486ba46bb21a041a0c06d906d390ce957383c7d08820b860200a12494b24a7300e0687c380dca091f424821bc01ccc07380cc006680e4e41658428475060cb486bc46bd21a041a0c0da6036d2a0085c70bbb94f183ed9559c92e7436ca1b690db886810683034381ace06ba06bd01a500b7404914575218c80c68058242c0225380934858c44b30b1b8248a19690b742aba421902bad1ace86b44340834180d2206bc036c835d80d8429fd1537832fd093485d439912a58155b8aa387ddc16f0382286e5039c012450cb4aa9d065fa3158435e8681034881af039908b1b42e88175008a80bbb424d2a125171c2a6f444b03619248c16060db286da4340834181ace06ba06bd02ba953668b8e05dda17440b188b1a462faa228248a19692e74aa5d434081ae80d820da61536a317c54de2a77065fa174839908d7a46bda34180d08069203628126911ec2d6e092286da436e234181a1c0d7a034a073dc24d411b00b902cfa0922865a42c0218e50b900c56065fa1b690db88d06068701b100d28049a447b02e985adc19690d7806d9065fa1748e64412450a72865a465b8333c188c2a3842de03eed53fa8b8f035d235d91aee8681068301a100d220d8706af81ad01b0c0aeb42cf22cf90cd404880487011b00a888b5b44b3849a865b27045381a1f0e0e3801b940de00e0603860387c0e820e9706672a87c0c728da646d3a1a041a0c06bc06bb02c6d0b048454044b28498249214e5189e062c03d8a9b4014dc04ec054f214a8412e84a10296012b012ac0f8647bb228d92c44369c189e18e6196c8738074b94b88819a1b940e44a80a3b501006123692d91235264e2a1706520be9063a4c468c7682e50cda862302e3c2c0421e8088010520d021b4a09a25b5a14b612820cb48c764f85181790c3912e873721ce10dc406e506fb81be5437c765809caa9e109cd17664c7c0e8f82cb172e82f02189013345f320b2c97520b2c974e0800891a448da10a8106e205a0800853942f02a7350aa0055107cb015e11ace8681036c84b9c140e065a54df922e94df23ce94e0c4564347437dd1bf486fe437101b940dd00746039e03a6937b414e5140e4c6a311a5f061ffe29a6078303e994dac31780e9494d5437101ca0597414e5140ea026155e96620b3c91580d690b17058b27ef85c78190466d417810acc16d73a9d0539453f04948973c12450cb484e41486214800a42052205230291c0eb80eee03bc01e781f2e07d503ec024b819760987050784b5c529c053942f0228f852c484410a97a1e390dc28dcf437101ba01c1c0e7b0557841900af08d67435a21ad50d020d0603420365c1a8c06d414b9a15040c7491ed2801053942f02a5ac17ac8629031d22a1c26a6a4820bc28bea0310817d10c70932542710273d132e13c20a72a94b53942359d0d6a86b6434081a100d0a0680036a01a402504854105438246908009353040b223dc3e0c10c8147c294a1455878e829ca462110ce0436034021a090d0c86810683034381ace0da6068d01a941ab606d8036704a090a82292e44f78a4c015d491cb431084c9431c41560213841160bc0845814932156017ac862913cca2bfc31c42ba90acc141702b2832780a2c1f06080085e047ff89ca11ace86b6434081a140d0006bc03650365c0d20081645eb2246908f8042802ea9d509419152f8200212450a72a8e444638119008ca0466046701d480ee00eef077b01e040f0a078804030101451d284850f5b8261c141e0a070f0829bd00864192342ac02ba919fe0a3e0f5c216f00aca3bfe0edc8986028f0283c0882a2ae50e08539544da2a1825cea722036ca1b691b6c91880340834180d080d67035d036981af40d9a0200217812f740bd642b3018a415d4863842ac82bfc50ee84254c070b7e481b0492465b2331c19fe0b860bb321d191d1c8e8f43a4a1b881b8e06e5037401b841bee0de60399038d80e700df60cc00124137da9eef025408ef867f82e184b249c0d0f87071c050c0a01e0802849242080112008920ed6076d833fc170ca1260800853942f02196950f40aaf0503818904de80c764575236991b4e884f03408341850ee86910697034fc1b2e0daf036c81b781a8c0416041784074197e85660bf88bd68200a86642f0c14e523108a074e450400421c24fe440b4317813f689ff42710c5b896ba82785bfa5fd890b0dde8557815e11ace86b6434081a140d000691034828398249232d90a480525153d0492465b217100b8a076607a703efc0ff20ff605dda39b90e7086e2037281b842a5e70461234a8451237040142492247d092099804b2f08be48889c1182e90193033ac1001092288d7046d11a1822086d8848f41ec80f18844112c9271c03e1ca0225058246a094085362f110ca602eb0b678627831593f841b9125fe9fe608008491423e119e88ce08168200212451236846c09a991a18200217814e4428164973a1b651b6c868103420359c1b3405784577a15600ab20bd642b488168200217814de805784577a15600ab2081642b482f591b2e868106d312828beca7288e0681b941ccc07385001040043108434d08342fde080284924a7e89cc03a2c091f4cc01de78370a373d0dc406e803a3039ed37b41d181cf69ab24e789e664d2c66060a7285e042ca89f250a820a860973a1b650db48db64340834180d080d67035d036981af40d0706cd0980c17aca7d5139e89ccd2f740efe4eb904004248a231c08c80465023302338100c040503bf2774d147e9eb64ef084004248a14e54f5288c702320119408cc08ce0403010140efca7af434089cbd0ab027b64503a6f482bc22ba908640565077fa28f80b787b020a728da64f3504410f6022de84dcc3bfe0bc0865a53cc09cbd0d020da6096b831d90c748629062b02f591b34868406db11a485039d4e939c85e0829ca9e184f12862102ac0281c080097d9139e047b54e56273d057521058159c607a1dfc12d70beca75d8200214e50a340a7f0bec89cf04e7a2733420b02059159c0aea42ac03bf93b7c9c440efc0efe096b85f644eba851a13b729cf44e0c1e4a0bc0865a5397a1a041b4c063a48c7818a418ac0bd646cd21a100d400db604eba605939e051a9399c9d680f24851e4e0d049142f0219694e7a272f434081a381abc0da6063b218e90c520c5605eb236690d9c86840687034981b6c068608c6832fd2310091b448d2335c2aae046c0935273a4ddea1880befc4621399c1a090d0c8d060687035e80d9c9cb2080085784be50aef85c31b6282f021af01b2e260317ad27174a3501561390410010bc085784577a15600ab29b9e2fbe8c464e3b05e052e80969c5eb419691a0e9c9d4be721a100c50605a0bc085784575251a9393a86052f9d12d702f0275391b4c8da74340834180d780d9706bb0980d150410050924844105c3096493e1c1c0d0db1071c03a2c091f4372812811ccc0738047f26c385bf041912cd417810cb48d67435aa5f050d02068406cb81b640da80c76431083118bcbc2b39372c2abc92b4159882143138abc417851bee8dfa437101b941c1c073c083205cf509d489a6294706e5037201c200e780414483214a58e8b0649048fc10050924a69d453702a7914b604a0445b05e20097488be4ff9813d08ba4660020a410010922853947ff82038101e0444022281118111c088f024c81d440eaa0eb703af01d941d9c876903b601258140e9a4e20c89672092488a60230a22d80afc04a0452d8173812b48bbf4587a16190c4a05a5158d0492465b233392a5c852e029b088b02504175814dc0ca60cf5053942f02261c4c942674467b033dc14fc12e7436ca1b691b6c8a3e0340834180d0806a206bd036581b340a0f133ca16544c080762531c0bd687ff897500ec09d0c431804f2932ea2db84ce005c10ec105e0432d216f01d8e9efc02b289804197e9701436ca36d90ab406810342036981b3414000c750a4e09a319c2297f0a3e4cab0d5a46ada1a041a0c0da6036601b68bbdc33fc141e1c114372840cd4bc286224bf905e14f18a18640c022bea0864261f131b854bd0dc886e5074b84018147c152f46e7a1ba01cf6106409f8a16544bc287624310a5fc82f0233d825ce86d9436d236d9147c0681068301a100d740d7a06cd054bd110c0dcf43b021ba01cf6106409f8a16544c0822a00ec50b6e130924b9d0db28db642e0816f00d02068403b023b1d1ace0d9a26792608432d217040b78076042ad047ad2ff206200f7e0cbf82f0217040b7897ce4c0232fe23e0862902b30b1b829ca14a83b648c4729d91eee0921059508f821d8921a68558035d26d410d0206d925cf07604763a97a80c74862905eb2365d0d020d6722d905e046d321b510d02068406cb81ad417ac8acf15df05e042ca847c10ec4a5d84623031d91b4c989e45551b3811551d1d837281b912e2417043b54145b0ee6103182f0297310c0a0606222b05e0431d25f040da88aef4342018208abc77d45df410050874087b08290aef42bc2246d1234841c042b08168248a14e50bc0865a45eb218a00c0c04e5469da1a790d020684036c81ac0197e852102910544863b218e90c44427208008d97436721a041a1c0d3b06b381a1809ca8aef4cd893ad832c2965832cc19614b2019660c48160211cc779e0bc28cb646530329cec5c1b9029fa70460bc28cb64647819180be88652199d13f10a97a40d8200212450bc0a55d426281318131c098f03aa03b7c0f5805e607a321e690c4804f04351235191a8e9c114340834180d0806e503488361c1b5e153506af81ab00e700e97024d2327c142e850c45dda53a82aae0b3702e881e910b7216ba08008491529a0948d08120464023281198119c0784078782018080a077443bf218904a82933746cba70450d0206e506d301ce01d2e06394e7a818b1257431d93d808da742dc834181dfe8d570653017582ada8bbb432005cc039c410010922880f0222822380ed00ed703b12189009e486a246a321a041a0c0d9706d384cdc63b410010bc0a50b42a881548154c1c11437281bc00e700e97045f22eed29d4045402e883eed163485b907c3235ed11f4068403628b5b82f02196949e224e0463d031ec382286e5039c03a5c177694ea02e881fd90b72056505ad2361d0d888681068301a380d04069208c404d24836c12450bc0865a430e030e826ae9c1146d321b940d020738074b81a440d7814ea024d273dc7f5412450a72a4cc526a84cdc217a118d024d2483014ce1d1821650491429ca365d1b3486810342035781a4c118d24070cb64e38070450dca06f003860387c0e700e97045f213b017769cf50a75011500cf024ae125a03d9d0f689d9302b2818900b72920e0802845a027f21051135c04154933065a460f84cdd0cb08d9746cd21d190e908681034201b881b9c06a20350036d81cec070904eb832fd2e7a8997286b05e0524701fb9250285b902b2818a444800bd64a5a81889241c10010c481d93063b24620102c8da649d982b380d02068808591188245d0539465b28ffd0cc0240c07cd83f5c0f420efa03b003ed81fb40a071206a16400b2a07e85217091283b261c0e4200212450a7285e04293014b00f788624063b236991b4e86d54340834180d0a0691069f81af01b2e0d460358846340934854445338259c096409d70b6b27b10099c0bd6440b218a415ac2c7a08028492460f87034153c89560e38070450dca06ee037801ce01d2e08be4e7a819610e8c87484371037381cec07090b9ea13a910bc0414445ba1354fe2c100509248cb642980151414dc0cef07b3218b048288c1f032c21d191d1e8748437101b941b9c0dda0378067210e120957045f222dd10bc13aa0a729d1c5127818e90daa8685035893fd8e09103382cb240a8a0d16d682492516c3b9686e5071b01cd40e7010f945df212b00bac752e46ec8590029ca17810cb48cb648f8016580b2a0f9b07eb81e841df407e847db03f68477c8c1f11e4218a418ce23d705eb22fbc0bec1c0d0e3807045438606e5032ca3a5c199c8ccf0647032fd0f7886d94527011b8d96c14e50cb48d9746cd21a040d080d5e0693036d83b12918d065fa46500a8885320f89065a465b270450dca0e97096b83339199e0cbf50d806d9865b28b6138228530037283a5c25ae0cce466786ce11cfc19690cb80cba065d819c8196e236d11bb21640475211f0475105961f6f059602ca81e841df407e847db0315845b2238a1127814e5196c9c0d0e38070450dca0e97096b833390c749b46436aa325c0d0a06b102a22870c195e8c8e052707bc860f8703438e01c11437287b310ba223800ec4a4b5d1be41a491a0c0dbe11bc067582ea08de00ceaa1b00dbd0c9710e1865890c3a1b940dc821934200a1785154e055409668fb78200a178545b48a9f0553815500aaa055603af03bd81e7e081e05ed08d6d0b200b260886a11487dd414e5196c8c5e119b08b3445a297120acf014c0199c8b9e05dfa39bd1b8e05ba06ff839380e7c074e04ad24a8808a20fba4627088f0155e0a070abc24c900c800f774237029380a88a2324930a890099bc12450a72859507dd2315844782316430804cdd0d988d9a468301a100db00dbe0693012690a6a05d40d1a289250e8c8e8f437101b940de8072e073387b310bb485a9118a0651916f04b5d186412080b6c8c9710f0219d523108dbe468306828248a19690c7497ce0da327cd41b4c8da7436a21b5523100ce7024d21a041a0c068403428346c1a5c0d37069f8353c1ab40d6606b781af01b2e06d006d781b781a8c0d9f068f81a780d6222e15149822bc3dca04b4458f219450b54605613ae0f874e6c211d829ca196914ee0674368d22cf4298032d9381a0a9e452f033390e949f0c1d2f22c911668a9e9160070490c3c1249196c8a5e0256121f865b21c690e3886e2037401d280e740cce45cf0bbf82c808ae10e8c8e8f437101b940dc20e36438704004248a8a55101c080f02230223c0b2a0762462b08a79449285d10f87a1c182f0236991b4e8681068301af01b2e0d76058da159817ac862121a721c1437287b310ba2058e435e21a041b4c062418dd228643bd21c08248a14e50cb48a06082d242f4368c8da6424d2339c0d02047a04579326820021245196c84e40e06887050dca0719039a83a5c1d3c1ecc46672174414bc0a9e5135a102008c80465023302338100c0405062b089240b747b02449c0c56079b814e54492224f02ed216a444c28681448304004248a17810d00069106d781b782310049a433aa1945181c05ba09a982bbd102c86b6423c934791260539829c227bd11d41508231a93150c750c1f099ba19610d988c970683036f833ac4d4c40b43698aa1c1b3926d68d0e03431188829ca150911bc17690b520c564455118d469327cd50d080d9a266f0d5e46afa1a041a0c0d7e0361154a8200a11450e3410010bc0a217426281318131e15354340835581b4c221b032ca55e1183e0c3f18dd0640064701e6908dc286e0a72a20c42a1046350d228d26434081a101b4c0d9a099b863a82f0287f123108680434121a190d020d060687036981b7c06ce033aa4cdc1934136e18dd053950f02325c0cb08a07060f85f380c748da646d3a1b510daa8681068301a100d0a06910697034dc1a7e0d6606b781af00dbc0d9f068f81ac413ae7f820ceaa1dd48e706de8200212450cea8dbe46dfa1b811a0c0684068701a080d2406a8035701a600934847a025a2146109149ece42148142111b4205a369888be4269150583a3267010d541c20f78414e51d760a070248a16543e1487dc462b0307c381a1c7010d501961192e21af4340a1ad8340836980c4818e60d2206de0d1a049a8200a1785196c874643a421b881b9c0e2f073b01d280e120cce42752275914bc0a9e429c2138409c476160b40891b4a7f86c2823d091a865b24a782b3c0cce45cf02978177e8a9e47372560c0dc40e2f0a7114f9196d0491429ca315842a40f17451b8853442b41bbd0f96018e91b4c8da7436a21b550d020d06034201a140d220d2e069b835981ade06bc06cb81b781b3e0d1f034f01ac40934918d0fc8015110ba81a1e423d03268096884560457826f8405e4f760b2407a242c8016441e8e85ce0229052f8e75c121433be0f3650a188515183e214146df234180d98133703d121658a15c84e5342218ea0b20171224ab0c1f109da325c0cea85d10ad01ecc832c267903a4412450c748da646d3a1a041a0c069106cf81269343c8c970cb626cb10b2c059503d123d1d0ab00621064390d48249231781bf40e1f03a08128118b6053609fd04014248a14e50bc28fff1056a2a9c0aac0f9a07df81f850fc80fcf040d817b80f6487de467f880ec0800849143c8283690dca0de7037c8396c123e8490423c023fc41c0850a107521284093485d40f7ca321c2e24859602ca83edd1f748558031082fdd09a00816422b02b3858f41249196c84a04477a1bf90dd00e9a0667219180b982d3a09249f2a47bba325c08e41f1b09410492465b231781bf4070c039c01d041d2e0c5b0667283243e548f77464b82968332a1c64094104915060813b03d88196c0d1a012690942825e09249fe6429701744175c1cd14250265b1173c10f94cb5011440b2a0fb74da623ee90ab0099703108321c5fbc32d91ffe206b102c219940ccc07fc47f5a81b40f2c8cff0248a14e5411ea091024d2293c0a8884a20b972165428b81fc609248dfa070f812810a6c08b613ff1a1e4f62196c824923dfd3e548c970cb6261e440dc89360296011c8345c04904657a19611bde86f8437ca19000c3406e206e381b940fd8903143880389c0ab40595028481fc50a22862104cb8bf78d0399fb8248a80ec29cc12450a728cb647ff8331c0cc80ffb47f7280ec1e5e8cff0bb321d190e9286e2037401b841bee0df6335b0fff10132815119fe3e9e0a728cb647ff833fc0cfc0fef03fa23339399e074a474ba1d310f2886e2037283738231a1f90070701cf00a88a02f0b9ea41903b083dfa231a1f9002a2280bc0a1011bc42ea0687908f40c9a025a21158f5f412450a728a4f024d21750343c847a0f7ca3268fe041249196ca020100ba14900a4a703a09248cb647ff817100b8a0fef45dda39b938161ce23f181fad500727e403f14878c4faca51a83b461e46080084014249217813fc01fe9079321e313e1c1c7002502256c175c05360f6c822d809748478024081051082a08164ff8a7b1032d80bd644dd9f398ce10227c45f410010cb485080f94a4f7521b80ce702148b1e829ca46343fc815123d9885362a5d04914249214e53e1c547a092284a1024d21750343c8c97064d065b117d41fd048c6811e83f8004b449eea11584df432d90f189ec4078d27f151cec873c437101b940e8c0e973e2905e142fa2419009c46e7a1b9c1c260800853948c6811e80a8884b4422b020593d7c84d0046d0285809148436020c02b5c17ee858c43108afb8248a12490a72865a47ff81e51231a05444fc807e4d19ce0c9a0cb627c383f2a04a042508126908f404b4422b026f83d884f76338422fa0922951d0a730491429ca68d08de417813b2c04e54fac9774824287458fc2c178132d80bd64d1a01368f9cc7de93efe196c0fbf268d00a147ca617d47da60bc0996c05eb268d0fa9c32d91ffe07f44e588733c36c4106406672247d09001f6d4ca58191432cc178539621f13465385f48fab2325c09249d470fad06d883e48891f473b239dd0dc40dc70d9b21cd012dc176a39627c92080084e549189db18f95868d03d887ca6080086020f9ca26ec102c84150db927d1836c41c9c42482247d11fc7cc60bc29cb10e5f817d10c8a41ba0bc09f3d05eb21370f9cc17810bc4155a08f8850e8200214610c12885608fd06914f7021a040c4253ea092484a04e99a41d10b4c71e219360c5638ef1a340200214203d9c85164215047e8200a178520c805f4432c21d2132968dce040b9c4e865b237dd0dfc86e2037401d181d341cf0195f1cb1024004190329619620dca7b321bee8dfa437101b94f7941001092285e042a8815480ef40c56031d236990d020691035e012690ba8163208009eeb09231eef092105e046cb82f591934729a0a107b3a1a7e0d462dad0e0e03a301cf0dacc679c249412492ec208e609410446044783b1d18ac05d20e8f058e82f021750343c88af06070b1e82f021a451a4c86810342036981b345e06196c8701438121b881b8e071a073703a58153c9122177708b60f19053945330a2e8249232d91bf40738074b8128124922eee0dc41d1a0a72862204cf02938908414e5140e7aee1a6e0d5a04df05158f5b07adc19fe1e993d691e0c0a730cff0f4c9eb3850799238f5727ab03d5012e70f501923877d21658ef8c283c3a2c1d470557877e82f021b651b6c868103420359c1b3417cb15d505e0428283b9926c00bd6484e05f04c10417810bc40bea0272077fc3c8a9e520f2e879213cc4076e42ca8283c0efc86210bc78156018ec8da646d3a1b510d020d060342034dc1ab406c2068f81ad430720aea42b283bfd38240cb6438c838d80e700e97059f21681171e0c8705c7041810ee88bbb433902eb81dd68cce4c25a2968137c9d09153d048502ad079790c42607a0b2a1dfa08641df0436a21a101a3e06b50f0581db9110e0efa42ad0578829ca150425ce9dd3436ca12140d02068a06b38791c0b2c3bea0ab404380af11e230f1f21b940e10073c07478283cdacc37e80e700e97087ca2ef9171c1df503bf218840ab80b3e4360a4c10361410050bc286e4038401c880e7805f44a47230b80af88adb060f01051108c13a6080284320f0e03be90880087a0a0384148f08253f50dc891fa4372837e81d2e10f94efa815680efc9dbb23db053943b72782d3c1085413ba70539448b2150024641a391a3e8690434081a100d0a0d97036a01ad8da8c16403bf6888602c90efa82c903be93bec86e503911dcb8507996a8249276f865b4283c3a2c751e110e77920c748c76482e818840efc8b27077d25fe418ac4182094088fe08290adb082904924a330516c3b968490448fa1b941bf40738087ca2ef90954096e0941056c056d017d1157e10520a728a870973a1b65239c5642177c85ce243706e5039e03a3ced141249196c8e76439e21b880dca0e6e06fd03a5c21f28bbe42e702e6c21f4128225ce86d9451f81a040d820b3e42d022e380c80443e188e13ca09b2205a0cb48cbe03b401e10246e9315231b04014a03821dc10fc105223124e2a102c89b617ad05962c3305e14ecb865a10cb2857c457d2306c17fe17d208dc06810347091789d385e1820022198086a205a377a8c462fbf0400436724ec11a1c0866021a93b682fa21914667412451f360efa03b0049a8cef05f482f0a269c09a8745e09249764089721b940dc806f902482247d2ee61d684d73a75d129785d4209248cb64250237dd0df886e206e3839b80e680bbe42d9033b82ed42a79293c547e092484b60ea104a0829ca33dc14f40a870973a74210db285c8044d81a040d2a253e0c58411609228da646d3a1a041a0c0691034b127983148159858f431d90c748c4636711d25153d04f4153d04260427051882ca844b92f50925548ab19d68b800df782492165832d492554bd421b940dc806f90a6325bf01bbc949e225f0cb642e814e68200a124909408df7437e21b881b8e06f206f5023bd102e12120e620e6e3a410c4619b51982196d04f614bf05360bc402a7917769975196d150c0d791b380c75065a465fa1b6530445e3e23fe1b56389c17d20924893639df04924254812b012ac73fe0bc285fc05ff09d68267081682c722c6d0aca175613de14e20922865a465fa1b690db88d060687034bc0d285e72092086f8437ca371c0dca0dff039c053a84ad42e980aca163209248cb642560297824f42eee191c333a09249c0f42549b6387efa1650463419690c480c7646d32369d0d020d06036c836ec343a32fe1b1c97951b1f17460bc3040142ca822f90ac48817116f065a4da32326c0c9c5e6e199c8ccf368d0cef199d1b3b0cb50a060f6d074a4cada1b8809000def123f04e2206d11f21b4f040042f0219690aa2055207cb01f880fca15770b19040143a321d250dc406e80370837d881ac10050dc2072a0397010510b3004800b6d0e76439e239ed0dc406e50374037bc1bf40dcf335b051849ff86da82f0219691ab406d9036f01461197e86060ceb1c76389314120bc10401420a2652ce0442dbc3e841b8533dc371a16de3faa08008c764bef81b5128d40816434201330aa3c70850ca466ae08e2049046fb21ba00e9272020802848002170719038ae8b9e38d504710248237bd0df486e206e7039d80e126d660c8c68ca0ba4684e219006160e2722eed1b9c07360bb506e146e7a1b880dd00e0e03a31c03865b26e69199c88e603a5261c0248432d908e4049046f7a1be10dc40dc7038801d281c4e0509066723238513422f91bbc86f14371037381cce073926210ba7062b06758200a1b980e12041444e304ea82f0a17d136e48e76473ba1cf11cf68b9e03710371c0dca06e806f7839b80e680dfa06e781241343e247e22b2355a0bc28bd70e1086dc90c8a0b9e0e16868b8657c6e9c216c0671498783a6d0e9c86e206e3837dc0e8806f80dd484908249232d90cc01a3a4677833b8153c8e36438e21b940dd006f9039d0124109542eee0dca0708039e1bbb8e0102a790e348e36437101b941cec6ef20dc28dcf437101ba01c1c0e7b36b30401424926d8d08e2047202550239809501bf2473b239ed0dc406e806ef037bc1b9e6f8e196c9b9f433006ee137a26f86080287464747a1d250dc406e5037401b840de00df6020a2454445f441900cb0874643a421d250dc40dce037401b840de80df70384837d8123e99850d0a84ea8200a329c378e04144370a37190dc40dc706f7837a8d9746ef10dca06f00ddf0247d0df48df646e701ba0dadc6dcc200c6ee832d41c201d1e6d661a0e97c42f9d05e142fa2191436f69ba7085b019c5261e0e9b43a721b881b8e0df703a201be0123e99850ca9040143a321d250dc406e8037081d101bec6d9637206e6a0cb0874846e701c2427541785196c8cce4db921d291d2e8bd7037101b940e84527e080285e1465b233bc36f68bd70d4da1b940de008be4dbf0247d085c04144370a1b880e8407462b610df64da9a1ba03a4c10053166999c0cc601b94123e84144378010b845f41005196c8cce43a523a591d2e86e206e381b941bde07450372062cd123e98e40ca9049046f7a1be91bec86e206e701ba01cec070903a48178520c81862032c213a90c1c17d2196c8cef334317f218ed0c7642c1247a46d3c157820a41bc01c360e36045f227ad09f82a7a0922865a4d9c018e91b4c8681034881b640dbc049a4d1a0cbf831d2684c23e8369a2f4c196a0c324876196c8def0398839b80e8c049045dda6ab8657c121048fc1a04bb441785196c9b2445f3019842ecc97644bac9a2e8200a12490bc29b15449b044b9293c86e502a286b9d0df204c9040d02f7834ec247e196c948b0d6d86b9c357a9aee054f26c191bde86f94835a1b880dca067903a514f8824921785196c84904239012a811cc0bbf487ca39b90dca06e206f583a1c1d1e18b346fb81c381c5e06584d1f21828343806600a710492471b21c710dca06e8037c81ce8b9e410053582112e4bb201b941bce06f90d29a1241342008170bb988ef8200a12490bc28cb6420702f6c357c9ac10250244b92ec80df7437f21b94195e86e20374037ac0df20cde073703a68123e8cce45df2175824241249095204ac29011aac0249232d90940912e4bb2037dd229806e50657a1b880df20731073701241177e866e02d305d08cef86aa1173c15a021f304924d4da1b94339084aa05cd012410df08df646e381ba01d0c07492b6106f9074383a3c092099ea195f0492465b269e134f604a046fba1bf10dfc86e206e381ba01bde0e6e03a101d181bd40e9a02482247d195e8a1f024223378192c8cce42d3017585ddc1249095219e509210a9e4ad00e368249232d9096a096e0d37233780ce01849195f0c5e0d2e21b941bce06f9074781241195e8a1f0477a169817768e6e437101c381cfe154144fd862e865b231781c3e0741074b81d4013f60cce4317067a8200a1785196c86e4037c83a1c1d1e18b3420a21241195e8bd7066f19aa8249238d80e700a9e425c8bbb865b238d81d2e54a20bc29a3a4657a2f5c64b412493166999c037281241095467220a728535343d0cb6466721d2933dc3a5a092487464747a1d250dc406e5037401b841bee0e67039c037d80920891f4255066149884175033ac3218ab9c10050920891f4cc2866a1342a042e13fd0401442f8484831d219d525c8369a09248490450f832bd0e8c86e20370837dc2978128208028492447f8120009408df746fd21b880dca0def037204e9420a41249123e8def4371037dc0e54072e025021660175c16d6175c05b545a30bbb83710371c1cdc0734262108e6192d091f4c3885b58a5e011c825041be91b9c0709263d0cce43a521b88ac5c14b097f4135420a4100509248421023884540a85c23fc27e62eee0dca06e4298d040142492217c11fc04a04255012a4339086e5038401cf020c813aa196c8e36039c03a5c153c910417770dde4b7521b881cec4192080285e14ca581961195e8bfa030b0419133180e76420a21b880e8466aa0800886e02bc220e827341241330a247e0c2c196208e808e7192d04014249212810908847106f5258dc20a4419032c410b811fc04a0425408be82f0a37bd1bec86e20374039d80e9262c2196c88ff05d70247d17768df6433701ba00e9232be0bc286e146e7a1b880dd00746073d98b08200a12490900653a0cf2176a218432fe09248cb642482247d08e804710250212d812dc0a9e45dda19c02e8417850dc28dcf437101ba00e8c0e7b09d38658864d83268c9ec1658819c1650a5fc3a3c316686150cb10539429889f78249229b8153c84a90250223fc116c05d809750401424921d291d2e8e9a437101b940dd00def037201bf80920891f420a223fc08e212820802874643a421d250dc40dce037401b841cec070906fb010512e7a8421092105e0432d22f5932568d974673150c829ca23ec0a644f7609228539429404091190c0a2702990286911be126a0bc08bd6464f247cc36641241123e88e6047f84a08200212451ffe0464023281198119c092f03b801e041e0c878503c402018124e04950c4d83be90b820a3e067f817813158063a46d321b510d02068406ad01af01b0e06ca06cb836bc0db20d1f05eb2180831ac18f403b7260e431ec61ea0b2c06e520630539451b8eeb82cb18f28c3985398a03863b816bc18e31dff056402b503bfd0802945b0a33015e9123e849042110120020a4516c28cc18dd448fa2d980c3415f2092498b34a3301b94092090f94255112e82f0219691ffe0c9706070303c318885960c5d062f8197e85d5066782c7908a80462492aa5c48890c1db93072184b02cb062e80ca08b5b42e8862cd21f62efa196c86720c59a1b941d2e10f94924912e82f0a1cf01d1e05f4432c22fe8657c1b8873b4628018ec98a602f0250012f8a196a0bc0862905eb2365d0d0206c1312105e046d321a041b2e5002086010520bc08cff0c4602f591b2e8d9a434081a101b4c0db60be88c76832d233580cd02cfe18ac605e0c040a3e0c23831d91b4c8da7436a21a041a0c068406b781af01b0e06d90346035180d6a062930df0a2e1dd70649023a832bd0920874943740df6828ca29d8517c1cb90dc437be0bc2984d03bf22bec089c05950c2f040c50dca0708039e03a3c0be885e14b9ea41900c0019660cb485bc077fa2b3c30540cbf458da115008c48dde437821b880dca101d473b01c20132e5cf60acc0aaf15d50539451b85158747a43ec5ddc196930500629031d236991b4e86810683035680db206c20364836b8306832fe0a728a76029e15908384a37383a4414e51dd68a66064d028b9146c0644031203ffc172c2cfe159e064c16bd065a466b019a00c52063a4c0c8da7834083698bc841598575419c865fc31d923d686d4421c21a1068b434180d842cfe188c32fe1b6c32fe080085e04be085f380c7485784577a3699159c0681040b2365c156e2f5a08008aea420c17a48299049a8200215980c5217c1031d22ba91b4c8418034085e911ade42be0db28db6434081a101ace0da606cd05e6831d412450a72954944f32275d0a7c053a02948315c093485d4033aa1594115e0651425a21450ab2c2d5c597c1a011a0e8681034203698285c31da1ace86b54be0a1a040d080d97036c81b50bbd418e90cb48c472aef06804be48d078a00063882b30bd6855b92bc834081a101b4c0db62f770d9a4342036d8abbc1598577c359d0d6a8681034201b640da812e70c7504004310815600c708aea458b0213c0b048416102d0491429ca14c80a62049a44eb8226c2794124512bc11622062914e123f0629062b179b8200218e91b4c8681034001af0102c8425163704b40935178f197f05e042bc24cfc577c2f590c5032fe0d02068406cb81b640da85dee0c5218ea0bc086d946db21a040d080da606cd113382492178518bc0baf025c054b809d8547217ac86280c750401437903838207223be0c7485e0432d231580c520cbf482e8bd6826d0bd6824925d8409408df7437f21b880dd00e6e074d02efd2ece2efa1aac143a2e3032da0bc2975b196d049243a325d64897c10050dc806f9048fa124111fc415e18fc0c7f195f04924747a1d250dca06e8039c037d8177c896e123f0401489721b941bce06f9038401cf0092088ef4210973d8657a196117f4325a2e763d1a080085e042a885ce83ee45bf465fc41904eb440dc248415940a728aaf0b89a2ba90cf806b5489816fe865b21980173c4a8e195e86e51d1f049242f0a17c00be20796467f82e18206286e5037201be4123e84904a6325c481bbc86f14371037381bee07390a4884a082e601698199c8cee195f0b8621e105652e03049242541568865b2535422205b0209248cb646ef21bc50dc40dce06fb81d281c6e15280941085e082905d2197f16ed29c106e206ef14c68a702311863b4124924aa891f425485319196c86f14890a37380ce0454a0800862c0a5224a05156c4112262e2baa0dc20df72015040142f0a37790de086e2037281b841cec0708027522759134c04d202fa2271820a4473446344620155e2bae23c01b6622ba369a0800849144f3213c1088a275e092496ba452d853910dca06e40a84237791bbe912143710371c16fc0df70399012810ba0469a2a080a9e49a8a38dd08b40dce2ad316b70afc22df8b3f414b029c886e5037201c200e780e8f0b56a448516fc5a8608c4845a2647049148c68246d1234846c024d223d82aae87f607f512e78200a12490bc28cb646ef2377d0dc40dc706fb81c041c2c070e0392039380e6404a04276015f8116c0baf04ffa27ed24dc85de460d019d810be05d042fa2105108a00560032402c390bf832ba0802849242f0a32d92cb884ac04ab012a40bbc88c64677019e01bbc8ddf437821b881b8e06e50370838580e1c0e76037503a181d1e04ec04ffa11680828906406572325917fe0600108f14e4452fa1b940e2a8716437201b881b8e0df706ef94cc82f0a32d918bc06600b11858f90a8a067002ef21769116c12b342312371c1bbc8e170371013b00e1c0e7f2a39150402ed058d82ef439b9204c560e0e68962946e38dc68200a55f5173c0b9b06fba1b881bac0dde070701c6808c488c64adf0a9e8733a1cd10dc40dc706ef01bf0a66414b82a08147d0ac1854211bbc86e206fb8399c2afa4a8e2066929e0acf01b940dc80708072b0396c0e785826177e9467177d0492465b2333914dc1601153d0492465b256b82b9c0cce453702a792be615f84737a1ce51b8e0dce038b01bc414be8956118d049245dfa2ef909580baf2b5f0401424921785196c929502960128122420df7437e24a38118c86e206e3816641bac0731073703878177e8bbe433c057600ba0951442648132827f410050bc28b970453a2068107c0420041f816a10c9448c208028cb64ade04c782b060bbf4338055f5173c0a9e46fba1b881bac0dde02312231913f4147e114f049245cd82efd1cdc87394371037381bee06f1023122319116c464e192c32be2b2612822b4e931e0ac185421177e8dde4821957d865b2333914dc0a9e452d84484263c54220dca0708263d074a474d21b880dd00dde073701bf8817431d90c748621280108fa0a310df7452fa1b8838ac55383b74100109228446044709f68707131e8623813c909e084ce086f844e84530114852fc39b90e7286e206e7037dc0de2533209248cb645cf019c02a08128214bc54da18ac32fe0de014e4422908c685c78cda8340957084d305f4834503698231e10e60800849142320119850d41bc4231412a8297c231a08a827de25ee196a0bc0865a48f2027dd0d4a8d06036601b6817ac864c197f05e046cb826785eb412450a7284ae2347151446efa45591b8e05ce022914ee82002124508c80465122f0b2f0b41062209e30508145d069e09cd0bbe45dfa2eb89ed4281c31d454ec200432d90e940e9f2a01147445d711fa820e091b846b0253d082c246e0a888a4e0a730b9e0ce304914348835682892126a0e349026086b0401865b238d81d2e14fe153d0d0606a314358667229bc54f412490e34871c437101ba01bee073a2439112f0e3504a044ad91bc84ffa27ed1834316e0924914c0250214d82280525e2a1e10061abc15120d6286850dab0624242104624463211689104478031d417850e10073c245b040142312520408b410520a6c08b6054f2524c231419e86674341868f414b86674100510fe043c08290da618ed0e97092490f9824921b850dc886e2037281c6821f284ac153d14ed153d0dff12b514ea09090d4648240c768249232d909580a5e09418bbb845b04ba824921bc01bf44ad6116c12820cb4856505752359d0d6a8681034201b640da80cbf462b063a83a523a5d1d3486e2037281ba01bbc06e4037f0100509248462446321168116c492e080284624463210b8107c10520a728c57216708a6118d06f149150bbf8200a247d092088fe20430cce42e60bbb88660bd682f021a010d0c868106870359c1b4c06ce0575231d90bf22f5a196c8e36039c02a790ce0177a09c213aa0aca524209c417d208a00b0f48dc88c6864b10f68249244b90dca06f9048fa25b8096c0bbe454f21ce90dd01c721c6e8dce0de3096e177d0aea48c886b582f0a15e9182e2bea092486e1437221b880dca0def0737037e8092093f3177f089f118d049048a710f9841f89ce824921b850dc886e20372837781bf408c6422884a08249232d90dc891fa4372817581bf40e97087ca49242504100110dc4ffa26c24db620c849fa1bde86f946fb21b880dca06e8073b01d280e7007492759062409e507204391239190dc406e506e7039d80e94073803a413ac8352035681b5e04f9428b2145518ae08fa193d0539423d014c828ac1005092485e14250237dd1bf486e2037281bc81c4c06e4020a21320132c12f442892192423b4311c278410010d00081644db823dc9eec1a101b6c4b9e0f44861a0200a1785099004c903d1213a50b820e0e438421c250dc406e506e701d280e7010f943a413f28316063982f0218104df41001102c89be43412341834e41a011a0e8686434081a101a1c0da606db01b3825ce44ce0c3818e20bc28dcf49f8a1ba0185e0615073d85f483148bd686830d5b821a081682950544820022059087286804340868a82f02196918f4063e0a2d04aa0941127e177d06e14372247e90dc406e503a303a5c24fc43e608008539447b811e8102c90b14340212f09d7434180d080d5b035493db86a7835680a101456094085d6249309b7102d0539432d21a011a0e86810342035781b4c0d2606db0463425ce4e8e1ab493c843408d5e8248a14e50cb48d5b4357234180d080692036d01a98231a12e702a2214a40a54049a465fa115481041a1840b414183d8c4e80200411f011ee1f1a09780d9749b5a1a049004215c40b417850b820bbf45df249f90c2a0c2f0be90b860473849082a2231bd0a5446160d001240102d040042f021360215a0bd64918881689c3a47389c5410010cb48fff023e01218102c8ab60577216b0167c85a043348b96848d2246d11ec4b3e0922853942f0219690d2206d9036f01269231a12e7047b0299c12348d1f434201ac00da805444295032fd174e0c57033aa31bd0c98062217ad05e0430893058248a365d1b348681034201a381a4c4d2a0d9c2f5a23109040266f0d0e0d9d065a46cba36690d02068406d3036d820b411a421a505e0432d230dc0c3818e611b60ab625a50a9e438d238dd0dc40dce092781bc446341269231a08f6123512d01235096616b7040042bc22bbd26788ab602b4104182fc818145eb42ad840b417810af08aef42ad02b3c5eb417810c24061017ad049146cba36690d9c86810342034380d1c0d26034301269231a1188047b0916869704b483160f5f864706718200a4c780828906404d389d68200a1785099004c9139d0aaf0971a15e125ce919f1acf11e00d230cce42fa23a5d0dca1cf20bb42eee196c86e1437221b880dca0e9b074b920d85cd02edc0b302d9e184c2f5a0d020d06036c8369c25ce31da0dca3a5e1e2e8472024824bd121561be2170c05c10f2306a4036c8408065fc10050bc284c804cb05118249232d9094084b805d7822fd199c8b9b114f0559102d0539432d233dc84ec1a0436f42c980c480aaf23d70ba6096906e21c1d11a418df065a46ef0383895dc4b58249411b011ec126a140e14e6094086fc46e38376c45bc15e122ec246e0d0a1a4208f808db216305c1254304004248a1648231e90bd086081b51231a049a48c401a101a3e06b5048da2bbd11ac0ace102d04624463213a913ac8454044b12658250222d8231412491bbe0e6f0231212e02ef411b048bc12450db286dc4340834380d2a0694024d2463408d8253e0bb4177a08a4161a2066857a43728722838d238dd0e3886e206e701ba01bee06f1039d102e8249224d8116c04624378a44851b9c499e196c8df7437f21b880dd0071a073703a68153c8bbe452d017586674189063b416480aca12720c750cb6432ca19610cdc0cee199d094f09350681034201b640da80cbf46238c7686d321a041ade06bc215d0cb64231212e90de28baf06e7033391c6e0a5a153d099704d704080203a32fe0a72845207dd2281c0c480b260557831d90da88684035a8159457541241229c40ce09a240760db289e6434086a28200a12490dc20df7020a2227825042e78667412810a582a7a0d0835de0922865a45239008828f10f0891c04008200217810cb486a406cb82f5921380c3b08e609f682f021969186e061c18df0b1f42c88afb84cd84e688b805f485cd04a0889c0c7684eb245c00c3217d21b9c1ce60b9c455a0802874a474ba1b880dca0dde03720231908a01052177e90ca199d0c2e0be90bbe45d704a08250233390dfc86e81d3506e20e95065a436c91a484f3231bd2090351a241c31da19b432fe2350369e0ce2333a09228539436ca1b710d020d0e06af01a50901c46e84634126914ce1512094815120d1c46260a8886850d6304004860881686e386ea8370a1b910dc406e5073703a5c832c467c65fc341836c434186cfc17e04f343ffc0ec085961d9d0b260310815e1226e31da1a0c35da0b24118f489b8578831604f9832d2315c213890cc197f06811b4d06810348918d88c6891b84d388478200a43e50dca06e4020a21140118c8dde4378a1b881b9c074a039c90f78340868e887206f0821484f982f022f592138060809f30539429a0315c18de8da6436aa1a040d0a06910358846342a2414a424d4164857541b886ef444146efc14c44dfc14a865fc15110d628685036a918f8250210511bf486e50dc904914349034d8093488d709a30d06234f0d06234b0da7231f0baf0bbd0d4609e10c47197f04b10a89046c040b211e424d41a0436cc205911ec08d609350d060db5091a448da11b009348479046d881682950539822904a0868306c4834201b500c5805920c750491429ca12f012ee126a08d8246e08008867021b0816862b8cbf8248a14e50cb48691036c81269197e84bc0294814d012348544468fa1a1035841a410d0a1ada0828885f13f706810340081682f0a27590c18273a0b92253e0aca2bbe080285e1465b23178108c0b0e45ff0337c13d4189a0bc28560026a82c390bf8275a17ac86811b2f0534197f055a17ad06811ab50d060d85069e09cb06f14890a373817360739177f042e123f06e506fd04a0837286f9842d0462865b237dd0dfc86e2037401c681cdc0e9a054f22efd177c8b9b22090492425c8440d153c8b9b038e22efd0dd01cea15de86d4434206b5820a21164898c2f590c4231da10ec118a0d081b522086128209248cb646fd038d80e700e97087ca1281177c84b905d782a790ce0333a09248cb646ef21bc50dc40dce06fb81d280e7204a0466722ebc5df42bbd09ca8d6e46870d3e837286f085370cce887b21b9487cc10050bc28aa702aa83ee90b9c0bbf4866858686e38e4e833c8cce8249232d9175e04b9066722a790e9486e20e3506e50e710baf199d0738074b840185dfc17850e780e8f02fa232bd182c1966080285e1426403ab80ee40f3e07a703c5d141e04410819a27390dca1c220922853942a2212c424541245094c094e19b50400442b8215828ac14e50a620a37145d0876021f041484cf0bf782ac0582829ca196920b4109d18ed105a197f10ac1c9d0d9a43420db683a521b88737410051cdc90554371010f010fe42aa199e333a0bc0865a4340242e484cc17810cb486914846a1a04186e061c204b05e142fe02fec32cc14d027cc4168854c1001200a124615fe2bee15f62c6e135e13961b8e39be1b8e389e0dc210520bc0865a4851a18702138905d197f053942f0219690c70863a461b819f065fc17810cb4861c20f9053942f0219690d008d07434321a040d080d0e06d3036d80d9c42060a7285e0432d21a451a4c8694434081a101a1c0da606cd01b7020b40cbf433e041740c74862a17ad049147ff83e9824d417382504124912fc04c109410df746fd21b880dca0746039e0419032cc124520c2196a1bde86f9437101b940e94073808030bbe82f0a18600c2c17d20cbc126a0922865a424c0cbf829ca19f00c4031da0a728cf7062b863a823a0414834086bc82f0a39b90e7086e2037281b841cec06f90384017d109208616081f04ea86830da78340836980c4818e2115c205a0dc437de17ac8816436723438343410050bc289c60306010510842275a0c42160209542efe185c13aa08288480123f0e97080301bc01bf4073804632118909248bbe45dfa12e012ae12820d021aea0dc41b861b4c18e20a728528051b054484738414829ca14d018ae27de0a728c47029509e68200a12490bc289a7026a017d11cec873c473da1b880dca06e806ef037e81b9e046242502116420a414e5140e277e200232da102c849a4683a1a10693433ec19fc333a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19934 24029 == pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19934 24029 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 5 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 5 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 120, 145, 169, 182, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b91 b96 b103 b124
