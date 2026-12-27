import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348965891)))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 13087563907))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 1171471)) (.fork (leaf 43433863536647) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 96217938911367) (leaf 113811198828687)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (leaf 29139004497941))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516071190661)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (.fork (leaf 26) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 10671579283)) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 55528894308389))) (.fork (.fork (leaf 55528894341157) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (leaf 56628540137479))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127005875364007)) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884109)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105872015) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 132504104607919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956063))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (leaf 8657575999))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (leaf 17248559293)))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 125907571875973) (leaf 136617030286625992909299906))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127008023060679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 137221566956385805480247430)) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (.fork (leaf 57729259986953) (leaf 57729796874309)) (.fork (leaf 48933166948361) (leaf 57729259970569)))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 42336231399437) (leaf 51132727140421))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609439662223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 103367511405016791359471638)) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122609976598687)))))) (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 15772475619) (leaf 16309379299))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192165))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446)) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 132506789224625)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (leaf 68727329300533))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69827109511271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (leaf 136905775440087)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 140204310323415)) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816731)) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (leaf 68727732084845)))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (.fork (leaf 4227337) (leaf 4243725)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4358437) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4292929))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (leaf 4292945))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (.fork (leaf 4211047) (leaf 4243821)) (.fork (leaf 4211055) (leaf 4227445))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (leaf 4243835))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4432411)) (.fork (leaf 4465183) (leaf 4497955))) (.fork (.fork (leaf 4530727) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473271))) (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4407759))) (.fork (.fork (leaf 4506063) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4424161) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4424173))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (leaf 4407799))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4440573))) (.fork (.fork (leaf 4407807) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 12080021515)) (.fork (leaf 12214951990) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 876555))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1138803)) (.fork (leaf 1990795) (leaf 9663832080))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))))) (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 483347) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1204291) (leaf 1597587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (leaf 1794195)))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (leaf 1925139))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (.fork (leaf 10201489432) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1532067) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 1335411)) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (leaf 116559775957036))) (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 13087653934) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 11677884462) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 12550848566)) (.fork (leaf 13087719478) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 12214755382)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (.fork (leaf 13423304776) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (leaf 1794115))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (leaf 1794163))) (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (leaf 16107044971)) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (.fork (leaf 1925235) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32718755889c619963c718b958c18258e3173b1a38c2aec48e30ccb1c38c372c50e30eab1838c34ac60a1207186158fec61c562fb186658dec61d9627b185ed8eec62ed63f3095d8c36ac6763363111d8c3b2c7b631fdb1bf04b6c62f460a4c9ad8c38c44b6317f104a64e6c610f629b186658c6c61856246090d8cb68452013eb186718370a5d630a311b58c22ac4d630ecb19084eac63fb62ab187658cac61b5623809158c2d3479630a7d1658c24d469630c7d1258c5eb471630eed072e4a2c61b4a30b184c4882c61b0a30209f98cdf845e630de91b98cfa0417d127319a7083b6a76631f791598c2c8466632b11054a48cc619963d3187658b4c617b635318bb5894c6169a393186f48a4c617d231318434884c614521f2c9f18c2c845c630a5104e84d8c61d56263186658e8c618562a3186b58c8c663020be89118c200478630d4d1618cac4468630c951218c2c8470630c811418c5f8c60630a131018c344c7fa31fe317e8c384c6fa30b1313e8c5e2c77a3094b15e8c342c47c133d18b958994247a30ccb0b954f746169a2dd184a18d74618aa25d18bd88e746171a29d185708c7461c2221d186158fb4614562ed184958db46199626d185658eb4613962ad1862d8cb461cb622d1869d8f34610f62cd1866d8d346193624d184ed8e34610aa28d194808c3461c6a20d1869a8fd46149a2f5185f68dd461e1a275185e18ed462f462b5184de8cd462e8a0da491a8c30047aa3091116a8c25046aa30d4112a8c7f4472a30be914a8c32ac62a309cb0fb54854618023e5186158b9462e56365184888994612821fd09d28c244454a308ab1928c3b2c1c55225186a68f1462fe62c5194488d14618262451868e8e146143a28518705820b260a324610478481462ffe3f9193c88be4618723791871c82a3a4f2317ff1dc8c7ffc57231fa719c8c28e43f8d239186008f64611762d91855d8d6461d96259186e58e6461156299186958c6463fa2219187088fa461e222e918bd08da462e762691845d8ea4615762a9186658ca461d96229186e58f2461d562c9184558d2461a56249184788e24670c21fd09448c2fcc612317f31048c7f8c7e230c131788c5e2c6e230e4b1388cfb8476230ce30bc14ac461a9a3311872188c463f663d1185398b4463fc635118489894461416391185258a446109631119f708844616863de09f08c2e0c5c23091304254d84615aa2611844a8e8462ee62a118609821ca64230e2b1108c3b6c56813c1184788b0464682341186f8890461db638119a70838c2502330a104784c0461c22201187268ff8612562fe184e58276a6fc30b4d13f0c3a7477c3179d0f964af86169a33e195b08250a47c33ee11ef0c338c5bc317831af0c7e0c4bc30a031cf0c23f4105929e184918c7863fba1f2c90f0cb98416993ee186a68bb861c8636e1997089b861b863ae186be8ab8616fa0b829970c238c45c308030bc14f38615962ce1859d836f269c30ecb0455493861a9a38e184798a38619e630e18ff18838618263f618fd98bd861c163761844a89d86143a3b61868e820b256c3256119b0c7cb446c30ded1eb0c5cf45ac308431ab0c2a8c1245256185a68e5861286296184368c5863fba216184218f9861ac609229730c36746cc30c9d0f96499864a420a329d30c30ac54c309111930c2d04180122618bca8f186172a2c6186368d18617da1f2c9230c29841221386186f88244250c309111830c25041c612061876587e6a7f431fe305194be861e420c809bd0c32044f43082d1dd0c344c57430b1306854ce863fd20f1891d0c250c7b433c4116504b6861996087a9ad0c37641ab125a186548320273430eab14d0c34ec634308f110d0c33841b793ea185a68ba86128636a1846e89a8619ba0c7c9d50c2aec55433bc11950c372c454308091e50c34ac12212ca1862a8d286185624a1846d8e286122228a1840483c3261430ccb07554828612863f2186d58bc8618f62b809b90c2c341245272184a68ec861cfa2b21853e8cc861b46232185b18248a7a430e3d13e04b48618260cf29a90c2b24113125218ff1834ca72431fe30fd94a4861286312186c688486131a3e2184788b886161a362184048988612463a2184888a8864902087a9910c263444430da304914f08612622c21849f8d0862ede0bb09210c342c70430c811410c2c4c1a25302184a1880861d563fc1843d8bf0611e237c18bc68248a4f830edd063e4ef062e762bc1855d8cf06199623c186e58f7061d562dc186958d70611e225c18544838427383294114e0cb604718131c186008870617b63ec18fed8bb06199636c1876589b0618563ac18b958ab061b5632c1870888b0612223cc18bd08b306468234c1878889306112208309c60c22ec51830ecb1860c7e6c2f2920c185ed8fd063fb62f4186658dd061d96274186158ed061b562b4187088cd061222234187268f506129a2d4185448d506101208f092a0c359472830ce51a204a5061286314184fa885065b023e418bca8b9061c9a364184a6899061cfa3a41853e8a9061736324185b1889061b463c4186658b10610f609229a20c24c448830d4d1c20cfe0450830bb11820c36fc40830a7f04164fe061a9a2f8184f78de06183e082c93c0c3bd477030e8d07264ae06124633818586823c247030e111ec0ce60412212d8185a68d606173a2581854e87cb273030ae114c0c298411e131818600886061a8209109f40c30045d030b4d1b40c2f6c4d030d411d40c28a4550309111940c7cb445030d2b1e40c5fb459030dcb1a40c2aec14f924818665830aa71030c9b1440c272c6103092b1040c398412213f0184008bc06126237018bff89c063fde3b01842f8ac0610fe3301864088c0617623d0185098b4061c2609529a80c24c44a030aef1c80c3afc1761290184a18c4062ffe210191008f80616fe2e018bbf8d80611fe260187778e806137e2a0185718c80613c609229100c250c780317ff1600c3b8c68030de31200c2f8c70030bff1400c207c60030c7f1000c2bfc1245) (ReplayFast.packedGroup 6 0x20b985a68fce612862f39974c8dce611e2273994b88ece61d562b3984d58cce61b56233986658f4e615962d3987658d4e618562539856d8e4e62e76293984158c4e63fb6213987088f8e612222e3987268d8e6129a263986b08e8e618422a398fd08c8e6111a223984c68f0e64f022c3985a08d0e61cc2243984918e0e62fc228399ce08c0e61a46203986d18ff6618b22fd9924c8df6618fa27d9871e8ef6619da2bd98f968cf66115a23d9992c8f766113e2dd985c38d7662e7e25d985178e766122e29d9843b8c7662ede21d9865f8fb66135e2ed984008db66126226d99b2c8eb6671b22ad986408cb66142622d991ac8f3661c262cd98b988d366196224d984a98f08271b30d4d146cc3c8461b33b59106cc7f8c7eb30f1317acc282c6eb3082113acc379410593b5987698ad662ed2335986648393a46b30e431eacc204c5ab30a131aacc304c4ab30e131cacc232c52b3094b18acc370c42b30a451f2cc238c5cb30c0304b14d9661002265986a68e9663e522a5984548de8264b30801112cc7ffc78b30c4f162cc36dc68b30a87122cc205c70b3091f142cc39bc60b308df102cc30bc7f330b0517ccc5f646f330cc913ccc966477330d6915ccc23a467330ac111ccc32847b330c8116ccc224c6b331fe30bf1496661da6399984e98a6663fc631998609886663fa63e9987198ce825d330b091b4cc2224602126999f8c82cfa753338c1053e4aa6617b632998fed88a6619963c9987658b2666ed2349986d5823c249330b4d1c4cc29f451330e7d184cc22f463c12099840c823627e330ef5178ccb4646e3308f1138ccf46476330d8d17d44ac661c9a331984a688c6664420e7c9e8cc2a2454d12d1986008d4661d56251986658e466185629198b958a1a2623317e3108ccc4a457d13e1985a68b8664312361990d4830524c330c811d0cc5f8c54330813190cc284c44331fe31e0cc304c58330e131a0cc3b4c48330b331c0cc20cc50330d69180cc396440330cc90bf44ffa653d20c8097f4c20046fd321e913f4ca7a477d30c8115f4c390c67d317e311f4c284c7bd31fe316f4c384c6bd3178b12f4c252c65d139e984718370a53d30f2118f4c2b94152921e987218fba63f662ee985398dba63fc626e984898eba614962ae984258cba61b8622e9847185e0a79d30eab1674c332c69d30c2b1274c5cec71d30e111474c244461d30d611074c7e847ed30ee116b44bda61d961fda9bb4c30ac4ed3173b1db4c384456d3091119b4c358446d30ce11eb4c7e845ad30e6119144d5a614fa2569873e8e5a6187a2969841e8c5a6124621698b9e87cb27cd309f51734cb6046cd30bdb1334cc70474d30ccb056d4a9a6180232698726889a61db63c6984ed8b1a61d96346984e5891a61156386984958a1a61062306984a08244240d30ae11fd4c2e345f530e111bd4c26244f530c2b1dd4c332c2f552ba9852982ec2675309f511d4c39347b530edb16d4c276c6b530ecb12d4c272c73531f9b14d4c24ac63532a610bca486a617da0a7c9f54c238c7d612ea984a18daa63ffe26a985028eaa61c0a2aa9870f8caa61a4e22a98ffb8f2a61bf22ca986d28d2a6163624a997d88226a71530dab1454c2eac61530ecb1054c372c7e531fdb1794c29ec6e5337e11ee449ca66fc225309d94c364456530c291994c7f444653172b1e94c32ac5a530ccb1a94c272c4a530bdb1c94c7dac525337e105f44c4a63fc6212986718f8a62f1617829714c5e2c3f05362986fc8e2224c530ef504bb4e8a61c262a2984a982ec264530d4f1114c2f3c78530baf1614c2c14685317d91214c332470530c451414c34a460530d691014c3b4c7f9309d317e4c7f8c6f930c1313e4c34cc77930e3315e4c2d6467933d2104cc48f261dea0b3e9ee4c2d345b9309431ae4c39f44b930a7d1ce4c7cf453930cbd14f04c7264e9209d290e4c5f8c7d930a131764c7f8c6d930e131364c5e2c7593094b1f704ab263fc6178a9964c2d34459309431e64cdf8459930e7d1a64c29f449931f3d1c64c7cb451931fdd1864c29b4419309231fa4c2fa45e93087b1ba4c332c1ad527498609838ca769321e115a4c39f466932be1053e48d261d563d4986658b526185635499538824424a930d511b244e5262e6a294984728225262930b4d10a4c250c7c930e7d1724c9e2414f936498bff8992643e23a4999248a9267be2177e9924c2cfc44930be31d784f12615122c499de08d1261c222449873e8e12614fa284984958c1266b12204984e58326a7f130c5517c4c28ac6f1335f1049549e2617463b8984918ae26108a33898b9e88e26107a1f2c9ec4c37b45b131fb505ba4d6261286258987448e62616c6298986d28c6261746092290c4c2d347d130eed060a4ba261a16082c9b44c20044d131fb31d44c39cc55131fe31944c2c4c451317e31e44c5f4c59130c811a44c3c8449130b290fb44e2262ffe288995788c2262f6220899b048fc2616fe2f098bbf8dc267c12270987088ec2612222b0985848cc266a12230986658f42617b62d099bf088d426a1333d106004942610f63909863d8a426199631098765884267b623a309f04c30ac5c1321b110384d82612862609862a8e82647e22a0985848c8261e12220984448f0261c222c0986158d0261456240984958e0261996280985658c02613962009843d8ffc619b62ff1864d8dfc613b627f194808efc6149a2bf186d28cfc62f460f0c91f8c87c47be3215116f8c332c6de135f18565897c6139639f1866d8a7c613b631f187868293243e30c011f78c3aac5de30ccb1f284dbc610f626f194808ebc61dea2eb09578c5ffc65e329711178ca40479e328f11678c2dfc69e3177f1278caec471e3207118284a3c646e230f18478883c66ae23f7187158bdc612563771876589dc613963b7184558adc613b63371877a8d6c246e30eab1eb8c332c5ae30c2b1ab8c38444ae309111cb8c3bd45ce12971853d8c5c67362217186e58f9c6175608f09738ca9c46ce308f11338cf04474e339b114804a9c61802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd251f2a4e0d611122835874489a62606b1fb1101ac21c45fa93fd584c68248a5fab35d51dc24df561da627d585e98ef563fc62bd584898cf56149623d584258f7561b862dd5847187e0a6bab26d512eac393473ab094d14eac2c3463ab3aa110eacb2847dab3ea1176ac332c6dab0eab149049b5613b63ad584e58ab5612562460996ac200445ab2f551e6ac338c59ab0cfd1a6ac7e0c49ab178b1c6ac212c51ab1fe3186ac244c41ab17e31faac29cc7fd12f5586a68dd561c86275597f48ed5618062b5587018cd561b86235585258f55612962d558ff18d5561c2625558fd98e55612162955874a8c5561aca082c90aac363411e13e5586a68b956128636558bff899563ffe3a5592e28a9562ff232558482889561c0e3c5587738b1561d6e34558637891561dde385585f78a1562fde3055840f88156143e3f95870f8be5614e23795841189e561a4e3b958ffb8ae56105e3395865788e561dea3d95904a8b656183a3595844e896561c3a3995858e8a65612de319584168865614163e958ff18ba56146636959be289a5612223a958fd08aa561802329585a088a561cc23c959c608b2562f1e3495873e89256160a38958bec8a25619923095876e82662412b0c551f8aced945e2b2ee51b8acef144e2b2e151d8ac2f44562b2a69198aca594462b0c011e8ac7f545a2b0c351a8ac84544a2b0ccb1c8ac2f6c522b2d81188ac7d047531211585cd8f85674c20d94970acb0546c2b2a15130ac332c742b0adb13c04a85617b6321596c0888564f023c158bf28a912582b30651a0ac3934482b094d1c0accf94502b0831180ac5cac402b08ab1ff2c332c5fcb0ecb1bf2c7f2c4fcb0deb1df2c2f6c57cb0e2b19d24cf96594223e586658f7963f962de586f58d79617b625e596c08e796474a29e5873a8c796122221e585ca8fb9640c20e2a9772c20046dcb0cc11372ccb9475cb0e111572c3584504932e5861588b9614563ce584958b3961a5634e5866589396159638e584e58a3961b9630e585ed8839619b63f6584ed8bd961576376596c089d96448a094c9db2c315456cb096f19b2c829446cb0b911eb2cef145acb0c011ab2c35844acb0c211cb2cf69452cb306518b2c253442cb2a651f32c332c59412e6585a68d996107a2665873e8e9963f5a0b989532c315464cb1fcb1132c37ac78cb0bdb1632c8e9468cb09111232c28ac70cb0acb1432c336c1e193065856d8819613b63fa586658be96139637a58fe589e961bd63ba585ed8ae96125633a5848888e963f4239249ed2c20045b4b0ed51ad2c3b844b4b0ecf1cd2c2f64534b0d2918d2c3114434b3a191f52c32045d4b17ff1b52c3c844d4b1f691d52c3b4c554b1fe31952c3c4c454b0d331e52c32cc594b0a8b1a52c2084494b0b591c52c2ee4514b0de51852c300c167920a593e28fc961ac22f2593928dc961d1a2a689392c3004764b25191592c7f2c664b0deb1192c2f6c7a4b37c51692c24446a4b1fa11292c9094724b0b4d1492c5f84624b0e611092c31647c4b178f1712c2c146c4b17d91312c3324744b25991512c35a4644b09291112cd964784b0cd91612c22b4684b08bd0f96490961002382586608a0963ec2302587678809617b23fc586948bf16188a26189be2c3154578927c5862a8ef161c222bc585158cf16125623c585658f71613962dc5866d8d71613b6264492e2c250c738b17ff14e2c7ffc638b0c5510e2cf3147d8b0aff1762c7f0c6d8b0b7f1362c5e9c758b3ea11562c7cec658b0cbb1162cef046be13cc59a628b3162ffe08be9a62c250c498b1fff1c62ce914518b17c31862c23fc418b2d4506334fd1615b62f4584ed8dd161996274584e58ed161d562b4584958cd1611e223459e8c838427a8b2d0104854b5161dea35459ca28bc624a8b0d8d04c44e51618aa2945974c8c51611e2214587558f91619962e45846d8d91615b62645878682532748b2b851dc24a9161db63245903082e52448b09431e22c3154588b0e7d1a22c368c1e19244584a18e1161b56284585d58c1161d96204586e58fe163fb62f85853d8de165b0227859110839f2770b1fff05534ae164d32338585c888e162fa23d8584878b616790a3585860e89616530a3985844e8aa12530b094318c2cba64430b08f11f42ca5c45d0b0eab1b42c332c4d0b0adb1d42c5cec56312a858faf8ca165b7222859a8283002790b0c011642cc2e4690b0d7f1242c7dfc710b0c471442c225c610b09771042c2bbc7e0b0d9f1782c3afc6e0b0baf1382c34bc760b3e051582c7d7c660b2a991182cb6047a0b0d511682c23c46a0b0eab1282c332c720b0c2b1482c2e6c620b09111082c2d042f293e059edc8b8162fbe36058b9a8981653f23a0586a88a81616a232058478888161d563c0584d58b016199634058565890161856380584158a0161c2230058488880162fc23ff98fd08bfe61cc237f9862c89fe61a9e3bf98bec8afe6160a33f9866488fe64b323df986b48b7e611d235f99b2c897e6162a39f9857e89ae253f3080118fcc8be443f30d651f7ccdbe45df3297906404dbe61a9a26f986898ebe662322af985898cbe61c062e88917cc200479f30d4d167cc390c69f32979127cc320471f317e3147cc284c61f30d13107ccc4647ef31fe317bcc384c6ef30b1313bcc300c76f30e0315bcc2c2c66f3094b11bcc342c7af30dc316bcc20b46af30cfd12bcc3b2472f309dd05d64a5e67372317986b0885e61c223e7986a88b9e650220c2a9b3cc20044cf30d4d1d3cc390c54f31fb3193cc2c2c44f329e91e3cc225458f30c811a3cc339448f30a131c3cc344c50f33119183cc384c40f30b131fdcc300c5f73094b1bdcc342c4f730dc31ddcc20b457730cfd19dcc228c47730ec905d64f6e679d22db986a8823c26b730d2b12dcc372c157539b98f948a6e61e4231b98572886e653d23eb984108bae63f6636b98ff183c4a4d7308011d5cc5f6455730cc9195cc35a445731f291e5cc3204597336591a5cc5f8c49730ddd1c5cc2eb451731fe305854c2e61802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20dd9480886b27ebb2e5d17aec99b46ebb355d13aecb5b476bb1f6915aec2f6466bb0bcf11aec3af47abb17df16aec5cd44139355d85a689576115a395d87648a5763e5a315d847488576117a3e5d85ec82f3a5cbb0b4d1b2ecee744cbb325d1d2ec7cb454bb08ad1bce4c9761002225d98568f1761da62c5d8fd98d1767f3a245d85e78e1761d7a285d8bef8c1762e6a205d867282a527f3b0bd917cec5ca43ed1379d840089e766f420d4c9dcec25b4573b1f3d19cecfdb4473b17350bef4f67610022d9d859a8d676156a259d86da8e6762fbe299d964e87d7a633b3e9d10cece88452013e9d93568ba761222369d869589a761b963a9d855d8aa7618fa329d853e88a765b023c9d9b8e87d7a593b209d1a4ecfdb4493b0c811c4ec3394513b17e3184ece4841529209d94f48fc763f662f1d9a36829ca6e3b0d4d138ec2d34763b0edd158ec5eb4663b1f2d118ec25b47a3b0eed168ecc7b46a3b266d128ec8074723b0825148ec3094623b221d108ec20b47c3b0afd170ec3b246c3b0d65130ec7e0c743b0bad150ec7e2c643b0c1307854887614163c1d84858b0763fc6341d8709890761726381d84a98a07613a2301d8bc88d402403b08011ff6c35345fdb206d1bf6c7da44fdb0ec91df6c2f0457db082d19f6c282c47db090b1ef6c7f8c5bdb0e131af6c2e4c4bdb09531cf6c274453db0d891a804c7b6100221ed86a68fbb67eda2eed8b9a8dbb62fbe26ed96768ebb61dc22aed85e78cbb617b222ed90368f3b61d9237a09676c315469db0a111276c30ac71db0ccb1476c316c61db0e5b1076c215412693f6d84008bdb61a9a376d864089db62fc63b6d86898adb63fc6336d858988db63f663d6d86858a5525adb0d4d1ab6c32a44adb0b291cb6c20b452db0bcf18b6c282c42db0ebd1f36c7f8c5cdb17df1b36c7ecc60d9266d90568200274db17d91536c332464db25ad1136c23a478db0ed31636c2f4c68db1fe31236c244c70db0a531436c214c4459306d8b9a8a7a240db08e91fd6c35345f5b0ed31bd6c274c4f5b1fe31dd6c304c575b0a0b19d6c3c2c475b082d1ed6c2bf45b5b0d6505d64d6b6170a085892d6c5f64735b0cc912564a6b6100231ad859083202435b09431f56c92645d5b0abd04914dab644c20b4c9356ca6c417b53aad86c483742555b0d891956c2744455b179106404f2b615762cad86e58d2b61a5624609256c2004715b08e91456c3b4c615b1fe31c16482b61da63f2d85e98bcb63fc6372d848989cb62fc63b2d85298acb610a6322c9996c390c465b0b051e96c5f645a5b0cc91a96c23a44a5b0ed31c96c274c525b1fe31896c304c425b17331f16c292c5c5b08b31b16c24e44c5b0dc31d16c33f411712a2d853082842645b0c811116cd404785b17911616c362413a1342d86018370a485b08011c16c5f8c1901282d9be68c0b64e9a202d84cb8ff3617de2fcd8bdf8e3326f9b094313e6c3074779b2ecd15e6c7dc4679b0a0511e6c38147b9b0de716e6c5fbc6b9b087112e6c9634739b0c0114e6cbaa4639b096910e6c8ed47d9b0af91f2a4bb36128636cd926689b36101a3acd86068ab36129a32cd914688b361bf23ccd85878b336113a34cd99d485d7a499b28cd1c66c9634549928cd86008c3361e2220cd84488fd361b2e2f4d84188dd3658ea094293a6c3004769b344d15a6c26044699334d8bd18248a469b0c011ea6c250c5a9b258d1aa6cf9344a9b2a4d1ca6c2814529b0e0518a6c32bc429b0af911da4f93612862e4d84068d9361b5e264d84a68e93615f2228c9526cd8a4649b35d51126c8234789b0d251626c2be44b89344d875c891365f1a384d8bf38a13618de304d874f881363f3e3f8d92c688e325f1b240d1bc6cbc344f1b258d1dc6c24bc571b172f19c6c20bc471b36291ec6cd7545b1b208d1ac6c34945709258d84a18e63618aa298d84fc8c636451a218d87268fa36129a2e8d86068da36691a268d84388ea3610462a8d9c068ca3670ca0f1a9146c3004791b0edb1646cd6d413b5348d9046892364daa388d84a68a2361012308d9d288d6c2411b234910064fc362f460da49786c30046e1b09431386c3c44761b08911586c3244661b09711186c35c47a1b0d971686c339c6a1b09f91286c30c4721b172b1486c7cac621b08ab1086c332c7c1b0acb1706c3b2c6c1b087b1306c206c741b0edb1506c3934641b094d1106cff54781b09431606c5e8c681b0ea3065c4903616723ff49c06c250c501b0a051806c38141b49200d92a4823c27feb0d3f17facefd46feb096713fac3adc7be93bf59cba8afd66bea33f59efa88fd62fde2ea89efacd7545beb3629171a4d7d6180225f587888e7d6112229f584b88c7d61b2e21f58fc08fbd63f622ef586388dbd62ece26f586fc8ebd647222af587188cbd62e5622f58f958f3d611562cf586558d3d6199624f585658e3d61d9628f584e58c3d63f9620f585ed8fdd610f62f75868d8ddd61c562775844d8edd63ed62b759bf08cdd6629223759ee48f5d61c222d7586d28d5d61bd225758bac85f8272eb0c0114bac250c62eb096910bacc0d47ceb31b5173acbed46ceb0f11133ac224474eb0971153ac305c64eb0d97113acf9a478eb0831163ac5cac68eb08ab123ac332c70eb0ecb143ac21ec60eb0edb103ac22ec7f6b272107264bed65c6a37b5860089ed612863bb585028aed61c0a33b59f2a88ed61b4a3db5844d8b6d6193635b58765896d6139639b584558a6d61256286098dac3004436b09431f5acc4d45d6b0a051b5ac38144d6b09051d5ac381c556b0ee7195ac379c456b17ef1e5ac287c596b0a711a5acf954496b0da51c5ac2c6c516b089b185ac326c416b0ccb1f9ac3b2c5e6b09cb1b9ac7f2c4e6b0deb1d9ac2f6c566b08ab199ac24ac466b0a311e9ac24445a6b0e111a9ac2e444a6b0d611c9ac3084526b3da511d24c4d65c6a213584c0830027c6b37d507214b8d6786a36358726898d615b63a3586658a8d61d5632358478888d65d323f449e1ace0d4586b08f11a1ac8d24486b) (ReplayFast.packedGroup 6 0x205387658fe4e17b62f93849d8de4e1176319293c9c226c77270ecb15c9c5dac17d1339385c8821e247270c551ec9c3c6c5b270c9b1ac9c2b2c4b2709cb1cc9c24ec53270cbb18494c64e147a21938f968fa4e2e7a087c9749c26646d270e991349c37643fd13a938bec82f22552717d91949c2b2411d12293862a8f24e1b762c9385dd8d24e1596249387658e24e12762893845d8c24e147a087c9049cbe8410013f1384988bc4e11423713958989c4e17623b138fc88b0b2562708011989c2e24462709d11e89c314419012d1385818310a6a270b4d1289c2f6c722726131489c878462271f2d1089cbd8c7c270d031709c38c46c270bf114714984e169a3a1385ed8a84e42d2321385a68884e1d563c1385ed8b04e12f6341384788904e43c238138f968a04e5ec6301386818804e14623fe3844485d8a5fc71fb31bf1c29cc4fc71fe31df1c244c57c70a0b19f1c292c47c7084b1ef1cc78c1b852de39751834ba6bc717d912f1c23a473c71f6914f1c2b246cb131e386a68878e19c63ee38bc18bb8e3f0636e387018e7824dc70b4d1d71c315455c70c5b1971c396c45c70bdb1e71c215459c70a351a71c20543e5924e384e58e38e125609109471c369461c7246312b14838e12963f6387098284a5ec70b4d1bb1c5cac4ec70aab1db1c332c56c70dcb19b1c2f6c46c71fbb1eb1c7cb45ac70d0306214d58e1c52179892b1c7f6c72c70bbb14b1c87841885316384a18858e43c23e6386218b98e1ac6087c9b31c2c2464c5266387818310a74c70bd91531c34a43ed1326387308204244c70d5105184f18e19c62c63867e87e0a68c73ea306404918e1d96089a9c31c353450c717e31831c344c40c71fe31fd1c2c4c5f471fb31bd1c342c4f470e951dd1c2a5457470d6519d1c3394105923a38540830027b470a7b16d1c372c175535a385ec8da224b47087b1cd1ca40453470a6118d1c29f4434735b904884fa8e17b224889751c20046d470d4d1351ce2f4754736c31551c3c1465470e911151c2e2479470dd11651c2e4c694717931251c214c71471fe31451c304c614709131051c5f8c7e4717331791c282c6e4708b31391c2f4c76470a731591cfb0c66470d4f1191cf08c7a4730231691c32046a473dc31291cd5747247082d1491c25b462473f9d1091c32a47c470bcf1711c5da46c470abd1311c3af4744708c91511cc9f4644717df1111cc1b43ebd3c2384008b08e166a3423855a8908e1b6a38238bef8a08e7fd21f5e9811c200440470c811fe1c35345f873dc31be1cda0c4f87082d1de1c3b245787176919e1c7ce447871f29049c4f70e17b62dc38fed8d70e199625c387658e70e185629c386d58c70e11e221c38bc4882027d8717d91761c332411d136c386a689b0e74da3ac39ece8ab0e4cda32c386a788b0e51fa3cc392fe8b30e4a0634c393a18930e105a38c39fce8a30e6d0630c385e78830e17b63f438fed8bd0e19963743876588bf24e8708011da1c353456870e4319a1c5ffc46871fff1ea1c3b245a8708e91aa1c5da44a8708251ca1c2b1452870dc518a1c7ca4428709c11f21c2f045c871fc11b21c27444c870b931d21c5e4c54871f931921c214c44871fe31e21c304c58870e131a21c244c48870a531c21c2d4c508717331821c292c40870c931fc1c22cc5f0717731bc1c202c4f070ef31dc1c29cc5707350119c1c3424470709391ec1c31845b0708b91ac1c2ab44b0709ad1cc1c3bf453070c9518c1c370c43070d0d1f41c32345d071f35056a4da0e169a268384b68ea0e7f3a2a8386548ca0e3e5a228385e78f20e2ed22c83841e8d20e1192248399818e20e1996288387558c20e10f6208384788fc0e52022f0387308dc0e2f12270386708ec0e18fa2b039adc8284266070eeb1181c5cec7a070c7d1681c3c946a070e61042c4940e1002390386a68a40e169a31039dfe8840e105a3e0384b68b80e1902360385098980e1c263a0384a98a80e6a02320386048880e11e23c0387558b00e1b56340385d58900e1996380387658a00e1b9630038b9d8800e3fb63ffd853d8bff63e5a37fd948089ff6107a0c7c9dfec3b2457fb08e919fec309447fb08011efec2bf45bfb1f831afecc2b42f1525fd86a68e7f67efa29fd84168c7f61d9221fd9aae8fbf611d22efd85ed8dbf63fb626fd85ec8ebf619962afd87658cbf6179e22fd86158f3f61b562cfd84788d3f62f1224fd86708e3f61cc20a10947ec24c461fb090b107ece77477b93f7d84b68bdf67f3a377d85e789df6157a3b7d875e8adf62fbe337d9ede88df619523d7d8bb48b5f61192357d9cbe895f65aba1f5e9cbecc9f452fb0bdb18bec7f6c42fb0ccb1f3ec3b2c5cfb0c2b1b3ec36ac4cfb08f11d3ec5e2454fb0ce107084c9f6169a227d8f968f1f65b022c7d841e8d1f61cc2247d9bde8e1f61cfa287d87928c1f65202207d842c8fef610f62fbd866583baa6f7b173b13dec2aec777b0ccb15dec372c677b39a111dec34ac18213dbd84008b6f664ba35bd8640896f63ebe39bd85098a6f61c2631bd84a9886f66a023ebd86048baf611e236bd875589af61b563abd85d58aaf6199632bd876588af61b963cbd8b9d8b2f63fb634bd853d892f65b0220dc9c5ec2004517b0d4d185ec2d34417b0cf11f9ec21245e7b3a6d1b9ec353c4e7b09611d9ecf674567b319d199ec9ab4467b3f5d1e9ec7d7c5a7b2d811a9ecaf744a7b3bdd1c9ec99b4527b355d189ec20b4427b096d1f1ec7cb45c7b083d1b1ec32044c7b17e31d1ec284c547b1fe3191ec384c447b0b931e1ec5e2c587b09531a1ecd404487b0d891c1ec3744507b37dd181ec7d8c407b27dd1feec5da45fbb176d0bc14df76795a0e7c93eec5ce43f053bdd92108200257bb093119eec353447bb266d1eeecd5745bbb21dd1aeec20b44bbb090b1ceec887453bb0e1318eec3624545121dd85a68fb7612da2edd86548db767f3a26dd8f968eb762ed22add85e78cb76107a22dd84648f3766b5a2cdd87758d37613d624dd86658e376159628dd843d8c3763e76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x349b85bf8926e6fc2177e9c4dc5ffc51371fbf184dcdf8418fd209b978d8fc6e6fc22cc4978dc30046e370b4d138dc250c763717ff158dc337466370aff118dc2ed47a370c7d168dc2aec6a370dcb128dc34ac4301391b8bff8a46e1856311b8b958846e1dd63e1b848d8b86e1636361b856d8986e2e763a1b960d8a86e15fe321b85bf8886e17c63c1b85da8fa8258370c011a0dc5ffc4837286b1c0dc29c4503717b1180dc30a440373c6b1ff5c35fc5fd7177f1bf5c7dfc4fd70c471df5c225c57d7097719f5c2bbc47d70d9f1ef5c3afc5bd70d2f1af5c31744bd737e11cf5c7d7c53d717db18f5c7f6c43d7083b1f75c35e45dd70acb1b75c3b2c4dd709cb1d75c286c55d70aeb1975c31ec45d71feb1e75ca40459d70d391a75ce1ac49d70c011c75c369451d7306b1875c204441d709111fb5c35845ed70b091bb5c33844ed70ae11db5cc72c56d70b3519b5c5ee446d70bcf1eb5c5f7c5ad708451ab5c2ebc4ad717411cb5c348c52d71fd118b5c20dc42d708f51f35c96ac5cd70b211b35c2b944cd70c511d35c2aa454d72db31935c208444d736b905c94f1ae60d62c6b84888d1ae176a2cc49235cf6cc5f55386b864489aaa50d732ab16624c1ae1a820c009035c5e2c7f571fe312164beae1a9a37ab958889eae72923bab9e958aeae1aca27a099d5c96ac47570ae51ed5cb4ac5b57292b1ad5c300c43d125ab84008e6ae1c8629ab86408c6ae465621ab85098faae18062eab87098daae12960dc29355c350410213aab8ba08aaae1dea0e309955c250c455737e11e55c7f6c59570ecb1a55c36ac49570c7b1c55ca4045157380d1855cecac415708f11f95c20345e570c0d1b95c26fc4e570bb505264ecae14c22b2b84888ccae176a0b3e9195cc4647a570c8104004b4ae152a352b844a894ae535a392b86b28dbe252572fe307214c4ae12c21f989095c254476513e2b859c8b8ae5896362b8bde898ae177a3a2b9bf08a8ae2f3a322b85ed888ae2fb63c2b8fed8b0ae1996342b8565890ae1d96382b86bc8a0ae1796302b8615880ae2e563fcb86b58bf2e1dd637cb848d89f2e16363bcb874d8af2e105633cb85f588f2e1b563dcb85758b72e1b4a35cb9b658972e170a39cb84788a72e64c631cb8ff08872e19c23ecb860c8bb2e3f9217989b65c30044d970d4f1d65c2114559708191965c5ec445971ff11e65c2fc4599708111a65cb92c499708371c65cfd2c51970ce91865c336441970a810bf04fd2e18022f4b85748dd2e1442274b8bf08ed2e17522b4b84608cd2e175e234b84b28f52e55662d4b98f98d52e5b66254b857e8e52e1bba294b84e48c52e535a214b85d68f92e517217e29725c30046c970c551325c7f4474970c211525c5f8464970cd91125c33a478971f6504604b12e1af2244a9a25c244c14e5244b9a058e12e106e284b94458c12e4066204b9bc58fe2e1b4a2f8b851489e4a6f17353313c5c300477170b4d15c5c35ac67170b6b11c5c5dac7b171f6b16c5c332c6b170acb12c5c3b2c731709cb14c5c7f2c631717cb10c5c346c7d170e2b1745c22ec6d170cab1345c2114751717b11545c7fc465170bf11145c204479171fd11645c3084691717e11245c28a471170abd12994a22e1286308b96058822e10523f0b841e8bc2e17d2370b93c989c2e1ad63b0b85b58ac2e2ed6330b86d288c2e19963d0b85658b42e1d96350b85c28942e1d56390b8bd58a42e19d6310b84f58842e1c563e0b845d8b82e11e2360b843e8982e6cc63a0b855e8a82e16c6320b860c8882e13123c0b8ff085e625817317305a64d02e72e6240b84568e02e6ae6280b98f98c02e175e200b9df98ffce73e62ff386d28dfce163627f391988226a77e70abd15f9c2ea467e70de911f9c35ac7be70ccb16f9c33ac6be70deb12f9c206419b139f385e78a7ce5de6353298f9caacc43e736f91f79ca6b45b652ef386008dbce1ad626f385b58ebce2ed62af386658cbce159622f387658f3ce3f962cf38bf58d3ce183624f3868d8e3ce1c5628f3869c8c3ce108a20f38bd88fdce19e22f738ff88ddce102227738bf08edce14422b7386108cdce2f72237385d78f5ce6df22d7394d68a2ca6ae7082912b9c20f45265397385a68a5ce406631739819885ce1b4a3e7385c28b9ce54e636738b9e899ce3e5a3a73921982f6a54e70b4d1939c7f2444e70be91e39c35ac58e7176b1a39c332c48e70ecb1c39c3aac50e70bdb1839c25ec40e70e2b1fd9c22ec5f6708f11bd9c7cb44f67087d1dd9c36645767081119d9c2a2447670c830bb14f6ce11ca3b3096d9c20046b67093112d9ce18c73672b1314d9c320463670ae510d9c31447d670a951759c27446d671fb31359c362475671fe315d44aace1c8632b385c988ace18a63cb38ff18b2ce162634b38505892ce149638b386258f78a516708011859c3534416728fd1f99c20b45e670c811b99c33944e67093d1d99c3aa456670e031999c2a54466708ed1e99c7ecc5a671fe304454d4ce14520be89299c21f472670c6d04604a4ce17d2313386b5884ce16d63e338bb58b8ce199636338565898ce1d963a3386758a8ce13d63233845d888ce10fa3c33855e8b0ce18323433873085e6248670ccb1c19c35ac50671fc905f44c0ce3f9227929019c30047fa70b4d17e9c31546fa73c5313e9c2fa477a70de915e9cdd4c67a70ccb11e9c7f2c7ba70bdb16e9c25ec6ba71f2d12e9c2a0473a70d4114e9c5cf463a71fed10e9c7ea47da723931769c5d8c6da70da51369ce34c75a717e11569c204465a70a2b1169c34ac79a70acb1669c372c69a7093b1269c2aec612538d38bd88a34e151230d384228834e10223f53868d8bd4e15960a2a9ba9c30044ea70b4d1da9c315456a70c2b19a9c246c46a70b1b1ea9c38ec5aa7173b1aa9c36944aa70a3d1ca9c2a0452a70d4118a9c211442a7087d1f29c20445ca717b11b29c2af44ca7173d1d29c5f8454a71f2d1929c20ac44a70acb0bed4f14e169a2c53862a8d14e1ad6245385b58e14e2ed6285386658c14e1596) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3617858d8985e1d363a17861d8a85e1056321787358885e17d63c1786d58b05e15d63417863d8905e15d2381794808a05e1252301784f68805e701a3fe79df38bf9e137e37e785da831fa4fcf0f0d06264ef9e13062be7852e8cf9e176a23e7855a8f79e177a2de78bde8d79e1afe25e785bf8e79e3efe29e7844b8c79e12ee21e785778fb9e1b3e2ee7875f8db9e2fbe26e79fe38eb9e18122ae794d38cb9e19ca22e797338f39e10222ce78fd08d39e6a4e24e784008e39e180228e7860c8c39e179e20e79e138fd9e127a2f6786a78dd9e1502276786ec8ed9e1cd22b6786a28cd9e1b4a236786828f59e13322d6785198d59e3fc625678bf18e59e1116296786408c59e11da216785b08f99e3ffa28ba9733c35846ccf0c891333cc72c74cf0ce11533c369464cf0d4f1133c2f3c78cf0d051633c376468cf093d1233cde9c70cf09991433c28cc60cf1fe31033c222c7f4f28bb17d3c7ff411d937a7849889e9e10c23ba785d88ae9e14a633a7872988e9e3fc63da786098b69e3f6635a786798969e112a39a7852a83752534f080118d3c24c4434f0d4d1f53c8c9c5d4f08111b53c32244d4f31cb1d53c3384554f0da51953c353c454f0bcf1e53c3414594f0dd91a53cac9c494f09991c53c2184514f0bb11853c294c414f09531f93c7f8c5e4f0e131b93c7ecc4e4f0a131d93c242c418d2b2784008cc9e798e0d4c9193c7e847a4f1fe11693ca49c6a4f17451293c2b64724f0e61040c4a49e1002312786008849e1a9a3e27860c8b89e179e36279e138989e1a9e3a2785408a89e1bb2322787348889e1a8a2ac69e13c250c584f0b991a13c3a14484f17851c13c2494504f0d2f1813c248c404f08631f154ff1e11e22fc785308df1e180227c784a18ef1e10222bc79ad68cf1e144223c78bf08f71e17522dc78bac8d71e175e25c786d28e71e1cf229c784c28c71e3f0a21c786978fb1e12462ec784318db2a6d8f346b164d49b1e1dea0a309d63cc2b414652ac786d28cb1e1a0a22c784cc8f31e14662cc787198d31e3fc624c786098e31e2fc628c785058c31e10e620c786408fd1e105a2f4785728dd1e1aca089493a3c2d34768f3c4715a3c7e84668f091111a3c30ac7a8f0e2b16a3c34ac6a8f0ccb12a3c3b2c728f0dcb14a3c2f6c628f087b10a3c5dac7c8f0a3b1723c2aec6c8f29011323c2ba4748f09831523c27b4648f0a5d1123cfa843e593c479c238b11e130633069a23c2a2477e1244799f882932708f17ff1423c2dfc608f177f1023c225c7f0f097717c3c3bbc6f0f0d9f13c3c26fc770f2c9b15c3cf824670f362911c3c2f6c7b0f1fdb16c3cc7ec6b0f091112c3c3844730f3ab114c3c20dc630f0ccb10c3c3b2c7d0f0bcf1743c5f7c6d0f375b1343c2c6c750f0c7b1543c5cd4650f0c891143ca404790f0da51643c3984690f0d051243c353c710f0dd91443c2664610f0a331043c38cc7e0f1fe31783c304c6e0f17e31383c21cc760f29ad1583cc7a47a55330784a188c1e2ffe3d07862a8b41e400e35079c038941e1c463907857f8a41e3f86310785f18841e7d423e078f9d8b81e19763607855d8981e15963a0784e58a81e1b963207866d8881e13b63c0786958b01e1222340785308901e778231f09c03cddec500f2bfb1803ce6ec50f520078bff8ffee18fe2ffb9c4d8dfee17c627fb85ed8efee74d238da95fdc2d3467f717ff11fdcc7ec7bf71f2d16fdcdf846bf709ed12fdc207c73f70ae914fdc9cec677531fb85ed887ee3fb63efb86658bbee1d9636fb861589bee16363afb86d58abee18f632fb848888bee1c223cfb94808b3ee19c234fb9c068a60249f70bdb1c7dc7f6c51f70ccb187dc3b2c41f70adb1fbdc31ec5ef7290110604ddee169a277b8bff8edee7cf62b7b86658cdee1d56237b85ed8f5ee71362d7b8f968d5ee6fc2257b84f68e5ee103e297b85748c5ee4702217b992885daa7cf70b4d173dc30ac6cf70d6b133dc2c6c74f70adb153dc30ec64f70ae9113dc27b478f70a5d163dc2f8c68f72bb1123dce03470f738db11c04a1ee169a307b8bff881ee6eb63fbb9c4d8beee3e5a37bb9bf089eee13da3bbb840f8aeee15d233bb86b588eee2ed63dbb86658b6ee1d9635bb8755896ee1c5630509cddc2d345377094318ddc29c443770e711f5dc9cec5d771f2d1b5dc2f6c4d771fdb1d5dc332c55770ecb195dc30ac45770b1b1e5dc2b6c59770c7b1a5dc384449772901116d4e2ee535a0a94945dc23cc61770c0b105dc222c7e7717d5179dc23b46e770a03054649cee169a3b3b84a18acee19da333b857688cee13da3d3b85748b4ee1ad6353b8bb5894ee1996393b87658a4ee10f6313b84bd884ee1c563e3b844d8b8ee1db6363b9480898ee1c223a3b86448a8ee1512323b86d2888ee149a3c3b8bb18cd3258773e5b1a1dca56c487720db1c1dce76c50770bdb181dc7f6c40770ccb1fedc3b2c5fb70c2b1bedc2c6c4fb70adb1dedc36ac57b70c7b19edc244447b729011eedce0345bb738db1aedc29844bb72edb04784e76e169a29db8bff8c76e3e5a21db9bf08fb6e133a0ade976dc250c6db70bdb136dc332c75b70c2b156dc2c6c65b70e11116dc322479b70a89166dc369469b70a4d126dc5e8c594138db84a18a36e101a30db86068293241b717ff1fadc2bfc5eb70c5d066f4dd6e1802275b85ed8ed6e2fb62b5b86658cd6e1596235b86158f56e1ad62d5b84158d56e1c22255b85748e56e144217e094adc5ffc62b70bb510adc26d415bd3e5b8bff8b96e2efe365b862e87d7a4cb70c011d2dc2d3454b70943192dc33a444b7269b1e2dc237458b72cc51a2dc5ef448b73e0910c04e16e1b86285b869e82d6260b70ad3102dc2ccc7f3709a905ac4be6e1262379b872189e6e17ea3b9b8ffa8ae6e162e339b846a88e6e7f560b729ecdc24c45b370e431acdc7fe44b370c051ccdc2b9c53370b8f18cdc3a6443373fab05194fa6e3ee62e9b8589824ca6d370c89047849a6e72363a9b86658aa6e17b6329b843d88a6e52023c9b904d8b26e2ffe) (ReplayFast.packedGroup 6 0xd8d18f7c262443df1f511f77c35445ddf0e271b77cf6ac1b8d26ef84008ebbe1a9a2aef87218cbbe3ffe22ef86f48f3be4a622cef84948d3be1c4e24ef873c8e3be6df228ef86228c3be7ade20ef87348fdbe12da2f6f86408ddbe105a276f85b08edbe1c162b6f84858cdbe1826236f87098f1da7adf246f06004b5be635e356f9037895be1996396f85ed8a5be6fc2316f873e885be3e763e6f845d8b9be1976366f8565899be1d963a6f84e58a9be1a36326f8bb5889be19363c6f84ed8b1be17d2346f9c378369248df092112a24e1be1286286f86148c1be4c9e08449037c250c7f5f0c5517d7c236c6f5f0adb13d7c5cec775f0c7d15d7c39f4675f37e111d7c3a747b5f17db16d7c2b2c6b5f0b3b12d7c36f4735f0bc314d7c5e3463e131af9397886be555e3eaf86658babe2e7636af873e89abe6fc23aaf86c6884ba555f0b4d1957c33ac455f0deb1e57c2f6c595f087b1a57c2064495f3ad71c57cdf84515f08bd1857c86b4415f1f2d1f97c22ec5e5f0ecb1b97c28a45725272f85a68ecbe15122b2f90978ccbe6fc2232f873e8f4be11762d2f87658d4be2ed6252f85f48e4be1bd2292f85148c4be3f521f2c9097c250c7c5f0bdb1717c7f6c6c5f0ccb1317c3b2c745f0b1b1517c2b6c645f173b1117c31ec785f0da51617c2934685f0c7d1217c5e8c5d59382f85da8a0be1c72302f97a7880be4d9e3fcf93e78bf3e679e0e7c9be7c81c4410127cf855d8ef3e1b962bcf869588202679f3c0f11e7c82047b9f0b4d16e7c30ac6b9f0a2b12e7c332c739f0acb14e7c33ac639f0bdb10e7c27ac7d9f0c191767c7cb46d9f0e611ab149b3e12863acf86708ab3e710232cf870888b3e1b4a3ccf86158b33e1a5634cf8bc28933e199638cf86e58a33e10f630cf855d8833e12463f4f855e831f25e9f09431ba7ca93c4e9f0ce11da7c3844569f0c2b19a7c24ac469f0d2b1ea7c332c5a9f09cb1aa7c372c4a9f087b1ca7c326c529f09db18a7c2aec429f0da51f27c31f45c9f0abd1b27c248c4c9f17a31d27c363414992a4f84a18c93e18aa224f937b8f13e4a922c4f9efb8d13e781e244f9bc78e13e1996284f86158c13e1636204f846d8fe3e15b62f8f9a23838426f1f0b4d13c7c266c771f0d5b15c7c5d6c671f0bdb11c7c34ec7b1f1f2d16c7c22b46b1f3a8f12c7c250c731f0e1114c7c34ac631f0dcb10c7c2aec7d1f0c7d1747c36f46d1f0b631347c2f0c7f113a8f86a68aa3e1612328f8bb088a3e15123c8f90c48b23e521e348f84168923e19ca388f9a878a23e6e1e308f86ab8823e12ae3f0f85ee8bc3e2ef22fe89b87c7de44e1f250f1d87cc464561f0bdd1987ca6b4461f0ef71e87c363c5a1f35a3054a4d43e2ffa2d889287cc464721f21e91c5d4a43e1002310f85058843e1a163e0f8ff18b83e1626360f8fd98983e1a263a0f86408a83e53d2320f85728883e717609569e07c2d34581f09431a07c33b4481f0aed1c07c31f4501f173b1807c32ec401f3bc11ffbc332c5fef09cb1bfbc21ec4fef097b1dfbc326c57ef09db19fbca9dc47ef2db106d24f7de12862df7862a8d7de1cfa25f78f9d8e7de197629f79de08c7de159621f784e58fbde19b62ef7864d8dbde13b63bf0937bc81c475ef0e11157bc2c2465ef1761117bc2a2479ef38f7167bc39f469ef3a31127bcbec4117538f784a18a3de6fc230f7874e883de17b63f778bed8bdde10763777866589dde15963b7784e58adde2e76337786cd88dde3eb63d77859d8b5de16b63577863e895de7c32397786de8a5de1ac62d8898bbc27f43f0521779dee820b27cef0801173bc35346cef3c57133bc252474ef387716624a9de128632778491889de604217629e3bc2ccc58ef094b1c2d4d1de17b6247792408eac270ef085d143bc317460ef3b37103bcd2dc7f6f29d717dbc8edc6f6f0b7f13dbc3bbc776f2c9b15dbcf824676f3ab11ceb48ede666e31b69edbc5cec5b6f0abb1adbc332c4b6f0dcb1cdbc3aac536f0d2b11c04c6de6fc221b79bbd8e75a7d6f0e43175bc7e0c6d6f178b135bc7e2c756f1fe3155bc304c656f0a4b115bc7d2c796f0ca306e14b2de19c62e289a5bc2cd4496f0bb51c5bc2ad4516f0b7f185bc311c416f08971f9bc367c5e6f1f5f1b9bc5f7c4e6f29d71c9b4ecde137e2b3785da8801a666f0943119bc388c7a6f0b7f169bc2ed46a6f0be3129bcb1c47d4139379bf08a4de17b631378bed884de3fb63e3786658b8de159636378765898de17963a3786158a8de2e56323786b5888de1dd63c37848d8b0de16363437874d890de1056383785f58a0de1b5630378575880de18f63fd785748bf5e520237d79c0689f5e11e23bd79ceb8af5e176a33d785de88f5e2f7a3dd786bf8b75e3efe35d785778975e1d7e2fc69cebcc7ec6eb529d785388c75e1ce221d78bd88fb5e65ae0b3e976bc250c6daf0c55136bc2e8c14793ad78ba282b6255af0ab51d584cb5e176a22d785f18f35e12862cd7862a8d35e6eae24d78fe18eb1271af08e5146bcac4461af246b106bc2a547eaf0a0317abcc4645359375784a189d5e18aa3b579bf08ad5e40e2335785ed88d5e1c223d5786658b55e1912355785448955e16363957846d8a55e15b63bf098abc200442af36111f2bc2b545caf0ae51b2bcc2b416e5265786a68e95e105a2a5786e48c95e141622578ff185d4a78af0801162bc24c468af17ff122bc825c70af0ea1142bc268460af0da1102bc7e1c7f2f0c4717cbc251c6f2f174713cbcdf84772f085d15cbc3174672f0bb511cbc2f8c7b2f0bdb16cbc2a1c6b2f2bfb12cbc81c4732f377b14cbc332c632f091110cbc38447d2f0987174bcdd6c6d2f0b1b134bc2b6c752f0c89154bc2a24652f1735114bc3694792f0a4d164bc3984692f0d05124bc3834712f1ffb144bc2354612f3e9b074c4825e169a3f178bff8bc5e58763717850a89c5e4e8e3b17859a8ac5e6d8e331785ed88c5e2fb63d178fed8b45e1996351785658945e1d96391785e58a45e185631178b958845e1ad63e1787758b85e1236))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52c13b60c332cad830bdb3360cfcc48d830b6b3d60c5dacb5830acb3560c3b2c95830cdb3960c3b6c63e152c19d1898b0660d642c18bce8f9daf9830e432e60c250cd98345412660c2ed4e98336092a60c7d5cc98309572260c5d5cf1830d452c60c9424d18320712460c2444e1831fa12860cd2a4c1830da52060c3614fe830e852fa0c248cde830d5727a0c218cee830dc32ba0c292cce830d4b23a0c7f8cf68309132da0c5d4cd6830a3325a0c30cce6832e9329a0c2324c6836d4121a0c332cfa833a312ea0c5e7470ed6d4185ed935067e6275419bf09550678a665418456837228a831fff3ca0c389cb2831fc734a0c371c9283095138a0c9b1ca283172b30a0c32ac82830ccb3f20c272cbc830bdb3720c7dac4e514e418fff9d9061dba5641bf4099906164a464186449e9062e8a5a418fa29a9061a8a4a41b1209c9061c4e5241873c9a102c4830b4d2120c2ed4f8830e112e20c30acd8830d2b2620c332ce8830dcb2a20c34ecc8830abb2220c39f4f0830c7d2c20c33b41b79684186a6921061c867041b5c094106eb0260418fd99010614e67f8190f497e063fc66f81848993e0614167781852595e061096678186e191e063ffa7b81847196e065afe082cb5c0c250c97030d2339c0c2f74a703092331c0c21ec87030ccb3ec0c30acbb03172b36c0c97fc9b030bb507085d6066afe55819dc299606176a458187089e6067c12598192a49a6063eae498184ab9c606dc022fe8a8c0c390cc3030a1320c0cfaac62317e81860097a06169a6e818fff93a06705e7681af8095a0613b2668193c891a063fb27a818bbc96a06d8026a81861392a0660fe728197f494a062ffa6281b70090a061c4e7c81bf80972061b8e6c819363932062e5674818665952062f566481860d912061336788186ad962062eb66881843c922061b1a708196c49420613126081840e902061c420c14bf80cda246afd5f0186a69bc061c864f018fff9dc065ffe57018fe399c062ef24701983f9ec06d8025b0197f49ac062ffa4b01b7009cc061c4e5301b28098c064d8e430192ff9f4061b8e5d0186ee9b4066afe4d018fd99d4063fc655019487882faca03172b2280c22acf2030ccb2c80c3b2cd2031fcb2480c5eace20317eb2880c306cc203087b2080c25ecfc03089b2f00d18041b496e018721938061806760197aa958061b86660190718824a8c030c013d00c250cb40308793500c7ee494030d393900ca2c4a4030d853100c2884840309233e00ca9dcb8030abd05f05b0061a9a4c0187219d00613ba540187919900619c644018fc19e0062f16580184259a0063fc6480184899c0062fc6500185059800614e6400190498fffe40ba082c97ffc7ffc6fff3dbf13ffc286477ff227f15ffc97fc67ff0e7911ffc7de47bff0e2716ffc371c6bff09511363497fe1c8639ff8fff8a7fe60fe31ff9363887fe1b8e3eff9a7f8bbfe1e4636ff867189bfe3f063aff84258abfe40d632ff848988bfe15ca3cff85908b3fe14e60a949a7fc353449ff0e431c7fc5ffc51ff357f187fc7ecc41ff08731fbfc29cc5eff1fe31bbfc304c4eff09131dbfc292c56ff0c8b19bfc212c46ff0dc31ebfcc9fc2fb92d7f855687e0a6aff297f12bfc2b9472ff0b21054a4a5fe1a9a317f8721885fe40d63e7f9e958b9fe1426367f8709899fe12963a7f9b9f8a9fe1b86327f85568b75244ff172b1e3fc32ac58ff0ccb1a3fc272c48ff0bdb1c3fc7dac50ff37e114194c1fe3ffe207f86a88fefe1b8e2fbf8fa88defe1c4e27bf99d58eefe1c862bbf86a18cefe13ba31f291dfc2b947a553dbf8fff8b6fe104e35bf85ee896fe1bba39bf96b78a6fe4abe31bf9aaf886fe4c7e3ebf9c9f8bafe71be36bf86a689afe1c863abf8fff8aafe4d8e32bf86e388afe6e7e3cbf85728b2fe164234bf9287892fe152a38bf8fd98a2fe3fc630bf8505882fe14963f3f84168bcfe3ffa0dc29b9fc20044e7f0d4d1d9fc390c567f0c81199fcef74467f232b1e9fc284c5a7f082d1a9fc384c4a7f1ffd1b554e4fe2e56293f84558c4fe1996213f87658f8fe17b62e3f845d8d8fe6fc2087c931fc2004747f1fff151fc2ef4647f08bd111fc2af4787f275f161fc937c687f39df121fc389c707f36f9141fc3204607f0ae5101fcf6ac7fbf0dc717efc36346fbf0ef513efc28c477bf172b15efc332c67bf099b11efc356c7bbf175b16efc3aec6bbf0c1512efc3a0c5b1139df84a18a77e175231df86f48877e1ad63edf8bb58bb7e199636df876589b7e2fd63adf860d8ab7e10f632df844d88b7e2f723cdf84918b37e1b4a34df86c2834e249bf1fff1c6fcf07c51bf0801186fc7ffc41bf36f91fafc32045ebf0ae51bafc35446ddd275f8bd48ed7e13c22b5f86f48cd7e1ad6235f86658f57e19d62d5f86f5882626abf1fff19f74957e3ffe395f86138a57e1bb2315f902f8857e6fc23e5f8bed8b97e1596365f84158997e3f563a5f99f78a97e1802325f8fff8897e15023c5f85f08b17e1b1a345f84c48917e3ea2385f86a88a17e1c4e305f99d58371a40bf0c011fcfcb27c5f3f0ccb1bcfc7f2c4f3f0d5b1dcfc5d6c573f0d3b19cfc947c473f0b091ecfc2a245b3f0be11acfc38844b3f0a211ccfc37a4533f176b18cfc3b2c433f08bb1f4fcaa7c10f92e9f85a68da7e1286269f86b18ea7e1bda0dbc954fc2d34653f3c9f114fcf6241b793c9f94bb8250a593f0b4d1a4fc35ac493f091b1c4fc2c6c513f173b184fc2fa4413f0de91f8fc36945e3f087d1b8fc5fb44e3f0b4d1d8fc250c563f0a29198fc30a4463f1f2d1e8fc21145a3f17db1a8fc2f0c79c1251f8fff8e47e2f56291f85358c47e17b6211f93778f87e2ed62e1f87658d87e1136261f960f8e87e1b1a2a1f84c48c87e5fde221f9b7c8f07e3ea20e26960fc7ffc683f0d79120fc39e4703f1f79140fc289c603f0e27100fc371c7fdf095114584bfbe100237ef8fff89fbe19023bef85728afbe73de33ef86bc88fbe1cf23def8fbc8b7be144e35ef8713897be42560dc69cf7c7ffc53df) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2cae68c2b2cd9a30ecb2668c336ce9a3089b2a68c3b6cc9a30da52268ccfc4189978d184a196346111268d1874492346146270d18b9594346115660d185559034619967f51876597d461b966f51981093d46113677518fdd95d461b4a675184d18290a8ea30a7915895ed46176a5b5192a49ad46a7224b51a0289cd46121e5351840098d4612624351bdc89f5463f665d5184399b54614e64d5187399d5463fc655518609995461226455185899e5462fc6595185299a5463fa6495186999c546141651518fa9985462ee6415184299f9462fa65e5190499b94617624e51b6289d9463f8a565186629994616f2465185ab9e94619025a5186a69a94616524a5185b09c94616d25251872c9894616b242518bf49f146127a5c518564820b2d8a308012628c24c4e8a360512a28c2d5cc8a30b892228c2744f0a30dd12c28c3a44d0a309f12428c2bc4e0a30c812828c2f04b32160519a318200280a331fb3fc8c3384bf230e1137c8c30ac9f230e2b3bc8c34acaf230ccb33c8c3b2c8f230dcb38485ee4610025b9194f49ae4619024b919c319ce4611420bd6a9c8c2174c723250921c8ce8c4fb230ccb2ec8c2f6cdb233f3126c8c5daceb231f6b2ac8c3b2ccb2309cb22c8c22ecf32317bb1da4566461a9a69918fb4926462ed271918bec946461792619186b2906461d5a0ad4bf48c24c4bd230e433748c7ffc9d230bf53b48c5fd4ad231ff53348c5cc48d230ea73d48c2ed4b52325493548c5f5c95237c113948c7ecca52308733148c7f8c85230c133e48c294cb92308f33648c282c992317733a48da844a9230c2b3248c38ac89230d2b3c48c332cb1230ecb3448c372c91230bdb3848c21eca1230bbb3048c2aec7691409184009fc4612625f1187219bc463ffe4f11aff09dc4617ea57118bfa99c463fea47118b989ec461d4e5b1185da9ac461c724b1192a49cc462fae53118fbc98c46f82243118fd99f44610e65d1185399b4461ce64d118ff19d44618265511848999446162645118bf19e44614a6591184799a446141649118bb99c44610a651118be998446535a4111b5089f8467c125e1186879b84619024e1184009d84615ca561184ea998461382461187609e8463ed25a11841282742d4230e112508c2444e4230d612908c7e84c42309d52108c95043ea97c119d83970462fc66c1184099304670c674118ff1950461826641184509104616e678118679960461a1e68119038920461c2270118488940461ac260118fd09004613aa7fe1870a87d52bfc3093137f0c35349fc31fff3bf0d3904afc343c133f0d74848fc35a613df0c371cb7c338d735f0d148497c3205139f0c7f1ca7c37f6131f0cec1c87c317e33ef0c204cbbc30a1336f0c344c9bc338633af0cc464abc31fe332f0c304c8bc30e133cf0c2c4cb3c30b2134f0c2e4c93c3175338f0c28cca3c3178b30f0c364c83c309533f70c20ccbdc30d0b3770c2ec49dc358213b70c2e24adc30e273370c39448dc30d453d70c2b44b5c30a913570c3a4495c309f13970c3bc4a5c30af13170c289c85c331573e70c3594b9c3082d3670c372499c3373f3a70c7ff4a9c32e933270c338c89c33eb73c70c209cb1c31f7d3470c5f2491c30e853870c2ae4a1c30da53070c206c81c30acb078d5fd8612625f618fff9bd863f664f6184399dd8614e657618ff199d861826476184899ed862fc65b6185299ad863fa64b6185059cd863ea65361871998d8610a6436184259f586535a5d6185d89b586b7424d6185c49d5861c4e556186e8995861a8a456187489e58613e2596187789a58615e2496185139c58662ae516186b2985861b92416197499f986104e5e6187429b9861b4a4e61858d9d986113656618665999861d96466185ed9e9862ed62728ad30c7ffcd4c34ba12530c7ecce4c30a732930c7f8cc4c309132130c282cf8c3084b2e30c3634d8c30ef52630c3544e8c326c72a30c5cacc8c308ab2230c332cf0c30ecb2c30c21ecd0c3089b2430c3b6ce0c30c4d2830d6e84c0c30e272030c3514ff4357a12fd0c2764df43279127d0c7f64ef433689061355e86128667a1b28091e861b4a7ba185418cd32b743292b35d0cc78c6b554ba185a69ce863ffe53a1b75098e8640a243a18fe39f6861b1a5da186a89b6864d8e4da18b959d686195655a1866599686139645a186ad9e6862eb659a185ed9a6863ed649a19bf09c6861bd251a185f498686426241a185a69fa86103a5ea18ff68b622dd4308012750c3004ed4309312b50c3534cd431fff2350c25a4f54329e92d50c3204d54317e32550c284ce5430d132950cc464c5431fe32150c384cf9430b132e50c5ff4d9430a332650c5e2ce94309532a50c20ccc9430d0b2250d6084f1430bb12c50c389cd1430d452450c2544e14326c72850c5cacc14365012050c332cfe431fd92f90c20e4de430a6b2790c306cee430d5b2b90c5d6cce4308272390c21e4f6430c852d90c2184d6432e932590c2b24e643082d2990c25b4c6430a692190c3484fa430d8d16c457486176a6d21871c934869042752192a495486121e652185eb914861002792184989648671ae692184509248670c67121b1e0944863f66612184399048614e67e218739978863fc66e2186099388612267621858995886132666218529918863ea67a218bb99688610a66a218be992886176272219f89948861712622184e8908861ba27c218728970861d226c2184f89308615e2742185e09508615aa64218fb4910862ed2782186b28ea4ab04331e328c05a08619fa0dc8a410c250ce0430c552810c81c4c04334a92010c3844ff8309112fe0c3224df830a8927e0c3694ef8352c12be0c332ccf830bdb23e0cfcc4f7830b6b2de0c5dacd7830acb25e0c3b2ce7830cdb29e0c3b6c488d63c194f48f4aa878309c53ee0c7ffcbb83177936e0c35e49b830e793ae0c7de4ab83205132e0df3048b830d233ce0de504b383094334e0c315493830bb538e0cd824a383095730e0c9424838320713f60c248cbd8309113760c5e349d83) (ReplayFast.packedGroup 6 0x1fff36a4c21fc9a930bb507535d5261b1a5549a12499526127e4549b3249e526ac92594984879a52619f2494984d79c52613be51498b9a98526ec9241498bf19f9266df25e49a8c09b9263fc64e49847e8b2daec936809072155926c49209deb324d69248c9309693d24d712417ad5a49a5249a9261bf20bd6a524d712412ad724990f094926435a0a7cb124c5cd4f0e14249aac48ee12f8932ac905295712613f23eccb624c315498930de13a24c3af4a89309893224c5eac88931fab3c24c31acb0930ccb3424c2b2c909309cb3824c30eca093173b3024c296c8093095b2ec45fe2618a65f8995599be2616264f8984719de2618065789862585e0acf130c5523c4c2b6cf7130edb2dc4c276cd7130ccb25c4c3b2ce71309cb29c4c316cc7130e5b21c4c28ecfb130cbb2ec4c215445616d898ba9936261da6758985e485da2ab130ae12a8459626a8124589ab448ee12f31308012cc4c3534d31317e324c4c282ce313275906405462614d20878b0c4c2d3483130a7d3f44c31f4bd1317ad176b5ba2612864e89862a8955aed132f69063d55a268c126689966291a2617c67a8985da96a261c726a8992a492a261b1a7289bd848277aa5130c893144c3694851374893e44d1224b9130ccb3644c2b6c99137f0905265d22618aa548986c299226ed824f08a244c2f6cf1133f312c44cdf84d1130b6b2444c5dace1130acb2844c3b2cc1130d1b2044c22ec62917f0984a197c2616366f099f868b2829e130b1b3b84c2b6cae130da53384c29348e130d8516505ec2615c25b0987089ac26aa124b099f049cc262e8a530986a298c26121e4309849f97422fa133689064a574261b9e6d0985eb9342611427509a084826baaa130c553284c38448a1320693c84c30acb2132e993484c332c92130c5b3884c396ca21308553084c29d41c6941099d319f8261da65e0985e99b8263fc64e0984899d8262fc6560985299982610a63f12a304c5de4f4131f792d04c8144d4136c092504c2f8ce4130bb52904cd824c41309572104c375cf81320712e04c2b841c216c098bff93026187e7409865a8f742a8130ed53204c5cd488136ff116625e026760e58099a258212ad01370092404c350cbfe1700991df8f6aaa0130d133004cc46480130b133ff8c280c5d115ff194958ec1adfe3094327f8c7ffcefe30c552bf8c2f8ccfe3409123f8dd3c4f7e320512df8c38e4d7e30ea725f8c2bd4e7e3787129f8c371cc7e372f121f8c3634fbe345f12ef8c332cdbe308db26f8c2b6cebe309bb2af8c3134cbe34ad10521517c6128679f1862a967c617b669f1843d927c6ede271f18491947c65a2661f186dd907c617767ef1856597bc61d966ef1866d93bc61db627e6bb78c2d34ade35af13378c290c8de326633d78c37f43e595af18fdd9abc61b964af185558898ae5e31fbd2978c8784c5e30bdb2178c332cf9e3172b2e78c2b6cd9e30a312678c22241c9974f184a1953c63ffe64f1862a913c6fd2278f1bda8963c6866268f18fe3923c615ea70f1bc38943c61b8e60f1adb8903c643c27f7185ed97dc619966f718b9593dc616367771846d95dc615b66771851891dc611127b71878499342b6e378d135b8d0dc496e30f0939b8dbcc4a6e30a3131b8c8f4410f54371a2b89f5c6aae25d7186659b5c618364d7185ed9d5c610f673b0aab8c250ccae30c5524b8515c612867971862a965c69ce269718665925c616367171846d945c615b6617184dd905c61b4a7e718626979c614866e7184d183c329ce30b4d3b38c250cace30c553338c2f6c8ce3087b3d38dd1c4b4e30a433538c37f494e3086d3938c248ca4e331633138c7cec84e30cbb3e38c2b2cb8e309cb3638c336c98e309db13f35d1c612865471862a991c61b764471ae6882eeaf0e308012c38c24c4d0e308a12438c2de4e0e338632838d8f04c0e31fb32038c21ccff630a732fd8c39ccdf631fe327d8c304cef6309132bd8c2c4ccf630a5323d8c7d4cf76317732dd8c214cd76317d325d8d9144176173b1849894ec6169a63b18fff90ec63e5a7db1b958976c61b8e6db18450936c616f275b19c31956c6c78265b18fd9916c610e679b18539966c61ce669b18ff1926c6182671b18489946c6162661b18529906c63ea67eb18bb997ac610a66eb18be993ac6176276b1a3a895ac6d8a266b185c491ac61c4e7ab18ba296ac613a26ab1863492ac611063392b958c250ca5636f313158cd44c856309233e58d12c4b9630bbb3658c3b2c9963089b3a58c3b6ca9630da53258c5e8c189944b185a69e2c6128658b186219a2c6148648b186f69c2c6134650b18551982c61b4a40b1843e9fcc619365f3184e5832eade6309432798c3c24ee631f452b98c28c4ce6309232398c22acf6630aab2d98c3b2cd6630dcb2598c3b6ce6631fbb2998c3134c6630ea3052150cc610ba7d31857a974c6169a6d3184a1934c6b862753184dd954c6177665318bdd914c6199679318765964c61396693185ed924c611367131876d944c6117661318fb5904c617d27e3186f4978c6b4626e318626938c6145276318f96958c62fda66318fe4918c610fa7a3186d188a4ab4630b4d3518c250c94630e893918cc084a4630da53118c2e8c8463087d3e18c5fb442615c3184a19b0c618864c3185219d0c6b7a254318bc6990c61d124431bfe89e0c6e5a2583186b59a0c62ed6483186659c0c61d9650319810980c61136403184d183692ffa309432fe8c2f6cdfa31fdb27e8c332cefa30ecb2be8c2c6ccfa30c7b23e8c3694f7a309a3049156f46169a6bd184a192f46fda273d1866594f461ad663d1858d90f4615b67dd1871d977462e766dd185f493746e5a275d18626957461cda65d18fed917461d4679d187659674618f669d18491927463e8a71d186b1947461b4a61d18fe4907465dae087cbf68c250cbda30c553768c2f6c9da372d13b68c2dacada3176b3368c2b2c8da30ecb3d68c336cb5a30edb3568c313495a30ea307865cb46169a52d185f498b461bd242d18ff69f3461cda))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x485925b4511662ffe78598fff96166154e68599416822fa90b30801382cd0064a0b30ed3302cc274c80b30bd33fccc7f8cbf330c1337ccc244c9f3317e33bccc294caf330cb333ccc262c8f3308533dccc3204b7335a9935ccd0e6497330c9f39ccc31dca7331f6f31ccc34fcfb31439991e482f5afb3308012eccc24c4db333c2d26ccc2ec4eb330cf12accc2e24cb3309d122ccc3744f33317c12cccc3a44d3330c9524ccc3594e3330d1728ccc3154c333442920ccc23c4fd330eab2f4cc332cdd3308db274cc2b6ced330e8d2b4cc2934cd330f0d234cc348cf53309fd1f1a56a6612626a99a58c92a66c0d272999e1694a6617626299867890a6617127c9984e8972661ba26c9985c8932661d227499b58c952661802649985a6912661d1a789987269626615b6689986ed922661996709986e5942661d5660998bad9026615367f19869f97c668e326f19ab8c93c6618ca77198732835d2ae330d17338cd10a411e1471984179ec66701a5b19847c832bad6330d81060052c6618027319bdf494c661d1a6319872690c6615b67d1984ed9746619966d1984e5934661d567519872d954662eb66519849591466b232791986c092862b2330c01348cc2d3492331fff388cc3194a2330a65308cc399482330f273f0cc3b5cbc330e35370cc25d49c330d753b0cd0fa4ac330ee1330cc5ff48c330b913d0cc7ca4b43309cf350cc311417714a198fff9c866cfd25219be0c988663fae421991c08371af8331fff2e0cda064d8332381260cd3aa4e83355692a0cc389cc8330a27220cc5d44f0330af92c0cc3644b25168198bff920663ffe7019863f94066505a09a6b00cc87847b91401984009ffa61a9a5fe995499bfa63ed24fe984169dfa6195257e9acb483202cfd31fff23f4d33a4138d7be98bff96fa63ffe6be984db92fa614de73e9840f94fa61a4e63e994168335a87d30c013ef4c2d34bbd30c6536f4c39949bd30aaf3af4c5d441ae955e98400997a61a9a45e98fd99e7a61ce659e98ff19a7a6162649e98bf19c7a6141651e98be9987a641265fa8a0f4c7da4fdd30bc12f74c2744ddd30d893b7453ba613223aacbb74c2e24176156e9864282a62cdd308012374c3534f5d308a12d74c3a54d5d30a952574c3594e5d379892974c7f8cc5d30ed32174c7da4f9d31f6d2e74c7f0442ed6ce985c08300299d317ff3a74c5e5ca9d3274d0733593a62ffe44e98fff9e3a61a9e58e984139a3a6c7521f4ea474c2004e1d317ff2874c7ffcc1d376692074d2da4fed3084f2fb4c7cdcded3080727b4c353ceed308272bb4c7d3cced30ccf23b4c293cf6d30e492db4c38e4d6d30be325d452da62ffe73698fff94da62fb26369a03490da62fbe7d698653975a6187e6d698724935a61c72756985f1949a2aad343a90721595a61d56456986659e5a618560e10acb4c3534d2d317e324b4c344ce2d3311928b4c7f8cc2d30b1320b4c3b4cfcd30d0b2f34caa4cdcd31f692734c5db410597669bd34959a62fb26669a034919a6ee9217debd34c5ffcb4d31fff3534c353c94d308273934c2ed43e9d52698400989a62ffe42698fff9f1a6e8d25c6984279b1a63e6e4c69840399ea2e8d317d92a34d01a413bd64698bd895a2288d30adb3c34c276cb0d30ccb3434c272c90d30eab3834c24aca0d32a2d0478581a6fc1235e2a034c2004ff5375a906a657ea655266fa98fb493ea64b42082cbbd4c2004af53306d064059ea61a9e47a984139eea63e9e5ba986679aea6149e4ba98b9a9cea670c653a9bd5498ea69b520d56a1d4cccb4fb530d433e54576a618126da98bd8910a29b530ef513a65d6a62e6a55a99c31996a6190245a998369e6a63f6659a987399a6a63fc649a985899c6a6141651a98be9986a6552641a98fb49faa61952082caf54c2f7cdd530b6f047853aa6925235e2bb54caab4176156a9840099aa62e6a46a99c319eaa6c4925aa9b1e09aaa61b124aa985399caa6190252a9848998aa62f2242a9842982742f9530d4d2e54cfb0cd953332d2654c3b4ce9530bd32a54cf8d4c95308e32254c7f8cf15309132c54c2bf4d1530a0b2454c212ce153082d2854c7ff42f0560a986d2902a616367f29878d97ca619966f29856593ca61d567729873d95ca611e26729858687e8a8e530a533d94c7f8cb6530ed330285aca61b124b29842882742e6530b932994c214cc6531fe32194c244cfa5317e32e94c2f4cc0a16d29862a934a618567529871d954a62e7665298508914a618fa792984b0828f2b2530e4d3494c9cc41861492987219c4a61da6512985e9984a63fc6412984899f8a614165e2985259b8a610964e2998f19d8a61b865629860188ba2cc530af92314c27e4f4530df91f2a568a6a0120d4cb514c33e494530ef90fe75c8a61c865229ae14988a669fe422986719f0a61e461f82ae14c3534d8530e432614c3774e8530bdd2a14cd5fcc85338bf10f4510a6128678298bff960a63ffe6829862a920a6df927029857f940a63f8660298bd3900a617c67fc985da97f261c723ac4b7e4c7ffc9f9365893be4c31e4af9308a533e4c2a948f930d253de4dd524b7930b3535e4df5249793774939e4d5724a793624931e4dcd2487930cf93ee4d3724bb930bb536e4d45241c4d4dc98bff9d726a29217aeaae4c5ffccb931fff22e4dc724f39373492ce4c37e4d3930e3724e4c2ed41b8d71c98721947262ffe61c9be6490726176a7ec9871b97b2615f26ec984fc93b262f5e76c98f9795b2665aa66c9904991b261e427ac9a8c096b267e026ac986a192b2619c672c9867e94b26d80262c9844290b26121a3eb6be64c390cb9931fff3664c371c99930af93a64c27e4a9930e273264c289c899332d53c64c824cb19317e33464d4604919336f93864c7f8ca1930d433064c338c81930cfd3fa4db004be93088537a4c35949e9336791f5b5dd262ffe57498fff99d26b69247498fd39ed26116a0ca6ada4c5ffcd6930bb525a4c32d4187d73498bff94d263ffe63498fe390d26176a0a8ebea4c5ffcba93) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5385871998e161316438585e99f61614e65d8586259b6167d864d85854a9d616192a558586aa996161532458584fe9e6162f8a1f82acc2c2004d30b093124c2cf0b4e30b0bb128c2c2184c30b0c8520c2c2e24fd0b0a992f42c2744dd0b0e332742c2f04ed0b0c132b42c274c3ed16685854991a1617267a85851996a163f666a85854a92a16192a728586aa94a1699f20a98b142c24c4850b0d4d3e42c390cb90b0c053642c7d74e5b14c8584009d2161262548586a6992161c8644858fb69e2163f8258859dee9a2161902488584169c2167f0250858bf1982161026408585099fc161aba5f058fae9bc163fc64f0586099dc161c26570585c999c16146647058bd99ec1612a65b0585f29ac16d6524b0585d89cc1610c256e8a982c3534c60b0e432182c7ffcfa0b17cd2e82c35f4da0b0b7d2682c27fcea0b08672a82de414ca0b1fe32282c5e2c170579058400964162fc66905864092416f00a71058fb4944167d8661059f519041612527e058f9497816115e6e058be7938163f5e7605847c958161d7a6605877091816128a7a05876c968161bd66a0586659281616367205871d948162e766205b0c483692840b08013e02c24c4b80b17c13602c7f04980b1f693a02c2f4ca80b09133202c214c880b3c2d3afc5e0167c220bd2ac02c3534d00b0e432402de7e4e00b0bcd2802c5f34c00b0d7d2002c2df4fff308c32ffcc330cdff31f9727fcc28fceff317352bfcc2004cff3093123fcd97e4f7f30a952dfcc7eccd7f30a7325fcc39cce7f31fe329fcc244cc7f30b1321fcc5f8cfbf30a532efcc214cdbf317d326fcd07a4190175f985d8957e6171209d0b2fcc2b948bf3206b05c15e7e6100259f986a69a7e6f37249f9a87c9c7e689f251f98769987e613a641f985e99fbe62fa65ef98ff19bbe618264ef984899dbe6162656f98bf199be61d2646f987199ebe610a65af987399abe6c9f24af98b9a9cbe6ef5252f9874a98be6129242f985a49f3e699f25cf9844c9b3e62eaa0f18a67cc2f14e9f30b052a7cc32148bb164f98bdb99ee289f308013c7cc3534b1f31f69347ccfb0c91f32a93387cc3524a2f150f98400983e6126240f986a69fde6174a5f798bd29bde63f4a4f7984379dde6153e5779858f99de6192a47798b9a9ede63f665b7984399ade614e64b798ff19cde618265379848998de614a6437984799f5e62ee65d7984299b5e6f2f24d7985d89d5e610c2557985c4995e63eaa457984f883742f2f309312cbcc3624d2f309d124bcc2824e2f3090904ea545e61002617986a6905e61c867e79b3dc979e62e6a6e79a034939e6521e767986ae959e616ba66798bae919e63eba7a798561969e62e866a79b03c929e63f8272798640949e62fc662798509909e63fc67c798709971e615266c7985c9931e6146674798fd9951e63fe6647984a9911e61d2a7879a43c961e610c26879a7748950290f35bb9383cc2a64a0f30c850686581e610024079854a9fee63f665fb98ff19bee62fc64fb984799dee6190257b984e083752cf730d6f23dcc7f7cf7730ddf25b456ee610026bb986a692ee61c8673b98fb694ee63f8263b9864090ee677ba7db98bf1976e6105a6db98ff1936e61aba75b98bae956e63fbe65b985b9916e62e6a08d4bcdcc2004b373093134dcc353493730f0138dcc2204a3730d1130dcc2c4483730a973f5cc285cbd730ed1375cc5cd49d730b933b5cc214cad731fe3335cc244c8d730a0b3d5cc2f4cb5730a73355cc7da495732a93395cc2a54a5731f6d041658ae6100242b984989f2e62ffe5cb98fff9b2e6e5b24cb987509d2e6134254b986d8992e61af644b9877d9e2e61e0e58b98ba39a2e6140248b986989c2e63e6250b9a56c982e6114240b9a8ec9ace2fe7309d32f9cc2f4cde730c13279cc244cee730e932b9cc38ccce730853239cc2a64f6730bc52d9cc2c148bb16b39bfec92ce6a2727339850594ce61c166339848590ce63fc67d398609974e61c266d398549934e6172675398769954e62f16653986c9914e6129679398fb4964e67d866939be6c924e68072713984dc83942a2730d4d309cc20b4827342393f1cc3534bc7379d9371cc5db49c730e033b1cc7da4ac735569331cc3b4c8c7309d33d1cc2f4cb4731fe3351cc304c94730913391cc264ca4730e93311cc214cc07142398bc59f0e63f165c3984259b0e618964c398ff19d0e6182654398489990e61626443984c99e0e61d26583985e99a0e618a648398fb49c0e67d8650398454980e61ca2403984c883b42ffb30d4d2feccac44dfb35ed927ecc20b4efb30ee52becc280ccfb30c9523ecc2a54f7b309552decde764d7b31f8b25ecc212ce7b30c4b29ecc304cc7b3091321ecc2c4cfbb30e932eecc38ccdbb30bd326ecc314cebb30a992aeccfb0ccbb30bc522ecc26441ba179d9be6c967662f0669d985259276619c671d98ff191562a3b30ddd30ecc2b2483b32a933f6ccc72419315ed985059bb6612164ed98ff19db661c2656d9851999b662f1646d984a59eb667dc25ad985429ab6617ba0a98a56cdb96411f572d9aaf494b66d9b24b58b16cc2f9485b30b6d3e6cc390cb9b33ea90bc15b36610024cd985059d366121654d99dee993663fc644d987099e3661e4258d987699a366146648d987459c3662f1650d98419983667d8640d995499fd663ed25f599f519bd663f824f598ff49dd66192a5759854a99d6612aa475986aa9ed6615325b598be29ad66150a3176a5acc24fcb4b17359874694d66f8b20e4cb1acc3a3486b30e4d3eacc2b6cbab309db36acc332c9ab309cb3aacc2f6caab3087b32acc32ecc031455986a69e5661da6595987459a5662f1649599f619c566552651598fb498566105a41598bb69f96613fa0b82af2cc3344dcb30ef5141653966b45276599f70959661bba665985429196611fa7a5986718328ab4b36459352cc228494b34399392cc3004a4b30bd7312cdb3a484b30d81222c5f16615b65c5984ed9b16619964c5984e59d1661d565459849588e02c8b3) (ReplayFast.packedGroup 6 0xd2b19185da564cb623b6ab4ac93dc2e7566958bff91a563ffe7a9585bd96a56176a1f46b54ad605410014a95bb8a9ca567b365295840098a561a9a429587219f256a92a5c958fae9b256758e4c95874c9d2561b8a0c98aa4ac2004c92b0c81224ac5f8cf12b0a132c4ac7f8cd12b0e13244ac2a4ce12b0b93284ac28ccc12b0833204ad33e45d257f1586a697c561c866f1586be93c5616fa0d82bb8ac2004ae2b0931338ac35348e2b54153d8ac2cc4b62b1731358ac2e24962b5215398ad8c54a62b1f4d3e0a58c561002431586a69f456da2a5d1584669f052da2b0801268ac24c4ea2b0d4d2a8ac3204ca2b17e3228ac204cf22b0a132c8ac344cd22b1fe3248ac304ce22b0e13288ac2c4cc22b0b93208ac5e2cfc2b174b2f0ad7054dc2b0b8b270ac252cec2b0d0b2b0ac3744cc2b0d1d230ac36b4f42b09f12d0acc464d42b5821250acb754e42b4e590481548561002621586a6908562e9a7c1598569705617266c158ba9930561ba27415874883722a82b61e5320ac2004882b50153c0ac27bcb02b0c1f340ac35bc902b1735380adad941901501586a6980561c864015b5f29ff962eba5fe585619bf962e864fe58fef9df962e6a57e5921699f963fc647e585b99ef963fe65be5868682352d7cb796525f2c32fce7cb080129f2c24c4c7cb0d4d21f2c3204fbcb17e32ef2c284cdbcb0d1326f2c7f8cebcb0e132af2c2c4ccbcb0a9322f2c2e4cf3cb09532cf2c342cd3cb0bb124f2c20b4e3cb0d8928f2c27248bb161e58400907961a9a7ee5856697b961d9a6ee58ba693b96f6ca76e586b795b961bbe66e5b7b291b96143a7ae5b07296b9619026ae586a692b961c8672e58bf194b96142662e5988c90b963fc67ce58709973963ffa6ce585b693396152674e585c9953962ea664e58ba591396129678e5864a963961b8668e5872a9239699f270e5867194396d0420ca2b072c353481cb3d2b3fb2c2a54becb0b6d188c5bd9610024f65985687ecaeecb0e0f2bb2c2d9ccecb088f23b2c3a3cf6cb17352db2cf4acd6cb0d4d25b2c344ce6cb386329b2c2c4cc6cb0a1d21b2c34745d117d65844e975962fb254a4b6b2cf0b49acb0d893ab2c5e44aacb0b9332b2c34248acb1fe305a95e5961bbe59658b9a8be6ad2cb0e8d24b2c7cf44dc5716585a69459613da61658bf6829f282cb09433f32c3934bccb094d3732c26346e414e6585a69d9961286566587559999619d6466586f59e9962fd65a65860d9a99617b64a65843d9c99611e25265840c9899619b242658bdc9f1963e5a5c65855e9b1961a724c6584919d196130a546585fe991963fba60a8a232c3844f0cb09112c32c33d446816865840092196126270658bff941963ffe6065876a901968b4a7fa5876997e9613a66fa586e993e963fc677a5860995e961c2667a58bf191e9614a67ba584b996e961c666ba586d992e962ee673a5877994e96190263a58fca90e963e6a7da59e169769617626da5843093696190a75a5ab52956961bba65a58564826628b4b08013cd2c24c4b34b0d4d34d2c7da4934b2a9338d2d65a4a34b0c8130d2c32a4834b0bc13f52cf0b4bd4b082d3752c27449d4b090b3b52c2e24745156a5849899a9610c246a585c49ea961ba25aa584f89aa9616ca1f54a552c2004e54b0d4d2952c2e4cc54b08532152c7f8cf94b09132e52c5f8cd94b0a0b2652c2f4cbf5174a5867a8dab2a94b0a153252c2004894b09313c52c3534b14b58053452c3b54914b6d253852c3c04a14b08813052c3444814b0b113f92c2ac4be4b0eb13792c2a5c9e4b1f973b92c3b44ae4b0b933392c214c8e4b0c533d92c7f8cb64b09133592c2c4c964b0a0b3992c2f4ca64b0c4b3192c7da4864b2a933e92c20b4ba4b176d3cec5b49610024d2584989d4961a9a5525a36299496174a45258bd29e4963f4a59258fe69a49610de4925854f9c4962f3e5125852f984961a02412586669f896139a5e25864a9b8963f664e2584399d89618e656258539998961ce646258ff19e89618265a2587099a89612264a2585899c89614a652258669988963fa6422586999f09615165c2585259b0961d264c2587199d0962ee6542584c5990961d66442584299e096109658258be99a0963ed2482584749c0967d865025a5e29809612324025868c9ff161c325fc58ff49bf1619aa4fc5852c9df168f8a57c585d899f1617124578a3e2c390cf78b0d892de2c3894d78b0b231cf452f16126273c58bff94f16b38a63c5a94290f1610c27dc5858c9771617626dc586c493716a38a75c584e895716167a65c58504917163f2279c5870499b12b38b0e4334e2c2f74938b0dc338e2c27f45ba951c58498987161c8641c586c49fb161c8a5ec584e89bb161c4a4ec58fc89db16141256c5863199b161ab20da8a362c2004f58b09312d62c3534d58b53052562dad14e58b09492962c2d24c58b0ab72162c29dcf98b09012e62c3734d98b08e92662c3b4ce98b09d32a62c2f4cc98b17d32262c7f8cf18b0c132c62c244cd18b0b132462c294ce18b0bb32862c38ccc18b08532062c39ccfe8b7b452fa2c2ec4de8b6b2927a2c2f94ee8b0a952ba2c3254ce8b095523a2c355419317b45843096d16190a0f18b5a2d8a14968b434539a2c390ca68b09c331a2c36fce5b1434584009f51612625d4587219b516b88a4d458ffc9d51613de554585989951611624545aaf49e516cdd25945a3229a516192a494586b29c51612aa514586aa98516cd0a4145bf9c9f9163fc65e458fb49b9162fc64e4585299d9161416564586409991619523440a322da914f48b1f692d22caa4c99096a4587699291613a672458ff19491618266245bcc4909161c667c4586ee8d482b88b08013622c3534988b0e433a22dcb64a88b0d5d3222c7d34888b17433c22dfe14b08b4c853422c7da4908b0ed33822c7f8ca08b17e33022c294c808b420506405fe1610025f85b3429be163fc64f858bf19de1614a65785864099e16b30a47858bc99ee1610a65b8586299ae1618264b8584899ce161626))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51952846c2184c11b0edd17495023612627f0d872197c3617ea6f0d8ffa93c361b7e770d85df95c361a1e670d871791c361df27b0da8ca96c3640e26b0da41a92c361dba730d848894c361416630d8fd090c363fc67d0d85b99743619aa6d0d868a823529a1b3ea907215d436906a550d9dd08a6b2ca1b0d4d2286c32b41b91790d85a6964361286690d8615924361a56710d8665944361b965a0cb086c23c4821b25093f06cf124a5115e0d85a69b83612864e0d86159d8361a56560d9f04998361996460d86e59e8361dee5a0d85ed9a83610f64a0d855d8d5a2e41b51952906c81c4c41b2bb12106cd2a4f81b09112e06c3844d81b0d992606c2584e81b369b06d2550361bb2640d9ad0910364cc20a98bc06c7d4cb01b0e333406c37241d31480d84f99c036801a0df2a806c282cc01b090b2006c7f8cffeb0e132ffac2e4cdfeb095327fad0fd413a177f5867a95fd6450a67f59ed491fd61c9a7bf5949082532b7eb093135fad0fd497eb0dd139fac2744a7eb0e9131fac7e44176143f5b774824c2fbeb0bf929c8577d610026df58bf1937d614a675f5b0fa83202abeb093132fac36248beb0b8924fa5e7d6ad2a59f5853e9a7d6197a32c8a4fac2894e3eb0bb128fadf124fe2961f58498907d6785a7ef586e897bd61d220bb0b77ac2d349deb09433b7ac24b4adeb0d2d337ac23748deb0a233d7ac388cb5eb0c2d357ad76a495eb769528ca5cbd6ad2a52f5903898bd6a32a42f5853e9f3d61c225cf5876e9b3d61c7a4cf586b09d3d615aa54f58bea993d61c1a44f584469e3d6149a58f5856d9a3d65f620edaa47ac3534e1eb0e43287ac5ffcc1eb1fff207ada8d4feeb56752fbac2d74deeb175d27bac2b0ceeeb0ec32bbac351cceeb0cff23bac3bfcf6eb0d7f2dbac2e9cd6eb1fdf25bac2d3ce6eb0be329bac2ed4c6eb0e3921bac5cd4faeb4d752ebad78d4daeb7d650447535d6100275758498955d610c265758640915d62fc679758409965d6142669758ff1925d6182671758709945d6172661758679905d612a67e7585d8979d61b126e7584e8939d612127675850482f52aceb0801333ac24c48ceb0d4d3d3ac390cb4eb17ff353ac7ffc94eb4cb5393ac25f4a4eb08c3313ac330c84eb0cc73e3ac315cb8eb0cf7363ac287c98eb095f3a3ac39fca8eb09ff323ac233488eb0ecd3c3ac2d0cb0eb0dff343ac7dfc90eb0867383ac28fca0eb08cf303ac2f8c80eb0bb53fdac38e4bf6b173537dad66549f6b0c1d3bdac2274af6b776533dad7f548f6b08613ddac3204b76b17e335dac204c976b0a1339dac344ca76b1fe331dac304c876b0e133edac2c4cbb6b0b9336dac28cc9b6b178b3adac254cab6b083332dac342c8b6b7f153cdac2ec4b36b0ec534dac5f14936b0c2538dac2894a36b0c0930dac2744836b0b913f5ac7e44bd6b0a09375ac7ebc9d6b0cf93b5ad3e54ad6b5695335ac3b748d6b0a7d3d5ac38f4b56b305b355ac7fa4956b17cf395ac2264a56b0ba9315ac22f4856b09453e5ac2324b96b0ee9365acdd249cc94cb58bff9d2d63ffe54b5a49a992d6166a44b58b9a9e2d61b0e58b5871f9a2d62fbe48b586b79c2d61bbe50b58527982d6194e40b5861f9fcd61c725f3585f19bcd6d26a4f35b39a9dcd6bc6a5735aeb29dd92ce6b0801239ac3534f66b0b552d9ac3554d66b0c81259ac5f8ce66b0813299ac284cc66b3119219ac7f8cfa6b0c132e9ac384cda6b1fb3269ac5e2cea6b174b2a9ac5eccca6b094b229ac3254f26b4e592c9ac2db417c96935a89a82002926b0801389ad84d4a26b2421241a584d6100241359dee9f8d6c5aa6e34af1ac25a4e0696e358400938d6f46a7635a7b2958d61a9a6635874a918d6c1ca3154bd1ac2004b46b701506ef5a8d610024a3584989c8d61a9a52358688988d616224235854b9f0d63f2e5c35850b9b0d61da24c358b9a9d0d6172654358429990d63fc6443584899e0d61416583585399a0d64f46483593b083532e06b0801281ad7f54c06b08cf201ac2d3cffab4815052757f561a9a6fd5872193f56952a77d586ae95f561dba67d585ee91f561bba7bd5a5aa96f5611926bd5840092f561a9a73d5872194f562ffe63d58fff90f5695aa7dd585be977562efa6dd586ff937563efe75d584339575617c665d585da91756b32a79d5860e967561cfa69d5a8ca92756117671d5867c947561d9661d58fd7907562ed67ed5864097b5613d26ed58bf193b56102676d5849495b563fc666d5860991b562f167ad5855996b56fe2a6ad58762836e295ab0801396ad3354a5ab42d5316adc0541add42d584009f3561a9a5cd586409b356cf2a27a0a66ac2004e9ab17ff2a6ac7ffcc9ab0b35226ac5cd4f1ab0d872c6ac38fcd1ab17df246ac2dbce1ab0bdf286ac385cc1ab083f206ac35bcfeab0ddf2faac329cdeab1fb727aac3c7ceeab0c3f2baac2f8cceab665523aad4654f6ab0c1d2daac5e74d6ab646918db52d562ffe73558fff94d56d52a6355b12a90d56166a7d558b9a975561b0e6d55871f935562fbe755585b79555617be6555870b91556107e7955851f965561bbe69558653925563f6e7155878f94556187e615585f190556acaa7e55a8ca97956183a6e558bce93956c8d27655932d8c6daacab0801332ac33e48cab0eaf3d2ac3204b4ab0d4d352ac344c94ab5181392ac2c4ca4ab0a1d1744589561002425586a69f1561c865c5586409b1562fc64c5586899d1563fc654558589991563e6644558bc59e1561a165855a5ca9a1569f2a4855877c9c156cf2a50558416981561afa40558bbe9fe56fe2a5f9584579be562f8a08b8a7cac3534ef2b47952bcac20b4cf2b0a1d32ca51e562ffe7b9586ff96e563efe6b9585f198e52972b1fff39cac219ca72b6b65065358e561a9a43958bff9f656cb2a5d95860e9b656143a4d9584169d6561bfe559585da94652cb2b599522cadad94f32b0ddf1b9f566561a9a69958721926561afa719585be917e2a32b0e7d30cac22ec832b0abb3f4ac3b2cbd2b0dcb374ac5dac9d2b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb3228ec29ccf23b1fe32c8ec244cd23b0a53248ec282ce23b0a4b288ec214cc23b43f5208edf364fc3b0dd12f0ecf0b4dc3b09d1270ec2ec4ec3b0bc12b0ec3b04cc3b0af1230ec27c4f43b31572d0ec3594d43b082d250ec7ff4e43b0d6d145d548761002621d85c9908763f667c1d8bc597076192a6c1d8fc1930762f82741d851282742a83b09df320ec2004883b17351a4e5e0761002581d86a69a0761902481d8bf19c0761026501dab76980763fc6401d86099ffb62e9a5fed8fd99bfb62f664fed85f283252efdb08012bf6c3534cfdb0ed523f6c3a34f7db6e6d2df6c3074d7db436d25f6c25a4e7db56ad29f6dc3b4c7db0d6521f6d5bb4fbdb0c812ef6cee14dbdb736d26f6d62b4ebdb0dcf2af6cfa8ccbdb0ed322f6c7f8cf3db0a0b2cf6c20b4d3db736d24f6d62b4e3db0dcf28f6dcca4c3db0bd920f6cda24fddb3f9d2f76d1ca4dddb09d32776dce64eddb0c1304c555bb61a9a66ed872191bb62fc67aed850996bb61a266aed988c92bb63fc672ed870994bb6162662ed8ba990bb61da67ced8bc5973b612966ced8685933b69a1a74ed8416953b63f0664ed8ffe913b62eda78ed86e1963b63ed268ed8bb4923b619fa3a92b876d83b4a1db716d3eb6583b6eeda40ed9dc29fdb6e6da5f6dac569bdb61b9e4f6d85ec9d1b2eedb1fff2bb6d6db4cedb0aa723b6dcdb4f6db58ad06e756db617b26b6da9b692db6c8da4728b9b6d75941c9d536d85ec98db6840a7d08a1b6d39b4121d7d6d86a6975b614166d6d8705935b61216756d8ff1955b61826656d8709915b63f66796d8bc5965b62f66696d84a5925b6c5b20c94b8b6c2004a2db0a0b30b6d403482db1fe33f36c5f04bcdb1fb3064a5b9b6ccda4e6db3968ee12ecdb0b4d2b36da5943e59666dab56919b614fa7a6db156969b61c7a6a6d875e929b6875a726db1368243aa4db0bdb2ed6589b6baca426d86c79f1b617b25c6db9949b1b69f5a4c6d9dee9d1b61002546d8640991b61a9a446d8bf19e1b61426586d8ff19a1b61c26486d87699c1b62f16506d84a5981b67f3a406d84749feb69a1a5fad84169beb61b5a1f82a7d6c2004ef5b3ea32bd6c2ca4cf5b0ed323d6c7f8cf75b0a532dd6c7f4cd75b0d3325d6d0fd4e75b17e929d6c2744c75b0ec104ac50eb6955a7dad844e9b6b2bb5b087b1ee45b6b610024dad877b9d6b613ee55ad86ec996b6906a45ad87059e6b61a1659ada8069a6b6182649ad85899c6b6166651ad8689986b6190241ad84009fab6da5a5ead85e09bab61d824eadac969dab6118a0b58ab56c5ceccd5b0abb2356c332cf55b0dcb2d56c3aacd55b0d2b295652ab63ffe72ad844e87f1aa55b23811dc258ab6169a42ad84a19f2b61cfa5cad853e9b2b6187a4cad841e9d2b6197a54ad8f9e992b6124644adbb4487cb2f15b5d6504a7562b6169a68ad862a922b61d7a70ad8770942b618fa60adb3c4902b62f5a7f2d861e97cb6149a6f2d937193cb61996772d846d95cb6da520f0cb396d5a348e5b34771bf05ecb62f625b2d86c69acb61a8a4b2db7449ccb61996532d84cd98cb61ab6432d8bad9f4b61a765d2d9f0c8aa7ada5b0a0b2696c242cea5b1fe32a96c384cca5b0b932296c254cf25b43f530fa564b6879a492cb496c7de4d469492d84989c4b6811a512db916984b6945a412d863c9f8b6cc5a5e2d877c9b8b6d4524e2d85979d8b611ce562d86039d932cc5b09312316c2d9cf45b088f2d16c2fecd45b6e4d06fb528b6845a522cb916c2864ab99522d877b988b6bc1a2080a116c24c4f85b36312e16c81c4d85b568d2616df7d4e85b720d2a16cd2a4c85b09112216c3844f05b55cd2c16c7e84d05b0d4f2416c7d9ce05b0b4f2816c7fecc05b1f792016c23d4ff9b48352fe6c282cdf9b090b27e6c342cef9b1fe32be6c384ccf9b0b1323e6c2e4cf79b09532de6c344cd79b29ad25e6dc0d4e79b3c2d29e6c2ec4c79b0cf1308650f36169a7dcd84a19773611ba6dcd8647937362e5e75cd877c94652ab9b080132e6c24c48b9b66cd3ce6c3a84b39b09a134e6c2fec939b0e4738e6c301ca39b0ef930e6d4654839b0edd3f66c3474bd9b0a1d3766d20d49d9b26573b66c282cad9b3fa1074c59b36e19a46cda8a69eb3616ce5acd844b9ab3611ce4acd877c9cb3640e252cdab4698b36122242cd850b9f3363ef25ccd847a9b336906a4ccd8fd09d3362e6a54cdb51a99336141644cd878a9e336122a58cd8ff19a33649c248cd85b99cbd2e19b0d4d2866c390cc19b0d5d2066c2d74fe9b175d2fa6c7d74de9b1f4d27a6c223cee9b0b2f2ba6df7d4ce9b0ef923a6c81c4f69b568d2da6c2444d69b0e1125a6c7f7ce69b1f7929a6c23d4c69b1fa121a6c3584fa9b17352ea6d9534da9b48f526a6c2454ea9b780d2aa6cb4841ba9654d8572915361baa794d8479965363fc6694d8ba9925361466714db28683a62a29b093130a6dba34829b0df73f26d3134bc9b0c793726c23e49c9b0bf73b26d20d4ac9b08f53326c282c8c9b090b3d26c342cb49b1fe33526c384c949b0b133926c2e4ca49b09533126c344c849b43f53e26ca6b4b89b09d13626d1d44c7e94c4d84009d1361262544dba86991363ef2444d868e9e136906a584d847a9a1361416484d84859c1361a16504d8ff1981361c26404d85899fe3617265f8d8ba99be3614664f8d84a99de361066578d84a599e361a26478da5c69ee361b925b8d97499ae3610c276a8a5c6c390ce71b094329c6c3b74c71b0bdd21c6c39f4fb1b0dc32ec6c5cecdb1b0cbb26c6c2aeceb1b08632ac6c332ccb1b09cb22c6c372cf31b0eab2cc6c21ecd31b0c9b24c6c34ace31b092328c6c2444c31b0e1120c6c3614fd1b0da52f46c322453016e8dba8693a363ef2668cbb46c9184c219568d9a3b9e7d2cd1b09312346c3474f51b0a1d2d46d20d4d51b08f52546c282ce51b090b2946c342cc51b500d2146c7f8cf91b0e132e46c2c4cd91b0a332646c254ce91b08332a46c344cc91b3d2b2246c3144f11b17912c46c995cd11b6a292446c2ec4e11b) (ReplayFast.packedGroup 6 0x520384819880e15fa420386d69f00e1cc65c0385319b00e2ed24c03b6b29d00e1762540386789900eebfa4403b58c9e00e2ffe58038fff9a00ecffa48038bbf9c00e148e5003864b9800e1dde400386d39fff62fbe5ffd87879bff6ce5a4ffd94809dff610f657fdb17e829eacffb17ff23fedf7f4f7fb29012dfec2f8cd7fb0a7b25fec7d1ce7fb179729fec207cc7fb0dcb21fec2eacce317dfdaafe977f62ffe6dfd86f3937f68aba081ebafeda8a4beb955fd868b997f62ffe45fdbcce822faf3fb09d12cfec3b44d3fb0b8924fed0fd4e3fb0a5328fec7f8cc3fb0a9320fed4874fdfb0afd04c857bf6598a6efd8fff93bf6d9fa76fd948095bf617c666fd843d91bf614f67afd852396bf6192e6afd877792bf61b4e72fdb39e94bf62fbe62fd866590bf61b967cfd8615973f617562380b67edac6499fb6d7d3a7ec379ca9fb0eef327ed657489fb60fd3c7ec20bcb1fb4f7d347edfe2491fb6e7d387ec32bca1fb0cf90ffb583f611f240fd877c9fdf6195e5f7d8ffb9bdf6eaba5cbca7bec390ceefb4f5d2bbec2894cefb43f523bedd574f6fb0a532dbec354cd6fb1ff725bec7f8ce6fb0b1329bec33e4c6fb178b21bec2d2cfafb0caf2ebecf18cae796d7d8fff935f6ec7a757d8523955f6192e657d86d3915f6ce7a797d8bef965f6997a697d8787925f65bc6717dbaae945f61672617dae5e905f6175e7e7d847c979f6b8fa6e7d85c9939f610a6767d8629959f63fc6667d8489919f616267a7d8505969f614966a7d8539929f61896727da686949f6192a627d8fc1909f62f067c7d86b290af2b8fb0801363ec353498fb3c2d3a3ec3744a8fb09d1323edfb7488fb0b913c3ec2f04b0fb0d65343ed837490fb1fe3383ec294ca0fb0a0b303ec292c80fb35013fdec20b4bf7b4d0d37dec33c49f7b096d3bdedeaf4af7b09d333dec2f4c8f7b0c133ddec244cb77b098b35dec212c977b1f8339dec5e0ca77b09fd31dec5ff4877b0d233eded26f4bb7b08f136dec7e349b7b0d453adec2b84ab7b098932dedb1248b7b086b3cdec3b2cb37b096b34dec386ca31149bd84a19c6f6135651bd85d5986f6cad241bd85659faf61b965ebd87709baf61cd64ebd850d9daf614f656bd853499af6124646bd85a2821e2f57b3ea32d5ec7da4d57b0bcf255ec5f64e57b0ebd295ec353cc57b3dc31b4150af611a67cbd8be991172b97b0c51365edfe2413a14cbd87219d2f6ce5a54bd867c992f61df244bd85d79e2f61a5e58bdbfc49a2f6b7ea48bdb6969c2f69eba50bd8529982f61aa640bd85129fcf63fc65f3d85899bcf62f164f3d85a59dcf663c6573d9a1685e0ace7b0801239ec24c4f67b0d4d2d9ec5cd4d67b6b65259ec2a54e67b7809299ec7eccc67b0873219ec29ccfa7b72292e9ec7f8cda7b0c13269ec244cea7b0a532a9ec282cca7b0a4b229ec5dccf27b08532c9ed0fd4d27b7cd9249ecf0b4e27b0dd1289ec2744c27b3501209ec2f04fc7b0ec12f1ec2bc4dc7b09f1271ed687415a9763d86a6958f61c86663da41e918f693ba7a3d8512968f687ea6a3dbaae928f614a6723d84a9948f61aa6623d8ff1908f61c267c3d8589970f63f666c3d8bc5930f61216743d85a5950f6192a643dbe6c910f63f06783d86b2960f6105a683d870193772907b0d4d381ec390ca07b0b93301ec5e4c807b08533feec314cbfbb7f8937eec7f8c9fbb0c133beec244cafbb0b1333eec282c8fbb0a4b3deec7d4cb7bb0bd335eec29cc97bb0c4b39eed3434a7bb0c9531eedf36487bb1f833eeec3594bbbb445d36eec20b49bbb1ffd3aeec370cabbb0cfd32eed67748bbb6a293ceec345cf33959dd8bb39a776beba595ca4eec2744e3bb0c5128eec345cc3bb595d20eed3d74e1b97edd849897b761a9a6eddb8b693b76192a76dd8fd995b7610e666dd853991b761ce67add8ff196b7618266add848992b76162672dd852994b7612e662dd852590b763ea67cdd8bb99737610966cdd8be993376176274dd8fca953769a1a64ddbe6c913763f0678dd85789637613e268dd866a92376155a445cb86ec28bca1bb08f904d7583761da640ddb6c49fd762fb21f68afaec2fdcdebb08f906fb53d761a9a775d872195d76bbea675db0fa91d76da5a7b5d8ff196d761aa66b5d8fd992d762f16735d858994d76192a635d9e3190d7616967d5d86b2975761b866d5dbe6c935763ffa082cbaaed0fd4aabb3d452bce59576f2ba0800a2aec32fcb2b9795d9f1883202b2bb094334aec7ffc92bb799d38aec2814a2bb090530aec341c82bb0cef3f2ec21c4bcbb0a71372ec349c9cbb380d3b2ec2c6cacbb0f1b332ec326c8cbb0ccb3d2ec2b2cb4bb09cb352ec3aac94bb0bdb392ec27aca4bb0cbb312ecd2a484bb1ff73e2ec2274b8bb545d362ecb99498bb766d3a2ed5aa4bd51545daeb285e3ac8bb685d21ce511761a9a785d872196176c9da082cb42ec353490bb09e5382ec2944a0bb2231302ed403480bb480d3fcec3594bf3b082d37cec5ed49f3b0a033bcec894418e9579d86a699e76104a479da1fa9ee7614a65b9d8ff19ae761da64b9d8fd99ce763ed2539d864a98e7619523154a1cec2004fb3b0c812ecec5f8cdb3b5a2926cedb9244391759d8400956761902659dbc0e916761aca56ecbccec21d4b33b17872e4e5a6761d1a0a4ca4cec2004e33b0c1d28ced20d4c33b526d20cede434fd3b0a7d2f4ec382cdd3b500d274ec361ced3b3e192b4ed23d4cd3b0e3d234ec86b4f53b0c132d4ec2e44d53b1735254ec5f04e53b0ec1294ecba7cc53b0cf3214ec5f54f93b088d16c457276127e6c9dbbf693276963a749d860e95276b13a6934b24ec3534893b091d3c4ec3c741059589d84989a2763ffe489d844e9c276906a509d8505982761216409da8069fc76da5a5f1d8ff19bc761c264f1d8bc89dc761726571d84a999c761762471da1fa9ec761ba25b1d87789ac76b25a0aa6a58ed5074e63b0801298ec24c4c63b0d4d218ec277cfa3b17352e8ece18cda3b7809268edc8a4ea3b0ae52a8ecec1cca3b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5eb9f1db78c4a9153e384509e7e2c7c75f4321f1cab5cfbc723812ef1cf68c7b916de38692998a29bc709433af1ddfd4abc7087132f1c208c8bc70c013cf1c3154b3c70cf534f1cf6a493c7094d38f1cdf14a3c70f0d30f1c244483c70cdb3f71c2d04bdc70acb3771c5e6c2f294ee384a19db8e144656e3871199b8e1b2e46e385bf9eb8e7d425ae387249ab8e2e764ae3865d9cb8e157652e3866598b8e139642e386e59f38e1d565ce384ed9b38e1a564464a671c3004e9c70b4d2a71c250cc9c71fff2271c3174f1c755632c71c34b4d1c708dd2471c3374e1c70a232871c388cc1c70d972071c28b4fec70b7f2fb1c5e9cdec73ea127b1c3924eec7173b2bb1c22eccec70abb23b1d4654f6c70ccb2db1c3b2cd6c70dcb25b1c33e4e6c70a6b29b1c5dacc6c70d2b21b1cbc6cfac709e92eb1c3844dac70a2126b1c39a4eac70ce128315558e1802656384a19158e3ffe7963b2319658ee0c6696387779258e10e2716385389458e1046616386939058e1c927e6385409798e19ea6e639be29398e1222766387089598e1a82666385a09198e2f2a7a6385cd9698e3f366a63842d9298e1996726387659498e1b9662638fe59098e1db67c63845d9718e11d66c63ac919318e14fa746384f49518e3eb217e0b231c7ffc88c70e773c31c26fcb0c709a73431c392490c768a31c6d5c18eaf460b3ea831c29f4c0c7173b2031c332cff470eab2fd1c968c11e16fa385a693e8e3fca77a38bb287cb2af470c0133d1c2d348f471fff3dd1d968cb747174935d1c7d2497470d6739d1c5f1ca7470e4931d1c27a487470d6b3ed1c5dacbb470ccb36d1c3b2c9b470eab3ad1c38acab470edb22325968e180245a384c09e68eed4659a38fc49a68e189249a386529c68e11e251a387559868e1b5641a386659fa8e1d965ea386b59ba8e2e764ea38fed95a8aed4768a3395155a8eae460e7cb351c35348d470e433d51c282cb5470a4b3551c20b4954708fd06e15ca8e19ea52a384a698a8e1c9a42a384c69f28e1b1a5ca3a9419b28e41424ca386659d28e1d9654a385cd9928e2e7644a38fed9e28e1cfa58a39b56829f2d1470adb2451c3b6ce14709db2851c332cc1470ecb2051c272cfe470bdb2f91c7e6cde470cbb2791c39f4ee4774a5053e55c8e169a672386f491c8e17d27b23b8b296c8e14da1f2cb591c7ffc964708a73991de674a6476f833191d20d486470cf93e91c3be4ba470a0b3691c242c9a470e273a91c289caa471fe33291c384c8a470b933c91c254cb7e9592387469a48e19ea0e4ca491dc30ce24721352891d2b0cc2470e7d2091c29f4fc470edd2f11c38f4dc470cbd2711c3af4ec476ac32b11d270ccc476cc32311c2004f44709312d11c5ffcd4471fff2511d070ce44742c32911d2f0cc4470c4f2111c283cf84708172e11c3b7cd8470b5f2611c237ce84717d92a11d490cc8470b1d2211de50cf0470a0b2c11c242cd0470d0b2411d4034e0471fe32811c384cc0470b132011c2e4cff8709b32fe1c2dccdf870af327e1c254cef870d732be1c344ccf871f3523e1c7e54f7870c812de1d5a94d787179105d852f0ec78673c385b394f0efaca1f66b1e1d370c8787089d3ee1c32fcbb87088f36e1c343cdb594dc3aae19d70ef15a0d0eaae1c3534cb870e4322e1d890cf3870d7d2ce1c2df4d3871f4336215270e1c2271c391c09470e186a61c3922282932838709313f61c390cbd871ff93761c20149d870c053b61c2e3cad870acf3361c38448d8709113d61c3584b5871fa12a065ab0e71522380a561c5cece5870ccb3bc154b0e2fee62c3beb282e3a85870db73e61c34dcb9877d650b9b5b30e101e4cc3848f9d30e3f1e54c38bec9930e113a64a4a261c2b6cf18709db2c61c332cd18709cb2461c32eca4d970c3b1569430ef68660c3865d9030e13967f4384ed9a672be870c2b37a1c34ac9e870ccb3ba1c372cae870abb293659d0efc864743a41a99172f687790d2da1d8ab4d687173b25a1c7cece6870ccb29a1c2b2cc6870eab21a1c336cfa8751432ea1d550cda87238126a1c3154ea871fb107865550e1802654385869150e13024942bca1c3534b2870e1d34a1c2c741059494384789c50e15c238fca8a1c3004c2870ba120a1c5e8414217e4385059790e1a166e43bd219390e3fc6764385899590e1712664385c99190e1a26655cbd21c24c4b487090b3521d403494870e133921c214454515243a5529a192c4876f832121c2d3cf887088f2e21c5f64da496c43a2ae9310eabea744385c19510e2f16644386259110e3fc6784385899610e2fc6684385299210e18a67043aefa9410e115e6043877c9010e11f27f83874797e0e7e261faeb7c1d76a49f077b831dc25de0e1d565783a93699e0e1576478386e58a6daf70708752dc1d2e0cd70723a330c152e0eb93a7383bec194e0e121e6383bace90e0e19827f02bec1c390cbb070ef936c1c33e49b070a2f3ac1c26bcab077f8932c1d6fd48b070a533cc1c354cb3071fe334c1c2c4c9307178b38c1c2d2ca3073c633b145860e15ea4183befa9fa0ec6b25e8387079ba0e91d24e83be419da0e1c9a568384a699a0e131a468390509ea0e1d965a838fed9aa0e43c24a8387309ca0ef21a0910a941c3aacc507087b2141d059411e17c83856d9720e13b66c83a2349320e1996748384e59520e3f96648385ed9120e10f67883865d9620ee49217e0b441c2bd4c6b148838bec98ae2e10717ff2841c7ffcc1070b7b2041c38e43e8d7f03869f97c0e157e6f0384a193c0e193e7703be8195c0e1c4667038bff91c0e3ffe7b03855f96c0efa066b0386cb92c0e15fe73038bd394c0e7d4263039edb820fa86075d650ba75f40e10025d0384989b40e1a9a4d0387219d40ebdfa550385729940e1bca45038be09e40e3f82590386e09a40ea01a490384169c40e1aca5103bcfe9840e1726410384299f80e18a65e03bfc49b80e3fc64e0384899d80e1626560385299980e1b16460385259e80e17a65a0386259a80e9a1a4a03be6c9c80e3f06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cf3844e9b3cead524cf391c0830fae9e709112a79c8e84c9e7084d2279c3634530178f3a339963ce157e68f3bfb9923ce1abe70f39662943ce1c7260f3927d903ce9dc65f72bfb9c33d41abd5f7396c09c0cadee7080127b9c3204eee717e32bb9c204ccee70d1323b9c7f8cf6e70c132db9c2c4cd6e7178b25b9c2b4ce6e70d0b29b9c3534c6e7582121b9cc464fae765732eb9c5db4dae70da926b9c2f64c8d9757396c0955ce19ea24fab2b9c20048ae70d4d3cb9c3204b2e717e334b9c204c92e75d9d38b9cc464a2e756ed30b9c7f8c82e70c133f39c5d34bce70ed33739c5e2c9ce70b8b3b39c240cace717693339c36b45ba94673850a9e9ce11425a73a5399a9ce1c722cc4a539c21dce4e708012939c3534c4e72cc52139d46ccf8e70ba52e39c5e94d8e70be72639c21bce8e70a9f2a39c5e7cc8e71f9f2239c297cf0e70e5f2c39c3404d0e70ccd2439c2734e0e76dd32839c3074c0e708f52039c3254ff671fb32fd9c21ccdf670a7327d9c39ccef671fe32bd9c304ccf67091323d9c2c4cf7670a532dd9c334cd7670a4b25d9c7d4ce767085329d9c212cc76717d321d9d0fd4fb670dd12ed9c2744db676cc326d9c2864eb674d0d2ad9df364cb671f8322d9dc6ccf36717692cd9c23a4d36709b924d9c2f641b5171b38b9c82f22a3670d4d30d9c390c836772b33f59c25f4bd670d7d3759c2df49d671f433b59c230cad670cc33359c7e5c8d6709ff3d59dc0ccb5670c1d3559c23d49567753336215cace2e7e52b3840098ace126242b3aa999f2ce1a225cb385889b2ce15624cb387589d2ce1d2e54b3842b992ce1c0244b3b8199e2ce183a58b3a3999a2ce3eea48b387689c2ce172650b38629982ce3fc640b385899fcce14965f3386259bcce65c24f33b73e9dcce9a1a5733877299ccecd461f82a399c3534f66708f52d99da4b4d6670ed12599c3b54e6670b932999c314cc6676e7d2199c7f8cfa670b132e99c2eccda670a4b2699c312cc5b17533857a970caaa67089d3299c5dbc8a67093f3c99dc8ccb26717753499c2afc92670b4d3899c250ca2675da93099d28cc826708dd3f19c2b74bc673ea13719c5cec9c671f3b3b19c332cac670acb3319c3aac8c6709eb3d19c23c4b46743033519c2e1462554a33ab549be0ae46708f52919d5aa4c4671f3f2119dbe0cf8677359071f570cee0666c3390f0930ce17b674338fed950ce199664338765910ce15b6783386d5960ce18f668338726920ce82ca2154b819c7ffca0676dd33019dbd4c80670afb3fe9c27ecbfa7096737e9c2f1c9fa70e493be9ddfd4afa70db733e9c5de48fa76bd33de9c5dd4b7a708f531e95af4ea7a64bd393149cf4efba60a56a9e9d0f4cc7a75393052b50f4e19a27dd384509774e950642c2b6e9c20049ba70d4d3ae9c7ffcaba70ba532e9c5e948ba71fa53ce9c2c1cb3a7088734e9c2f9c93a717e738e9c21bca3a70a9f30e9c2c9c83a70e493f69ddfd4bda7091f3769c5de49da7089d3b69d1b4cada75f533369c23d4d5a546d38bba9eb4ed5a65ad3877a82b5ad5a709312569c3344e5a708a12969d204cc5a70c952169c2c7cf9a71fb32e69c21ccd9a70a732669c5cd4e9a71fe32a69c304cc9a709132269c294cf1a708f32c69c5dccd1a708532469d0fd4e1a779792869c3744c1a70bb12069c2bc4fea709f10faa57d4e505a0ad6b7a9c20049ea709313ba9c7ffcaea7495333a9c2c048ea70aa13da9c26c4b6a70d7b35a9c5dec96a70e4739a9c231ca6a70e4931a9ddfd486a70a873ea9d554cbaa7177936a9dd54c9aa708f53ca95d54e505a08faaaa9c5dd4caa717793ca95154e91061ffabca9d2a0cb2a71ffb34a9c5f64f0254953865f9c54ebca63b84a8a9d76a4c2a735b104785054e172a7e53b7d185e52bca70c013729c39249ca766533b29c2604ff255653a1c98bc32cca751432329c30acf4a7092b2d29c34acd4a75f432529de434e4a70ccb2929c272cc4a70dcb2129c201cf8a7087b2e29c276cd8a70abb2629c5f64e8a70e7d2a29c29f4c8a750532229c33d4f0a70e872c29d214cd0a70ef5067d5214e19a2705385bc9ef8aa0a709433029c253480a7332107265fe4eefea5f93bec99be4e2eea4f93b3c99de4e16f25793847a9224acf27093123c9d2e4cf7270ab12dc9c299cd7271779141652e4ea72673938bbc9e64aa727258d31c9c5de45499439384bc8a0b2fb270e432ec9d064cdb27499326c9c5de4eb2779932ac9d164ccb270ec3372c5164e81265f12bcc9c235cb3270c3734c9c5f5cea25499384989c64e1562519385339864e2ef26e58a0c9c2004fd2709312f49c3534dd270cd12749c2de4ed2748932b49c2284cd2748132349d524cf5270d112d49c2c44d5270a972549c285ce5270ed12949c5cd4c5270b932149c214cf9271fe32e49c244cd9270a0b2649c29cce927649d13d15524eb1266493a5419124e169e78938bec9ef8ab1275f133449d2a0ca585489387379c24e102e509385af9824e11be7512a049c235cfe270ef51c6657c4eea266f13a58993c4e2fae7713941695c4e13ea67138bba91c4e16be7b13844e96c4e95066b13aa098253a962763133989c23d4a62777f505af58c4e9506431384a79f44e2fb25d13bbfa9b44e16be4d13844e9cd12ea276c132a89c5cecca270cbb2289c2aecf2270ccb2c89c272cd2270dcb2489c3aace22709db2889c34acc22766132089cf6dcfc2762132f09c5dd4dc274a832709ddfd4ec270d5f2b09c2284d7c56613a5419184eefea7a1387089684e12226a1391a09284e2eea7213be099484ec8262c70b109c393484270d8d29415f04e1aae5c138bec9604ad8275e5922095304e113a7413b2749504e2fb272d8b209c5ec4e7c54413a00982f5af027089d315c5604e13ae6813844e9cb62902768833809c3b54a0275f433009d130c92454013a5419ff8ec7c65fe3bbfa9bf8eefc64fe384508357aefc767e32bf1c23d41abd67e3b5f18357a8fc76d2d06405ef8e113a5be3847a94f8ad7c7089d247452f8e99c6) (ReplayFast.packedGroup 6 0x5d6b87659b5ae18564d6b86b59d5ae1736556b8fed995ae92d6456b85f19e5ae1b4e596b8faf9a5ae1b6a75aaa4b5c5ffce2d71fff28b5c5dfcc2d71fa720b5c2b7cfcd7295b2f35c33d4dcd7614b20a9539aea4d6766b9662959ae3ffe666bad35919ae114e7a6b875a9338ab4d7295b3535d338c1abd4a6b9b189c9ae7c1270caa935c5ffcc4d71fff2135c5dfcf8d70da72e35c7d7cd8d70db525f1531ae598a746ba2358ee12a8d71fff3235d222c3f8d446b87249e1ae176a586b8b9f9a1ae2ffe486baad59c1ae154a506b8752981ae5202406b843d9feae18f65fab86659beae1d964fab86159deae1ad657ab8fed99eaed75647aba9d59eeae173e5bab85f18317ad75717ff25d5c2ffce7570be3047f54eae3ffe63ab966290eae17c67dab86bb976ae1b4e6dabbad5936ae91160f0ebad5cb26c646155ab9662996aef35645aba4458243af3570a392cd5c260cd35708f524d5d98ace3570ef928d5c33e4c3570c9f20d5c7dbcfd570cbf2f55c3004dd571fff2755dc2aced5708412b55c3104cd5717712355c2decf5570b472d55c2b1cd55717812555d450ce5570a072955c30acc5570d2b2155d04acf9570ccb2e55c372cd95729ad2655c266ce9570d5b2a55c5d6cc9570bdb2255c34ecf157087b2c55c2aecd15767432455d2674865570ab8fff942aeee5660ab878b902ae1cee7f2b84df97cae3f7e6f2b84bf93caec19609a6bb95c2004ae575d2b3395c5ddc8e570af73d95c32dcb65708b73595d04ac965729ad3995d9d0ca657432b3195d1f8c9069432b84009f4aea8160c80ae95c2afcda571fff2695dc4acea5709c72a95c369cca5717a72295c289cf2570e272c95d052cd257412b2495ca6b4d645712b859f944ae1a2e612b8f9f9832a825717e33f15c344cbc571fe33715c2c4c9c57178b3b15c342cac5748352c10598ae1286462b8fff9e8aef8565a2b85029a8ae1c0a4a2b84db9c8ae14de522b8bf7988ae1c3e422b96548349af8571fff2e15c2a9cd8570c012615c2e04e85771cb2a15c3074c857179d2215c3a74f05717872c15c31dcd057702b2415c25fc766d702b868b940ae157e602bafe5900ae13fe7fcbb77a82dfabf9737e137e5d5a549f97672d3be5c996caf97207133e5cf9dc8f970bdb3de5c5f6cb79731fb35e5ce75c97970e1139e5c3b74a7970ccb31e5c2b2c879717613ee5cdf3cbb970b0936e5c31f49b970d6b3ae5c39acab970ae932e5c39a48b977b2d3ce5c7dfcb39717df34e5c353c939717352e145c72e180251cba5659872e188241cb85a39fb2e158e5ecba8a19bb2e18564ecb87159db2e1a5656cb866599b2e1d9646cb86e59eb2e17b65acb8bb59ab2e157656a2a565d732ce5970e772965c26fcc5971fbf2165c25fcf99758f51c6d5732e18026ccb855f9332e130274cb863b9532e169a64cb84a19132e167e78cb9b189632ea32a68cb846e9232e40e270cb9a549432eed1a0e10b065d3d2c8197173f3fa5c277cbe9709af37a5d052c145d4f4b84a19dd2e1d1a574ba4a599d2e141a474b87389ed2e18465b4b9c6d9ad2e766e4b4b856d9cd2e13b6534b866598d2e1396434b85959f52e2eb65d4b875d9b52e12564d4b865d9d52e14fa554b87089952e106a454b8f9e9e52e11c2594b87419a52e11a20b74a4a5d1cb4e2975f4328a5cf6dcd585614b8fce8e76a829708f53f25d4524bc9748353725c282c9c97090b3b25c342cac971fe33325c384c8c970b133d25c2e4cb49709533525c344c949729ad2dfa5c92ecc1677f4a925c33445059624b84c79092e91167c4ba1c582f5ab8970adb3625c3b6c989709db3a25c332ca8970ecb3225c272c88970bdb3c25c5dacb0970cbb3425cdf84ad45484b8fff9c12e3f8e504ba44597e2ac09717ff2025c2a3cff176f8b2fc5df62c17ad6f8b8bff93e2e91160a8ebbc5d2e2caf17172b33c5c22ac8f170ccb3dc5c3b2cb717087b35c5c3b6c82c94b8b9ad89ce2e1c62538b84ed98e2e1be224e2a1c5c2afcfb170c012ec5c3a04db1717ff26c5c7ffceb17718b2ac5c2a94cb17290122c5c2f8cf31717972cc5c207cd3170c7f24c5da22c3f4d718b8bff9462e3ffe618bbd459062e85167e8b8bfc97a2e1bce6e8b840f93a2e1a4e768b877a95a2e4b1a668b941691a2e12f2082ebd45c7ffcb51708ef3545c269c951738db3945c3bd4a51768193145c31e44519428bae458ee12f917560b26095722e2ffe6c8b877a9322ec916748b84f39522eaca61796b245d4e4c5989448b8fff9e22e1492588b87248371ad117254914b85222e19a2708b85bc9422e9e16608b859f9022e1c923b84bf85c7ffcbe170b7b3785c3924148d4f0b86009dc2e2ffe570b8fff99c2eec16470b86209ec2e14825b0b85509ac2e16e24b0b8bb89cc2e16f6530b8fbd98c2e13f6430b84839f42e110e5d0b84239b42e148e4d0b86a39d42e168e550b8fa39942e198e450b85639e42ecd2a590bb8419a42ea286490b85f19c42ee066510b86159842e183a410b86659f82e17b65e0bafb99b82e1d0e4e0b84509702aec170b8723055582e8aa60a86b305c93ec5b01460bb20582cfaf4170c012d05c21ecd4170c7b2505c332ce4170ecb2905c30acc4170b9b2105c7f6cf8172d8118825702e11ea6c0b84c19302ece86740bb7b99502e19827d02b205c34fc88170c013c05c2e048015580b84ca9a02e1736480b8fcd9c02e1996500b87659802e1db66212a005c7dbcffe76b1927f957fce1cfa6ff3a829829f29fe70d173bf9cee14afe717ff33f9dd7cc8fe7295b3df9df524b7e7774935f9c2ed497e708a139f9c37fca7e70b9731f9c7ddc87e71fef3ef9c217cbbe70cff36f9c22749be708f52b545d7ce2ffe55f3bc79997ce1d4a45f394809e7ce17c659f387719a7ce1bc649f3843d9c7ce14f651f386ff987ce17fe41f385cb9fbce3eee5ef38ff79bbce10be4ef3843f9dbce19fe56f3857f99bce199646f386e59ebce18565af3856d9abce17564af3ba799cbce2eea52f3867a98bce2ffe42f3856f9f3ce1142))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9f3e3dc2efcb8f70aff363dc27fc98f70b7f3a3dc5e9ca8f70be3323dc392488f73ea13c3dd3eecb0f70c8f343dd222c90f70a37383dd4e4ca0f71775303dc27d480f727cf3fddc5de4bf770cdf37ddc2274f9154fbb9b149deee99c657bb851b99eeebeb60cdea3ddd46ecf77709a52ddddfc2cd7770b3f25ddc5ffce7771fff29ddc3924c7770a4921ddd122cfb770ec72eddc2f1cdb77092726ddc2c9ceb770f272addc3a9ccb771fa722ddc319cf3770d7b2cddd51acd3774ce324ddc229ce3771f793a35546eeb8b661bbac9d906ee167e7ebbb29d97aeeda766ebbb19d93aee17c676bbba5d95aeeb57666bb84db91aee14de7abba12587fdab5771fff355dd8aec95775cbb395dc7f9ca57744bb079358aee3ffe42bb86b39f2ee897617c6ae5dd092cd977484b265dc5d9c897574bb873b952ee133e64bba12582c3a89770c013c5dd7cecb1770d81345dc300491770b81385dd1c6ca177424b305dd6c6c8177651b3f9dc27d4ea755f3ba59d9bceeca764f3bb69d9dceec676573b85eb99cee17c6473ba4459ecee181e5b3ba38d9aceea676753aa59dc2cdce677488b072b54ceeeae64de2b19dc300486770c413e9dc2904ba77424b0bfd5b4ee2ffe4d3b847b9a26aea770bb72a9dd092c141d653b85a6914ee165a793b8b969892ab2770c01349dc2e0492770c01389dc5ffca2771fff309dd5f6c82770c413f1dc2a84bc770b71371dc5dc49c770b7b3b1dc7decac7709fb331dc241c8c7708873d1dc211cb4770a47351dc351c94771f47391dc2b1ca4775143311dc2f8c84770c2b3e1dc38acb877092b361dc34ac98770ccb3a1dc3b2ca87709cb321dc372c88770bdb3c1dc21ecb077176b341dc276c90770abb381dcdf84a0770e7d301dd7fcc80770cf53fedc3a1cbfb7572337edc31e49fb70df93bedd96ac19f557db8bff99f6e3ffe47dbb6ad9ef6e9eb65bdbbfad9af6e1d8e4bdb84e39cf6e178e53db8be398f6e124e43db86939f76e164e5ddb87539b76e134e4ddb85d39d76e3f4e55db84339976e18ce45db86bd9e76e99c659db84539a76ee1b649dbb46d9c76e8db651db860e9876e6fc241db85ed9fb6e3fb65edbae259bb6e19964edb87659db6e2e5656db86d599b6e1dea5152a36dc3004f5b762db2d6dc22ecd5b70ecb256dc22ace5b7176b296dceaac17d162db873e90b6e89b67cdb86659736e1ad66cdb856d9336eae4674db8fed9536e1d9664db863d9636a89b7087b3c6dd712cb1b70ef52ff95a36e3ffe48dbafad8371ae1b71fff286dc31e4c1b70df9206dd96ac1b8d7f5b855f9bd6abeb70cd1208d5bd6eab362cc4a7adc7ffceeb708ff2badc311cceb7089723adc325cf6b709772dadc35dcd6b70aef25adc3bbce6b70d9f29adc3afcc6b709bf21adc369cfab736292eaddf16c106d6d5b8fff9356e154a755b94809556ed756655b843d9156e18f6795b86659656e1d96695b86159256e1ad6715b8fed9456efcb6615b86bb9056eeb560da6bf2dc5ffcbcb71fff372dc2f8c9cb717473b2dc2e5cacb71797332dc7ddc8cb708f73d2dc7fbcb4b7081f352dc217c94b7087f392dc31fca4b71fa7312dcd8a484b70e373e2dc7de4f5d55c5b86009b16e2ffe4c5b8fff9d16e2eea545bb14d9916ecb36445bb02d9e16e1c82585b86fd9a16e11ee485b857b9c16e2f8e505b85f19566ac0b72cc5202dc2f8cff370c9f2fcdc7ffcdf374d9b27cdc2dc4ef3717712bcdc2deccf370ac723cdd450cf7370c2b2dcdc24acd7370d2b25cdc332ce73709cb29cdc372cc7370bdb21cdc21ecfb3709db2ecdc2aecdb3737e12ff95366e770a759b855f9566e8e366a6ab2cdc5ffc8b371fff3ccdc5dfcb33708ff34cdc311c93370a4738cdc225ca3370c9730cdc25dc83370d773f4dc2bbcbd370eef374dc367c9d370b9f3b4dc3afcad3709bf334dc369c8d3736293d4dc20dcb537529b354dca40495377a0b394ddefac3ebd529b847a949aac5376b19214dc2cfcf9371fff2e4dda26cd9370be3264dd926ce9370c872a4dd426c1e4d649b8fff9126e8496789b8fe39626e2ff6409ab44dc5ffc91370bff384dc317cc095509b86009826e1702409ba1259fc6e131e5f1ba38d9bc6e84964f1b85879dc6e3fee571b850799c6e2ece724aa38dc2854f637176f358d56c6e849617f6b58dc227c96370917398ddac64a6370b87318ddf86c8637424b3e8dc223cba370d37368dc343c9a370b0f3a8dc7fdcaa3717672c8d5946e4b1a451ba9259e46e1af20df6ac8dd846cd237711b248dc31e4bcb1711b877a9446eef16208cb08dc2f5c82371f7932d55f86e12d25e1b843b9b86ef8364e1b8bba9d86ed436561b86b89986ef436461b847a8399af4372f0d2d0dc2ce46be96a1b847a9286e17ae721b86fc9486e5d52621bac7a9086e71b63888be0dd506cb837401b360dc33bc98372ea93a0ddefac19ad541b86fa9906e2f7e441b9c6d9e06eb1ea581b84c19a06e18f2481b86fc9c06e1df2501b867c9806e83561fd6a00dc24fcffd75deb2ff5cd8a4dfd763eb27f5d1cb4efd747eb2bf5d6faccfd77beb049b51fae186e7beb8fbc961aab7d74eeb35f5c31e497d70ef939f5c33e4a7d740cb05eb58fae94d643eb863c9f7ae88d60bd6aef5c3004dbd70f1126f5c2244ebd709972af5c31c4cbd75eeb22f5c399cf3d70df92cf5c8e44d3d71fd124f5c5cace3d70cab28f5c332cc3d709cb20f5c2f6cfdd71f6b342557bae19a26eeb8fbc9a1aa9dd70c1d3b75cdf84add7265b3375cc7ec8dd75da91bad5ebae18025aeb85a69abae2ffe4aeb8fff9cbae91d652eb843298bae18ca42eb85379f3ae133e5ceb85cf9b3ae18be4ceb87939d3ae176a54eb8724993ae17c644ebac759e3aee8d60d1eac75c33d4d1d70c5d2c05523ae2ffe70eb8fff943aeced660eb86bb903ae11ee7f6b8be397dae176a6f6b872493dae17c6776ba67195daeb0d60bb6b3b5d6dac8ed70a153db5d31ac167d5b6b8fff9adae9cd64b6b85529cdae134a536b948098dae10f6436b863d9f5ae1996) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9433f3dc5ffcbcf71fff373dd1eec9cf70e2d3b3dc24b4acf70d2d333dc25748cf70a233d3dc388cb4f70947353dc2d1c94f70e97393dc365ca4f70b77313dc37bc84f7) (ReplayFast.packedGroup 0 0xb2f70b3f34bdcee1492f72cc538bdc38e4a2f70bb530bdc2d3482f7))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 2 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 42 (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨⟨(m.sepC 59 (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 3 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩, ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 0 (by decide))⟩, ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩, ⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 3 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 0 1 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 1 1 0 (by decide)), ⟨(m.bitC 1 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 6 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 1 2 (by decide)), (m.bitC 14 1 3 (by decide))⟩, ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 1 2 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 38 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 1 3 (by decide)), (m.bitC 51 1 0 (by decide))⟩, ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 62 1 0 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩, ⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩, ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩, ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩, ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩, ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩, ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩, ⟨(m.pairC 44 0 52 1 (by decide)), ⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩, ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 84, 96, 121, 133, 136, 155, 193, 212, 215] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 4 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 133 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have hb4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      simp only [Nat.testBit_or, hb4, hb65, hb77, hb84, hb96, hb121, hb133, hb136, hb155, hb193, hb212, hb215, Bool.false_or]
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b2 b32 b38 b42 b48 b60 b66 b68 b77 b96 b106 b107
