import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))))) (.fork (.fork (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 92919001325703) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801187861)) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (leaf 84628054144109948558278664)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 25841275035655) (leaf 88858040197222780681601030)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59927477723179)) (.fork (leaf 59927477723173) (leaf 59927477723149))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 130304812884109)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 61027123585067)) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783081)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 103915996995733)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 103915996881045)) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 135802505322663)))))) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362543153)) (.fork (leaf 8657575993) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575585)) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (.fork (leaf 17248559293) (leaf 17248559289)) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 128107132035269) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (.fork (leaf 121510062301381) (leaf 114912724033677)) (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 130305886822541))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (leaf 61028197523471))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 1712209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843385361) (leaf 123709085556937))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)))) (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320)) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (leaf 134705007206611))) (.fork (.fork (leaf 121510330785941) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 103367511405016791359471638))) (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509721)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 141302345490649) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345441489)) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (.fork (leaf 7181492323) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (leaf 136904835915977)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (leaf 1974385))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (leaf 8523833451))) (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4260103)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (leaf 4292895))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (leaf 4227381)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4276535))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4243805) (leaf 4292957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4358513))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4440453))) (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (leaf 4440477))) (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (leaf 4555197))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (leaf 4407763))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473305)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4522463)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4440549))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4440557) (.fork (leaf 4506093) (leaf 4407791)))))) (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (leaf 4440565))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (leaf 4489727))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13690830859) (leaf 14227767307))) (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 15033171979) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 942091)) (.fork (leaf 1990667) (leaf 1138803))) (.fork (.fork (leaf 10200743955) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11677319187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (.fork (leaf 1204291) (leaf 13690830867)) (.fork (leaf 14227767315) (leaf 14362001427))) (.fork (.fork (leaf 1794067) (leaf 15033171987)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (leaf 10200834072))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 10201423896) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (leaf 15033172003)))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 116560312827956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 123157382692916)) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13690830907) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))))) (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 876603) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 14227767363)) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 1794155) (leaf 1794163))) (.fork (.fork (leaf 15033262176) (leaf 15033327712)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe3f3e425901da01dfc079c03d3a1ea40f58fc7a09208fff1f9a2119c125c076503bf01e351e3c07917e3d3eaa1f928fcc11f9efa867d4a3f2b43c403c7c0f24fa8e1ffe3f2803f33ea19f588fa850fd4fc7a1ffe087f03b203b3c0eec8eef03bd013d07e2c877503c601e980fca07fa03fdbea382002fa880b9cbea902002faa00b9cbea41f8621f49f50c159c7d4e3ea142a6818180cac06801f77afbb8145e0518028b01e590f9087be42588fbcd0a8c054b034084035794a075c4fe5036f9df6c16087a6684f51f7587b183403eed828d0fa850cacf41e0ace04005f5101001092085ce465f23ffc7d62118542a681538153c055003c401e800fa407e503f321e590b0404b11f5d2217c0ad286b3435a21ad545828685034381a24187e0d2f036a01af41a3e06c903332443d08c490980335019b00930849c02c801f8516bcef3e0cac06801e83a1458771885a602b428b05187ef1ba0ee2087f03b281db80ef6058103bc3ea083e83ea182ecbea182063ea1820021039f50c1e81f50c2ebdf50c1609f50420780acefa7e09e8ef5e080085ce47ff819580d0006061f2d212c8096604b4025a812d81d9c076803be83bf80f38079d079f81e980f4e87a803d481eac0f58040402e98f9b10a8a054a02588426d0f268dee437c213d00b040439028d016ac0dba06e01bb08dd650e1c07091be521a147ac806d41e72079b9f3381e4d0a3405ab0279bd088243013d00b043d451e57a15007a8e84f503cc252d5185c36900fdb1b3382e7232f91ffe3e374314018a40c54066403bc81dec0f20079203d681fac0ff607fd5f2283cbd096204f402c13d3b828d016ac253a2afa46cfa1b450da68685034481a300d080d1f069701609de2c1739197c8fff1f0f23bb80ef0078e078f81ea80fd007fa03ff017400ba80662033181ff17c420f2e428d016ac09e8df76096204f402c13d1d9f080f84c7c2c3e1943babe0287ff8f81c0eecf80a1ffe07d81f0387d987ff81e307c0e1e36090c051a02d5813d00b0404391da28d6ac4254eefe7c0284b103b301df00f2804f4778f0491465faf739147c0523029201db41dbc078303c283cf80fa60fbf03caaf7ad0b4c0b5e02d681f591f5e84f402c13dc29ef3213c478f885aa1de807d69ee781f590b5404f402c1046147768a5ff43d821458145e0518030d81f1d0f7a84c8027721c391c3c86dd06df01b703f9440c609e8ef4209e63dc903b301df00f28ef1e7b883dc1423381d900f08ef1e10fe0765779317977ad33d6c1e498f6f10f0e07d1778f3d9643c101e780fb605821eda0e731768cab8a0b4c0b5e02d681f551f5c9a990c8805e5c322e86264bcc814580a30061b03e321ef17b2e3da0427a8dac47afcf0551b7c0708070f0dac41ebe853802640f43c8c14152deb6c10010920bbc74234011a408d6077e078f016087a3c39cc45af016b40f14878b5eb88dfe1145e051803c0a1e017afe3d6d7a8705ce427a83bfd2f7039d84b7301b1d0d908685034381af80d7a358c0b1f1aeb828b0146c0a381ae731133703782b077a03c881f79de3c6a64322025ff4d66a6b78313c18187aae877d03d581e4d0a3405ab021c88231099009af026b0eee1bfe417397aa285d903c803cbd0a34f42e7a9ebd100f2d3d4c5c73216ac7974f5290b56f5267a90077c7315051a7a5107935e6b216987688718e0b9c8cbe43030f4cd0bb20629031501e407a280caf46cfa1b45357886850344821b9c04cf4b10f0c3d1003cb2f3590b4c3bcf6dbf3d214243014680b563d251e4908ae9ccc41001092084680234b8419cc521df179ac85a677a705ce45d781760776686061c73216980b563b441e5d05a602d58ab8d768c3cbe0b56dcb20a58220e42a62e294fe54abe91b3e929673af3ceb79b70fff02a683b7c0ee2078603c401e800fa407e503f323f3c0fd43cf7425881e590b56f3660ace05821e6ca16ac0b4c07965e7601474741e36cf427abbb09de7b9da9de3010010b9cb8184259812d0096a8106197ca0d15c3e0189d79ba06664a5d1fd9865f2198106f4ef1879b0858269a73cd6477f3818820021739197c8fff02b38f1e10ce406601e4ea2078096404b3025a012d4096c0ece03be83cfc0f4c07a743d48174c092085821b4801e6179600793428d010e4418eb7611be5214a40d0a049846b7815c9b93cf2b80a3a80ea0a2c0a2f028c01e6d0f3485381e5287f283e9edc16197e86da436f21b6c1b7c0e3e03ae04034e4c4f2650b003bf2461f22c187ff8f2540eec078d78f93c7e1e4821609cf6414686fecf0da0800849042c10e3c878f48468023481e30708039cc43be22d780b5a078a43c5ade8d0c880a7f6d2b0eef078f0160871e410e71de23bbd9e3823bbc1e3c07a907e78f0690b0438f277f13c6d42c00efc1df9410010b9c8cbe47ff8f0d40ccc86d4436b236b90d0a0689034501a380d8e0688035c8f0fd096404b3025a012d4096c0ece03be83cfc0f4c07a742c10189d366685720fdb01e6108a837275dea0217c0f26851d0fe2280e93cba0a2f028c01e6d6e0a1e6a0920bc3a424b0160877f0189e0b043c1a5cf60439d19ec1469e0dc30b80a543c2f5e1621e300f4cf06a1ffe078d03d3bc1a820021739784c84b3025a81600a5ac10010920bc1a4234011a4092c39cc5c2001df10b5a3c140f1711d56f8f05821cf60de440c4ea3087149376a77db0cbe42c10e7b077e03bf21ce62e3c816bc3bf81deb0189d0d8e86c84364a1a140d0e0689036a01af40da206665c1ca100109208468023581e290c626bae197c8c2e030b01999467aa53e21cf040050a605ce865f21acd2cc41ad6173c86de037981c141c5e07490b1e2ef7d73ac84820265817ec232292ff091b0b9e436f01c140e92163c5ceb2178d099640ca751ee62a0d82a30b0d8704f422e105821da3016a83c541609da341dc40f1007d007e70160875e2e83e0edc077802c1398a82c0b9ec827a386d8360a1b110d0a068c0345b8fa834001819cd3cde686f2ab7930230ade28231413b9113e061b1101917082d538d3956a01a000c0ca436080085ce47ff8ede90a9c0a9e02a801f940fcc8fce03f481ec50c0c0cbe5dc621a0c766407e15da70a7240ad086b3435a21ad545828685034381a24187e06d4035e81b240ccc910f4335019b02c6cee116ac2b9da02d50db3d0fc285471b923b34865f215a10d6686b55160a1a140d120c3f036a01b24b6f4ed8576e2bb6d43c601e380f203b46030305e35ce641ed876a80606160bb9cc82e7232f92d2a3b6545d703078183e06062d9917255dae01fec55c6eb061ffe07fc03fe81e342d903dba1ffe3b584b92aed31daac3ffc76a211815da307fd87ff83db90f6ced1a0ff407fb08c087b69da4aa860847c1fe80ff616c70f6d2bed150c0da75b574ed110c0ce7b276808a3e03c181e75d574eb0075e639d403030eccc0a3a37241b6fa151c76683abb03d0bac2827b3b25828f0dc906df6371c1b8fa36f80e40073c03ae0ebe469ac3abb1b80213d9d7dc13d457da2a181ceda953c0de286f24379a1b6c0dba0dbe03720373c0dec06fb0391839b80ea60ebf03988d655758684014248a2e79197e85b402e52170016fe049a422e019a108ea2c164b3c8d9f80b3c059c0209a178d099a217a6e383ac46e3f06f1437aa1b6c0dc4074703acb6e19d68aebc1752240360a3a3aeb0fe5210f875881b7a0b681fca436d21b790db60dbe03a1017290b800b7f0248a32fd1bde06fc03ae0dcc509348668423a8e78d0aea1fca436d21b6c0de207366b633aca434001e857576854b034081a09d5c4eb150cfc054b034081a09d594eaedd61436f80c46dbe6752a1fb60c0ce7320c1c0f1e03d481f6c1ffceaea0b68ea427314ba862d830cbf5d5a0eac90f3aea4e197e87d275273aab1cea228f80f0607dc07df01819cc541245197e885f1d4b228f80a48078303ee03ef81f5e860602d484604436436f043d821f1d113e37fc4fe5284b03874ea4865fc18180b52e73273a886685b40075c83033a7b8b60a1b050d888685034601a380d1610e71d3e84618360a1b110d0a068c034701a2c21ce04615bc20462976581149bbd4e7b074e6878c03d301f600fca07fa03fdb98a9d3621d940ed0076e03b881de00ef6e62a74ca8a3e03c181e740fa407dc07df398a9d2f218381e3c07a903ed83f3c1ffce62a080085ce5d1622078096404b3025a012d4096c077d03ce03cfc0f5007ab03d601e910a3a3a4b02d4ba489d248e7d43cc41155bf141a0040748a2f03cda1574747c36df427a81e6108aadf2210be1fca4b59815ad3fb006dc43cc21ad5458286dd029c013200d12061b0387013c11a3e089f08c3040042e72e8390a9a0a9e054f81e180f4007d007e701fa40fd407e35d0da14580d0005a969a73a0f1cf5213d40f6286201b8f21ae90d768685034381b1c0daa8aee10beddb273ec8b9e465fa18a00c5a0c5e03c881f780ffc07f94340016a4230221b21c69a1ee91f3e8516028c01f1511de37cc50d6ae1a038b4e7c9ce6413d46df61fca73d539ed1a6c8d360731485a90f1705a91f5d0eee03bcb6d78248abb786dbeb6e21b8e0247961f8126a09228cbf4333816d46e5485c0024d214c1bfdc953da6b4e75473a8b75a2dccdac62350e2ca6d3e13520a92da5a0a92100d43ad21d710ebc86db06df01b89b89ce6250cfc05490806a1d690eb8875e436d836f80dc406f1036f01be40b0205ce465f2e6e50c52062a6801040042482e67108d004690235011ac125c077e03c381e380806040702490d9c909e838400fe5077c9c4d014686eb2b99b1c7d24ca80c4c862743428dc440d82887a72f2e6660a3411a8710504f3732f051a6ff5398a43cf01f4473220794428d38af8fe50247d57da37641b808e3d808d8c6d6714ce5de70ceb8d202c08e60472f4877e03cf01ea9cbf41e1c0fa207e8027a08c08711810e771273978427a38e68279b9539cb08db38080085ce4230a114808a8377a1cb221a140d8e062650c2a18741b5e85dc43460dbac0d34e552080086840697b9548200233fc2ce2a835036a236bd0d0a068c034701a6808c28452022a0e05440fc10017236885f0219021b8723c081f434221a190d10868b434281a1c0d12068c035381b1c0d4a06aa036b01b100a3a04904248a1739197cb91f451f814800a4205221c54a13d46dbea95d176f09f486d283682024d2dd90123e891e43e321ef108d8047a0240828b86cee050b5ac20fae8b38b7958248224b80a3ae3a20800849042e72e3ed08d004690235011ac125c04030203812480a3a36601181015b10ad6855e02ee21b050d868685034481ac40d7806c7036b015552ce20627431329495ace41a01c51c1a380d66056c5c5b056b8517814600f8c90310f790684434421a2d461a8685034481a300d8e06d60362379482002e35c24841739197c8c1e060f81e380c4a86c94365a6aed0d12068c043701ad40d22238d0ad904680234811a808d6e2b20d0088060b9c8cbe4314818a80cc8079003d681fac09e838bf428b015080b0238c31c590caf842f819586e5ab8bd195f38b75c1790e78368a1a240d920626427a818803dcc1609c59c100108c4b81708c3065946cfa1b450d0ae02a70d686ae5bd2b87682018101c0924d9ca1ebe96a5022a84ea9c4610e7881a0e3e91c6934682002e268712686b543448347c08c28452110b081f834221a2d0d0a068c035981b1c0d889c320b9cb6ef1b72815ad08c4855e08bb868e834221a210d16a2f8434281a240d1806c7036b01b110c2c1b250d968689034601a540d22e1b6092086c949ef81a24093086956d3d06ae46afa1ac10d0a0689034501a100d2a069002452e13c245c1241197c85202e6306db0e6d384b4248232f9147e052003c101e5109e80680028d0150d0d5c8d5f435821a140d12068a034201a540d2011a81ac0a122d0b020400423121185105e554e080084905c1f211a008d2078e03c801df16b5804f4708105826e05051a1c0904889c1c215040a340f2f02c123a592d81abb82e7232f9704e8629031503cbd09e8382c48d421a110d0a0d9f0cb305811c0421a140cb2b80a0da305ce465f2e065183c0c1f0797213d0087205820312a1b253576868909979aec827a01a01c0b41061b7bc1609100c124109308581212f06944697284300d0a068c03698196d420c83d60d120d1f6ee10400424821a380d2804624230a122d0914849c041781090094c43a60a7059ba08ea12926f5237e6477d077c45af37cd9bf9017390d1692a52dd105ce434221a2d0d0a068c03638367c0d88065a432da83b40bca49be0b9c8b9f02af0dc442b5c188009d296674352a4954b38c1a002c3e86c7436421b250d0a0687034481a100d9c06cd034a81b4423aa065a4b0c865b9bd5878a8264014e028941a500d66dba60c40599e080084905bdb8196d1b3e86d3499da1a140d180470046f01a101a5e0d2e040fa59d424c410010920863103198849424a892a50998247cc25288470046f128a9bd481601bd4416010e94196d0c6206334cc90685034211a89916016a00c4ea530032d2367d0d0a06c1036a37948363a1b2d0d0a068c0348b7708313ade4865f4de39bc8cde38953432f90d1ca2c82d4905ce43132189d0c385bae0dac8daf434481a300d10069a6efd06c3436221a240d18069903458100109208447022317268200212410d8686c4434481a300d32068b024c2425c40fc118908c284470223172a82002dd9c2e741b780e721fca0b63054e054f01541bb1c1471b47418186ebcdd5e1a5ea0ba4342a0b182b4a1acd0d0a06d40b38814680b564c8609208cbe43cb21a000fc085694359a1ad10d6aa2c1434281a1c0d120d2f036a01af41a3e06c90231211850c4e9fca436f236f8187c04540333212610cd2066c03350126c0938373342c8016d03f0c12451bdedb621bde074403ae0dac888ccdacdb67c14680c0cd34e197e874403ae1b38822a011852d0edb7a0e848744436d836f80dec06f36e0304550310057e837b237bd0df286db06df01b881d5c074903af36e1837881be5b80c17390d6686b5435b21a140d12068a036081b240da405dc494206269b67a40c52ce6403609e8d87616bcdad208028491448f2247d4b2edaaa0dbc96736ded073102c3b5958212881f836d21b850db606e2075701d29b70cdb1c230c10010ad8856b420c166d941aa1855186c10010916856c420d209b8200215b145c815ae0b609f4a0b5c108f6d592ede6af70cbe435d01b500ccc85be061f0afe9334049a8200212410816040c022001104125e04f36d7b2ede6af3068e4348a1a140d1806c1036a01b2d0c341a391a3e86914b5221a140d12068c036081ad40d968cda08c0868e4348a1a140d1806c1036a01b2c2ce2861a6d12247e5dbcca666b4417320c4e8626430b10d2832eadaa432f419756d4a197a08ead65e173c8cbf432681939ac1c2e79197e863a031c0178d0c9819a26b00134e08f8122a1d5c8759436d81b880db406f6037aa5b595f6900d861f296c837b237bd0db60dbe6d1b1080499e36869b45091f838203ab80e929f264b9e12460922a17e023a849a820021739096804b5412527d21b3a891e86df01b78fe5412450b6a05ca42e00126908ea2eda565505ce5b3884fb8248a120022c0948a09e6d9c20bd013f66cd4077c5ad6094f90a340616233f3662433f040350eb8abed06df01e2d4a6aceee6cc006804a7d05ce45cf81790133c058103400d7400b9c8cbf47ff8159c6c3e85401b16215440aa405e902f302f3c0f14862743c4a1b1d0d9086c942da01a140d0e0689036a01aa01afc06d8034a827f80b64066e128901e01210a877c4477819c8123e86f1437921b6c0dba075a0737019a10c7c16660a34077c529aa36f80c2c0627436421a1c0d7a161b03c521e250b68d7aa6c38077c421cb5af82e724ca86c1223bf5134082c048cea1d2027a8196d0cb48eff42f28443d0d8e8685034e81a9008aa48c20f12b5fa03c52d8010d908687035e84bbd0c6c2c7e0b9c8cbe4841018990c4e8c3e6b370b9e42da0d7a91b7c06de037981d241d5e111650bf0d3580bc6908f031c019750c98984e09228def03a2017290b7835e008410484c42ca35d31dff04914363a1b250d0a068906b781ae80d6a0572083e015a11dfe855d027a81e2d5dbc583e0922885f1ad021b250d120695035a8121c0ef89fca436d21b790ad8856b436d836f80aa20552037881cd80e840def03c521e250b6805ca42ae81e2d0b80049a423a82cb90b3c123a0ef884875ad5a1509ac541a510d2a8696434281a240d1406c1036481ad9386412456b0e32fe0c4c8627484108cf4187c42160bca0666458faa50436a4126911fe104e09228cbf46f781d100eb8111942e6216d40b6cd6160c8c0abf0b371671436a24bed09542dbc16dc111a0935064a0bb905e34637866888d4048a8200a2e79099804cb12e305e3994c816040d0033f65aaf8d5cd0f3835601f5d040042e72d591096604b4025a812d81d9c077d03d401eac0f4885a9101d21505012cd3556ac204f36a8b05a90fc705a969ab04014248a32fd54302bed12a78d3590de286f3436d836f80dec06fd073781d840e62074408a121269090205c00da18172912bc85b51a8186688248ad474093486f646f7237bd0df086f9436d81b741b7c06e0037101bc41c7c073003a101c381cfe06de038481d78123e891e5a6b023b869b034d91a6bacee80b6805ca42e6abff80a98a1c902d481dd00f1617320f6b0401465fa85f91b7c0dfe039881d100eb8076308a12d3d85ebe85441a6baa8604a9e048102e00d35912bc85ca4378a16d40db6066847378d3f4437688ae02318104d11dcd3e6173c8c9f033ea2ff82d2c2e790bc6855a4461040145cf232fd0b683440187e098e94cd085ca448f2297c19bc05c00378a1bc90de886db036e81b800e6607470380839b80e0c058b02cb2bc69107e0558433105a90ff105a91fdd05a90fdb107a080334061a1f34c1820021739197c854e054f01f401f9c05685160a1acd0d6a86b6434281a240d1406d4036481b48fab410010b9c8cbe5a5521538153c07d007e7015a10d6686b5435b21a140d12068a036a01b240da4065b432d213cc45829f530c4f345c43b6013cc691087d442da0d11c08028491424d21bd91bdc8def436d81b741b7c06f103a101c381cfe06de048fa24790b9488ee023d0104d2086048307d72c6015ffc2dee430d9bbb83ea216d068f2a17e531d236f80a880708070f01d100ea205ca42e0086e45bdc3eba08028491424d21bd91bdc8def437c21b6c0dba0dbe037001bc40e84070e073f81b780e12091f448f2172909ac08ee0209a120c0852042c07d72bff809dab7ba09228cbf5a24223bc123e86f14379a1b6c1b7c06f603ad01269688085b50334219c86894878e4d6704f3137185ce8279b44390bf298e91b7c0a5f4cd104005203a100d711499a10a5c98ea0a820540028c028bc682604004248a1739197cb41d42a702a781f9c07be43e4215a1205410314359a1ad545828dbe034281a240c360def036a01b2409348627429c8c94827ca1ec6080084905203a11a008d6078e0201812485c44b29b4a7d049143de21f1920628dbe06f781c800934853902a6214b84cd085b40fa905ce465f217640c52062a03bc81e40195e86d1436921a240d140d1f036481ad809e89c3e0b9c8cbe59588cf890bb205da0314818a80ef207f45571832bd1b3e86d2434281a280d0806b6027a097ecd5e410010b9cb32619eb212cc096804b5025b03b380f3807a80e31a03a8279810010b9c8cbe59a20ced45bac33bd42a702a781f9c07e143f1a15a135b206b3435b2189d0d0a068a036a01b480cb6865a4335203b96fa2a4344a6094da0b081142512ba595122ca96f6197eaa1815f68ce7c2284a0e506df01bcc123e891e52d021bd90db6074202e6a173116fe066845b701dc80fc02adb474b04004200a12450b9cb345436d81bc40e080e3e072f0247d123c846c023d0120409080483024d237b91bde86f8436e836f80dc00703039301ce00dbc073403970104d0b140414023b01070107e083e19ba215380aa007e143df216a93524901d55a805aa03b983dfd0fd8a1d219a78153108008b9e465f232fd230604d242f1a159409862ed60b4f217100ce005a14334219080ce4065843190a0d40ccc881f487381b5508a40abe034381a3421441510173c918310c5213490bc684ce42f5817b00a784bae667212460922876c03e801f6855c407d55993accd8123c86f1436d81bd80dfa32cf093504014248a12040906049a437b237bd0db60dbe037881b78123e84134236011d933d4645d6fa4100509228cbf42a081460145e32f1197821db00fa007da157101ef10f8c903146df037bc1bfc0708070f01c800e78075c08a121269659e0480029c8b7d1123c854c4378a1bc90a5c06db036e819a14cd086da038b01b8c0b822f385969025790aec0574044f84c082cceadee4209a186cf0fc79c17e1c1001092285ce596d21538153c0fce03f0a1ef90f9085aa0818a40a80ad08dbe1160a37bc0c36049a429c8c9482eec1ec60922b2bc46df037bc1bfc049a59678b759203c10052cc88476201f040145cf212040b80091e52faa1bc50db607250399839bc0eaa058a02d121800657c842b0acb095e4875af828200a1b780de6091f448f2901d5bac848302420104d08ec1eee0800849042068103808d0046b024b024b80f1c079002018101c0924049403c5216a86534854102a0028bc5c12a510524b07818279a4678200212416504840d0207024b80f1c079003400ca140b023286027a087486512a52d64bb078b56c6094c032d494b593ec94d51b7c252d2285323943400160464ecae9b08a1236f80dbc06f303950247d6456247a64e804f464c90491428c028bc0f888f9e4818a36f81bde0720039e0450909348583029c815310a5cc0ca55f486d1434481b240c4c8620192487b98200a450941ca0dbe037801bcc0e4e072a048fa2479642294ba099004d24824a36f80e100e1e0390013b9232e15321fbe858308a1282651b7c06de037701bc00de60727039508111123e891e59088140423ccc81c22848dbe036f01bb80de006f3039201c9c0e54091f448f2c8ad910416a0d6cc1005092288ee10bf0104d0934842d037b22b790db60595425104014248ac85964220413423ca23fc0934915a4280a044990881005173c84134216adab8200a1040107e1774056f215990902048412d0283c4bb34100509228aff02c1816145ff0091f448f2c7dd09020483024d237bd1b7c06de12e28413988d2c5d1636231d910b80c770411604014248a32fd638484ab047f898b14c74854c466f838f91c7e86db036e81b680dcc06ed0209a85d0107c138e09228480029c12f282a2014b00802849158e30c709095808ff18dba1b6c0db406f60209a20f840888dbe039001cf00e88965e0922848002640815c24d410050922849a437b237b90db606dd03760377c08f28410090b073a03a12f7a87d721f550d0005a84cf5040144770c67111fe30fc4209a16540db486dc4370a1b6c0dba06e2038201ca00e4c074a05cf2ac080bc6856655df04014248a12690dec8dee46f7a1be10df286db036e836f80dc006e20382038f80e840ddf0387039fc0dbc1043038481d780826a5fa02148c5d42332153209208cbe4290014841f5c87c64340019200c4c850b48b406c798b18cbf8248a32fd62c2b10d17af812690dec8dee437ca1b6c0dba06e2071f01d081cfe075e02a6214f05ffc6ce209228b9e465fa188c627a84ac0255812a8628cb11102e521d090e8686db036e81b680e0e070d074f81c6436a204d60276a14c513be8bff0333862185cf232fd0c46054c5316238f90cce06db0383a12f8200a12450c46049a437b237b90df086db036e81b800e080e3e039d01d080dd00ddf038701c741cfe0750038481358623e054c429c014f0090a842913312ac08310c32fd0a882f38173aa59b02e5413d05eb82fc31811a151061f207d4034003f798324c0a55e709b51481a073a865fa23bc620aa17e587e236f80ce0071a0a630491424d21bd91bdc86db036e81c600e840e7f609304914256094450bf412450a580a5f1851a23b861b430ef024d285f91b7c99a208028b9e437b237bd0df086db06df01b800e50073603a901b780e6807490209a162c085a2eee056fa16590bd831fe08028491465fa17100b2a30bd024d21bd91bdc8def437ca1b6c0dba0dbe037101ca00ea0075603b101b782086075e0209a19a1085a30a8056fa19f522ba195208028b9e4240023fc42fc841346df01b690db8875103b1883350db606dd039401d586150067d432a2180022ba2b7e173c862303112457417fc2b7e0802849145cf2188c610caf38439d21ced0e78873d436d81b741b7c06e0037b01c1c0e4a07290377037380e180e9e024d226b808f2a174047f820f8107ec1b60802849145cf2188c60d284ac047f899a10b948dbe03a121d0d0dbc0727039501b6c0dba0413438381c2c0e9c041c041f020fc135c04e2430ca17740bd6bc920922849a437b21b6c0dd899a609228cbf5822012690dec8dee46f7a1b6c0dba0dbe038c01ce80e840e7f182481fb15b142f3802e52170d0ce406670298a40c45ee623bf4d57a1cb865fa23bc0a62866702da96848248a12b011fe303a50bf223bc1b7c071a03a206cdc298cc0c536a2852e036d21b790db60dbe039d0bce133441005605205ca43a121d110db60dbe036d3017865fa19c05e708531439f21b8838dc10050922b01602a6238f90e4086db06df01b680dec049a447f89700209c12450a6404ab024d21bd91bdc8def436d81b741b7c06ec039d01d080e3a0e7f17ff017295ffa88ef03400c0010a4c3dfa5e2e85181efd259d197f0cbf42dda199c0a7c90314cd304914378a1bc90de686f4436d81b741b7c06e0036d0373c0dec06fd038381c340e200716039281ccc1cde0747074f81d540eb40761037181b980e160714038c839b80e76074b03a981c800e880706039581269094a2fc002c5813cc5f94054c429dafc482a20bf145e7005ca50dcafc497a60bf050f3806805bf507725f03040145cf232fd090205c002e52be2d5ebe85b50da1819a14aa4afa04c8c8104d11dc0aaf17d40178d44609194044f2be990bd8135222ba056215bf0b9e42f1a88c1098004e1030605f38200a2e79135c045b4208096fd0ac6044e064f819400b4485e3427c0164c0b280592056fa17b80bd6050602710531865fa16284beaaf3802dda16890a98866702b1014e4329c162c09e62f6317bca14ec4372054c579c05ca97ae0bdc80a98853907ef0bd15145e1f2a0b9c8cbe42a20bce00b94a66842de017040a5c09ef0c2e8ba685e8a8518051787bb97a60bd705ebe87d45ebb262c42daa63a82a22f5b83402cb487ef0bd150a840cbf578a0bc680cd0af4142e08108411fe095e43d9a227c0c406a22197e853b10dc864640a9885ca43382f419774a14940a8807d45e7d04014209a23b979741a005e6e2f381334219a40a5cbb8e4b1832fe08028cbf578a0bc680cd085c11791a646408268aaf02cc2bc9c18fe852c02810227821042e790bba05ec02b30adf978ba1ecd5e048620022a812003510895e4210845b865fa33780ce02cbe0f668620097a86268200a32fd11de08ee04f78104d11fe2efd0298a199c0cd206700c2e817290b7821b917810bc003f6c1f290a661ece0f9487b343242c198200a188c14be20cd501aa99a10b8204590215810a80b2a0adf4288845740ca89726173c8aaf02b702ab8524a178e0922854c425706d0c0fa82d8a480f2d8a133224ca84d008616270f0491424c8126c0d00bb2a0922893f025181285769c2e790bd605f009a9091f437921bcd0dba0dbe037d81d103da8129221ce5a5a09228cbf56f5214940a88093f0251814b40a6004a113380247d0de286f24379a1bd10dea86db036e836f80dc006e2036d0373c0dec070d038801c580e58073303a381d680dc606fb03918397c1cdc0753037501cc40e88070603ac827bc0cd0867202b3ae9782c18fdf860f0184020ec3dbe1ffe2e674f6a01ff00ffa077603c681e9c0fb207e603e0a13cc0b042e5847ff819580b5407f142b98aaa10920ae740dcd8b9d50c360626517c01b1d0d9690e7034281a301a5e06912d2f21b00803040145cf2188c0b1285864232222bc0826855902cca15e9084085f018ff0fff02c58b9480ff807fd03bb01e340f4e07d903f301fd90f8284f302c1016a40b9c851811dfa2e7c48208c2e4cc90cbf5327a172915fe0679033d8b7bc5be02dd60279810010920ae401719a10280816092f03bca4078200217390a9c05db03e803f380fd207e343df267f442ca85180617216296fa2b8a90f04079c03ed01f740faa87bc428c191782002b8710b082e2103d08b88d08068e96474a878e5c1305ce42ed01fd10f888518427d040150d8017395c2485da03c801fd10f7297e342a999fd8200ab7e8521a2e034289a12080826841411d2a100109208468023581e010a30919e080084905203a11a008d6040303c0a1e01145c919e080085ce4259812d0096a07a8372b07a407d701fe00f16901e42f02e7a4f92b05a0fb416a507afa1154b33ca71d54942d8616c42b7505bac847502db0247d2ed086f1437921b6c0dba0733037d81c8c1cdc075302c5a19682d4816a83f84b7000922adc942500247d0de286f3436d836f80eb407205b832dc742c1ad8a932b017350a988742436d81d696db4b6d82a6411d40b6c091f4378a1bcd0db60dbe073f01d104b9096ee0802849156cb8247d123c84730250011d45b3c29444216ada882b822b790bda1572173cad8a42c1844651b7c072a03a4815c115bc85ed2c210cbf4821a14e81b7c066843a001d112e441bc50de6a65e436d836f80b060e7e03a2097204b7685b65b15078a42d4078b83f6216a03f6c3ffc0b521fda08028fff150c0afb45912848302420b3d85a52054c42990b5b00ff807fd03bb01e340f4e07d903f301f31145e2d6e0209a953d532c13cc0b04b52e197ead5042398247d0de486f3436e836f80df60e6e03a20b5515ab685b802db019a10cf4b3ba080284a442e5210780b40059e05972cee865fab2cd5916067a0cd10cbf55618ae090cd085b8574d0cbf42398247d0de286f2437a21b6c0dba06e0038e01d540df60e6e075f81c180e562d37029f219e80aceb2ce197e8fff029e019a15a5a2c9e55fc016a8094885b90fe30fff16950b4903f8cafcd600c1c81557a8dbe023981bcc48fc32fd1ffe0532167da105008e6091f4378a1bc90db606dd038e01ccc1cde0761037d816285a180f6e429e019a10fdc85ba022584a485cf232fd09c813d6429f219c80cf4067c02d0a15880bc685e410e90b2dd4b04863103238658865faab0c5766066855f42b82839821cc50db60dbe036d01bd80de625a0123f1d7842c18b330197e862303342ae090b700473048fa1bc50de486f3437a21b6c0dba0dbe037001c400df6074e03a983afc0e88072b027c012910b94844a0b2482cfc55ec061a03200671865fa199c0a782ac342398247d0de286f3437a21b6c1b7c06e0038101ccc1cde25bb4383059f10ac4056d026704d3865f219992680823e27a81ec6197eac9e4333814f055868473048fa1bcd1b7c2aa8532f296ed15fe05b615710ab5055c62c1742790718c55cc5e36197e8fff03342ae0908e6091f437921bcd0de886dd06df01b800df60e6e075f81cc40e0c2c8b1600aa65932f216e0b43432fd0c46091e4378a1bc90de686f4436d81b741b7c06e006e781c1c0e1a0710038e01ccc1cde0755037d81c8c1cdc0753075f81c800e620744038301cac0a988532160aa997915fe2c3c162e819a1570485b802398129108960448162b8587865fa199c0cf825bb42d1a16d82c541005173c8cbf43342ae090b7004100239811680948841e02250107409ac2c3d02d22abd815be858a42f1a16650bfa05fa031f0277813dea1d60ada135208028b9e465fa188c0c84067a0334219a40b7005ca42de01674167c2c2642398129108960448020f0161d15beaaf6411b2bac05cf2b05855c42ad415718ae15173c85dd0329a14e0582e84f20310099cc65f416a83da411d50cb42e79197e8fff03fe01ff40eec078d03d381f640fcc05aa03f8a11d45808867a0334216e55c343ffc5802853c5541040145cf232fd0cd0ab8242dc812915654041d2c350401420e8464409a48a1f0ca70b9e42dc8aca8155e05e342b12b9183ad295890db604830378891e8200a2e790c462bc0048f21bc50de486f3437a21b6c0dba0dbe037001b680dc8071c0399839bc1cfc0e6e039881cac0826856302e1016890b14847502dc8aca80bc6865102fd818040a7c8adf42b822179115e05560b110401424181210082686da436e21b6c0dba0704038e81d580a7cab020ca70401475f23afd0db606dd036d01bc8826c16e057202ba6048f21bc94252ae8e0802848302d0296a8200a2e790de286f2437a299790db606dd03700160c0db4072303958104d0ac62af602f1a15700bf62b7e173c8475048fa1bc90de886dd0370039b81d7e070615950178d0bf6060109a70401465faac94123c86f1437921bcd0de886db036e836f80dc006da038381c340e20071c0396039bc1cfc0e9f03ad01bec0e02071403918397c1cdc0ebf037501cc40e0c0413433422e791ffe056715aa016a80fe2847502dc8aca80bc6856402e105a58200a2e790c4605b8132f2ad14094884751511a1590085605e34232046a85588161e0802849145cf2188c127c2b28026b0acc0544685640215810b80bc6862104ef014f94b9689ef431e819c50be0141e56542199431f016650ce28aef0ab711aa031e05998311811300892161e08028491465fa3ffc090604840209a95880db486dc436f2953c0cd086db036e836f80cd206e9037881c000e0807220394039780e840752075f01c740e5a091f429f211d00940093e1580aa658265105282e5244650b780b3f057f8aba90b06abc60b9c8cbe4314818a832c42e7923540adf42f6017ad093cabb92354060c15bf0b9e42f1a15700c122b7e55a82ae215718ab950b541f8638c604f355c305aa0fe905aa0fab0b9e556d0178d0c802adb48b3219782d507ec82f2046a855882ad354eda13b0232416a83f942e795596868503638189d0c28212742f904d282e7232f90d8206d402ee219990c389afa185e5a7a173c8cbf553b019e80bc685e455750401471f24144390432fd553c091e4378a1bcd0db60dbe0399839bc0e40074402a6214f00cf805a342c52aaa10b6c172a1ffe07fc03fe81dd80f1a07a703ec81f981edc84f2230b04014248a17391ffe048302420104d0db4a54f036d8a9910de20e3e03a102cfc123e854c423a012800a7805ca07b721ff00ffa07a703ec81f980fe287c143e6213c80a30063503100160443a40626432c21b1d0c8e45de0802849147ff8327c54b22a6442b20104d0db486db037881d08123e891e425002cfc0b9405aa0fe30401465faa88d0db606f1071f024790a988483033e0a8cc209c1005197e847512a78247d082686f14379a120c0ac806db06df039bc0e4011250b4b040145cf232fd537029c514ee8a83d54302a2a15162199c0c9a065d432e217b00bc6a5e702fe015310cf82a330209a120d28d41b711b7ea54f036e81b800e7007352cf529cf550e25b18200a3ab90eb286db037101b680dea4136080286da0399839bc0826858a024185a485cf21938501c29fe0bc7074743a4a1d290db60dbe037101bc41bde06e14b6b0fff03fb2a7e4539eaa0654fb83ffc52d6a97953df0b9e47ff8a7f053fc05e343a3a1b6c0de2a7c618de29030cb90fff1407096bd4f8c32fd0ccea7d20eb286e2037aa9f194f483ffc53dc091f423a8169c3f8c32fd0de6a5af46df019e889ac2e791ffe05dd03260979c0a9885a703f8a11d4123e86f1529327e68248a12813e9c10050c460587439821cc90db606e0036d039f80e8a041350bf85ca865fa19a152ae875c54a8a36f8821c1f850b4e1f8e4f82a9b851cb0473048fa1bd50dc4075902398247d0de286f4436d81b800e8e07064f93040154c1a104008e6091f4378a1bc90de686f5436d81b741b7c06e206e7839f80e8e075a037d83afc0dd40720039881d100eb2054c532f2a64109228cbf43338a3d10c98053c12dda967009440b6f14c8a11742324188c2c3c2e79197e866842dc012912ca4298814c305e38637843c8338c97210c9c259c2cf30cbf54858a5ed0cce28f443260993108e89f4e5240a97752810638031da957865faa5bd2086848406df01d000e88075c2d19295114aba16e14b3c16f52fc444485cf4104d0b9491050db5295f4241844100c10292542e521b800e82170e08028413436d21b850db606e2038203ab946a432fd4fe68668423a81d694a2e247e197e8474048fa1bc50de486db036e81c400eb40714027c019a10c7214160802841349808485834286bc8200a32fd123c86f14379a1bd50db60dbe037101b680e660e6f073f01d680e8807590209a19a10b7005ca42e1a1938524e865c431c058a8327015902d2410051b7e07060209a1334269c2e790bc6a7e343a3a1d210e92874a42dc01b6c0dba0dbe037101bc40e840e7f06f781b84123ea600123d05ce45d79af585cf2177451e827e34637816e05206260f0cb9280e0879019c52d060ebe475fa1d810db606dd06df01bd80eaa06f212e88a04048fc1245197e8667130ca19e80cf2054c439021c851b7c06e2037981d18123e84a00b950fff03fe01ff40eec078d03d381f640fcc04f3146a815311c7c8720436d836f80e8ea0d20a64a34e0e949f260802849147ff89f4d08d80473023a0128008ea07c143f8aa1f50e8e874843a4a1d290db606dd06df01b880de20752075701c740eac0def0370824790826847a12d001084090407f643e6228b80b020b9e465faa2950bba28a8433d252893f9a195418dea00a197ea89b4321019e80caaa7f3429f217d00cd204e4508d049042e7232f9197e8fff032e2317c0c8286670334814f909c8099e0c88097fd353e06664324818700cec283742ee21a240aa40699034d835fc093085b3141f84a9865fa16044fe8866703348a0890be8286150e925cb0a7d108f0200a19751d5c875843aca1b6c0dc006e2036d037780dec0706037a8104d123c848212d0097e8269c10051ffe0642064f019380f988a2e14290104d0db486dc436d81b740de20ddf4cc70421141a236f80e3c053e42720a118123c86f4437aa1b800dc49f2e08f40cbe54190a0dd0d1206c9036b1be282c8a1af10d7a8685034381a102e5486b44b61069e0355a1ca94178cbe838283abd3e4c32f9505a972d434428b2917c4100109209715040fa12e409a29721069fa12610d12045435270b9e42f1a31bc5004a80e0879019c52d060ebe475fa1d810db606dd06df01bd80eaa06f20821824794b40195608028eae43aca1b6c0dc406da03aa81bd40826891e42418120832ac10051ffe252c52d7896a01b7c091e4209a1d800906067143fb218503532189e4fd20b9e465fa19a14fc6875a43ae217740db60dbe03a9178e87ff814f023023dba0deaa7c3437107598200a32fd0cd0875a43ada1d710db606dd06df01bc40eac06de0821894b1123ca52e0cab091f4378a1bd10dea86db037001b880e8e070603ac82e79211e2516032ea134d0c02178e197e867a4b6304004200a1739173c8fff13590247d0de286f24379a1bd10db606dd06df01b800db406e406e781c401cfc074703ad01bec0e280753075f81c800e88070602a629ce10a8205400517814604efc07fc03fe81dd80f1a07a703ec81f980f9887c1429c03db90b0416e613c0212e012fc04be02f1a104d0be8042102ee24f590c2c0627436428bd90d0e0415447304d242870503932f22bfc197e8a2f028c09d54094885ca52dda19f04ed4276e47cf21f110a7027661fbf05ce53a009d69175e9baa0f8c87bc429c01f5108028b9e42c20112c2c86045c02e1a104d0bc6848302658159042f410010b9ca74e42a702a79364432fd0b7005b60334214e809f0164c0f7704a45203a100109208b9e4234011ac4a7c878043c0a1790422485e34304a496820021739096604b4025a81e700f501e07372b040042e723ffc4e5484b3025a012d4096c0ece03be81e700f4e87a803d5a03a93940160535c4997915fe04f30200217394e3a854e054f01f401f9c07e94d9105ce465f29c350c52077903c80196d0da286d2434481a281a3e06c9035b018994a886af24e169bae466c189e09208cbe451f814880ed8078203ed09bb00948a5bb422201f5115dc0671462f8196d1b3e86d04368a1b490d0a0687034481a280d0806c1035181b240d6c10e7119b09be85b787d49374a1e39203c1739197ea6e142dc019a10ce423bf45cfa68482e7212910b94a5bb42de019a44174266445cf88efd41b4868506b781ae84da0077202b926cd8577019c518be8f6e09208789024c230f808a82bfa0fc08b6f0252296ed0ad08aee03348849d45828c5f448905ce465f21b040da806d9094605dc87ff81ff40f1a07d903f3013cd203c11b008e804750200217394d1c2691428c09a504d42268942a7015400fc28635032da45ac58fc1739197c8fff0314818ac0cc207f4432da1b410d0e06bd06bf016cc58f41fc90c6a20e30cb707c403e101ef9344c10010b9c84b3025b077d03d1416044cfc267a1341813cc4a7c901e09e82680431a23db87bfa18cd1edc15040a3007bc03c024078248232f9147e052103eaa1ef10c6a84520c4ca5f809c286c78248a24fc14bc091f426b21bc50db61c1e4b8a11e6197e874403ae044682e548a75298c121448f410050904042c04ef053e865fa1bc50de69096436d836f80cf8075a3f650491439021c851b7c06e2037981d190b341245127e04a32ed10491531fa36f84b7684a002db0247d0de486f5436e81b880ea60759425706f303aa03abc123ea5d20cb904915318a36f80de6091e4255812b00a98978a0b950491439001d100a9884ae0b9504914891898711b7c06f310bf024790956054c471fa1c850dba06e2039d81d180b76172a197e872003ae20c98248a94b14b5e0dbe048fa12812ddc32fd0cd0875a52f5875b8248a3ab91d5e8759436d836f80dc406da037b039f80e8806f5048fa2479094025a02d090626516088be0357690e72dbb0401421604858313233bd2cde1b1e0922891e4378a1b6c0dec07330737812690b1405c00b4706db036e81d081cfe5a1208028491471f238fd0e4086db036e836f80db406f603a981bcc1d5e091f448f219714b660413447f8126908e804750c83091f52e6891e8da8811d024d412454b42410e123c96270a29062241d10cbf4333968b84bf84138200a1245107c047308b02044841f204485bf8158c2d2c36f80dbc6e4e197e872003a201d700a9891240b95091f52d0091e8477011d8320c423c32ec439d10dc2e790de286f5436d81b880e8e07594a530b9e436d21b850db606e2075701d29294c12012a9c1005092284834aab067c0b8706f552c5a1b880c0e07590cbb0491465fa247d123c88ee023981269095604ac02a6217290ce016ee173c86f1437aa1b6c0dc4074703ac8178d0c141976080085ce465f232fd0bb886c1436121b0d0d0a0687034481a380d5c06c7035d81ae00dac06274313219990cda061b02290150d0cd205720230a14c80cd08423033ea16f02bec10050922875a43ae21d790db60dbe037101bc40dbc06f9048fa2479082684810239849a8248a1bd82c1e442a092286da436f21b6c1b7c06f106f78247d123c84750240849a8200221b80ad6856c42bd8106045fc10010920846802358125808060407024a251090e9065a8517814600f0290310f0124c4197d0646032223bf8241841382c1878985cf21d241d5e05e3432ea17b032e41b6c3a3c32f90cd8066a163d0b9e438281d241d5e251608478178d193c19760b4a891e4737a1b6c378c2e7942ea908f02f9065e821c8487888d85ca82e7232f94984a4d45285090b914ec32f9145e0519028c093f91b3e86d1434281a240da806c911b88626865f2939d0cd424ea0333218700c4c86c7436421a140d0e069d06b781ae80d8006c1036301af40d9a24a818dd06d4434281b1d0e5c1739197c8caf42fa82fbc0c8622c10313215a10d8e86c8434281a1c0da806b2035e819990cd80b1e0aab05ce465f217710d8286c3434281a240d8e0d9f036b01899498c0caf433992a6865f219a909348efd0cc090460b9c86274363a1b210d928685034381a240d3a0d6f035d01b000d8206c6036a01ac80d7a06b503688177148688a2f028c892a40abc15a20aaa857202af032f9493a86310657019990c3805f94262a11542bf417391ffe0caf4d75817d40c860b7e0af905ce465f23ffc173e05e4022f018580c4e86c7436421a140d0e06d4035e835f80d8a06d8123ea2f3c0aa4078a42d9091b10cdc06720ccd0b9e4b0d81e2916bc08ef12362247d0ce406f1437a283d40db606e002f521d1c0e0c04b82c350cbf45af023bc2062a449123f05ce465f290d0477e8672033009045265421d2032d2196d0c88064502f2818cc0c68078b43c0a4d190f14878042d6032fd08bc043903be2121011de1031448f236f80de286f2437a237bc0df80720039881d100eb806db036e81b800cd0873303a381c040e460e6e03a981c1912fc1739197c8b9f114ea1980483a866a03360196d0da086d1436921a1c0d12068a035901af40d9206b6058f018990aaa05f60ad105ce4313a84d80d9086c9434381a240d6406b503688196917de4b1e452c173a0b9c8627509b01b250d1206d1032d22fbc457458560800849042e728e950880044102210110c1ddc0402034008f59173e23e80313a1b210d928687034481a8c0d6406b5036888fb90a8026fa0b9ca29d432d2196d17de0631258f23e4119e88d20440622fe087423de42a00146008c0a3da1a3d0cbe514ea19a843a4196e0d0e069c0351812ec26e48f502d4811820b9ca3d002ee25a20360c17390bcc061502f2832f943a41beb0657a196d145e0460512421a39187c0674034281ae857f489a113948ec9187c23b702e7258550ad6a2da44ab055d117b2894d467a0a2f44e5040042e728b0445f0062642b6215ad0d8e8abe03428207d0d8205540bb9040042e7232f947148c1e060f818440c4a86c7436421b250d0a0687034481a100d4606b50873815b10ad68abe040fa10600836137a08009abb420c046282e7232f90d00231251b0a8dc90da886d6434281a240d8e0d9f03618189946e005dc5134217980c2a05e50517832bd0ce61beb4491237046cb061c254d040042af018744582062642b421b1d105c0685111c235bc2b94173945f406264b8b86c782e728b68467a233511a8817710d828685035981b1c0d980d9f02b5a189945a8855d462d05ce465f28d204582062642b5a1b210d928bef458f05ce465f217d80bea061c02b5a19990d6c866a034501b48657c1b510dac8685034481acc0d8e06c3110f062682e7232f94652056b4359a1ad945828685034501b040da423110bb9040042e728c850ac205f6116088be02d9a15b2080085ce42ee21b050d888685034601acc0d16056c42a9966d865f2198041628a2f44a7230845ed061c02fa819990c6232be0d088688434281a240d8e8c0e21ce886e034426aec0d1217180c4f06b3435aa8b050d0a0689036081b500d928616197c8c2e424d0684516706888200217390d0006274b0aa4d190d8e86c84364a1a140d0e0689034201b040d4606d11171817710aa859b6080085ce42b082fbc103e865a420c0106c0a8026fe0b9c861502f3017940ad8a24445830cbe4333284950ce6051806370caf834281a240d8e06d645770689036b2126834295ba834381a240d9a06d10657a843911d41acd0d6a8685034481b500d9216710c4d040042e721a0045388b9f1155a17d80bea065a436821b490d0e068a035901ad914fc10010b9c8626436421b250d0e0689035901ad40da2065a45f7815a1105c155624f284de0b9c8cbe5134089c90cc0229302ee28494411c1b0626540616020021739197c8627493781b1d0d9086c94ba501a140d0e0689034e81a840d4806a3035a81b440ad0865a432da108c0ce605e8040fa10542b3ea27349a7814a49a44135507b41739197c86665058a1a140d8220f502ee2196d22e8420a0b9c86d4436b21a140d1206c706cf81b0c2444189e092285b50297017292ed0854c429c886a424d440f922bc247a0bb891760d6705ce465f289200bb886c24361a1a1c0d120d9e036b0192d11dc17390c2a05e509b20caf865f21acd0d6c8685034501b500da4066643398caf88f38caf83350c6e835189bf8200218990d8e8685034201ae8103e84220afd040145cf2247d0de286f24379a1b6c0dba0dbe036d01d1c0dc6071903900104d0bc6854c48ca042082e7215b12d9e15ae0800856c5106210602d141b06088c046243472347d0d0a0689036081ad5106414b0097881c6080085ce42b6215ad20c6041802ee211890bec069149a8062690eda21b843fa868543f306b30363882c420c684de0b9c8cbe4360887a40ad886b5435b21a240d1406c90369018990cb4865b4339817d507ac10010b9c932a020c0177108c48d1f4348a1a240d1806b50365815ad0bec189a0b9c8cbe4d5e06aec0cb686274313219a80bca84961b3e86d1434281a240d8206d40364a186830e86268263050d8200a2e79197e86230209a6eed085804290309013b509ac8a5f0334219ed0dd4188c4362172a09228b9e431181704095a20cd026b209e8c27179982da058784efa13b90854116a173c8cbf4316018b8597c32fd0c46219642c5a2dfc3da816790334212910b0e844c02ba816650c78063e0b4e82e790bc684c22323040145cf22cbd165c85f110c681291083c05750ab70cbf466f014b463fc10050dd80704082a0479831321739197c8c3e030e81999210417720906170e080286de037982479123e88ff20ef065c432ea17b0320c423c26a410050838047942da044e8248a1c290e1686db036e81bd80de40e3f024d25e2048f4414c48fc157437d696990ad1040042e721a000c4e86c7436421b250d0a0687034481a100d4206c1034e01a8c0d6a06d1109a2196d0cb485e810a521538153c15a2080085ce42ee22fbc0c8c161543c581dd02e940416093ca18c825dc1f801fbe0fde109b26abc185c061610928626834006abc313c1001092089bf426ea110026ac13580e1a0e9f413d06dd0db906410cb920fa0ef906dd1d7f07420b9b053041b70c3e0ccd05ce465f284680ccc86d4436b21a140d120d9f036186b1432d41739197c861c033981771421a196a0cb69bbd09fb0401426a2134d083a403e0a30196a22d41b060b9c8d2e48fea1a300bea06d30cb505ce465f21a510d2a8d2e434281a240d1806c1036481b4c41e0196a080084904234011a42444185826f41739197c86c1036a20df888286f683398190c244218920b9c8cbe4335018c0358a1892197e875a03b0a03c8baa217009c741b450d1206c9027a161f88d805dc829a8191420b67b660b7019c6197c86c706cf8196d0cb48c5f0339819c50c28189209208d2f035485c8c24c432fd0e40075c1015054c8334214f42a6432f941568685036a019994160054346afa1ac10d12068a036881b2904a432f91a5e869a434281a300d8e0d9f06d78499831347f7065f432f90cea0cee032d245d031341241197c8694035701b1c1b3e048a42a1a18990cb484a70284019cd0304277d09da8bff0c4306940992848b8248a45680934853b08a7178c832d219cc313432f90d4806d4370906d4499e062682fd85e38b0707988248a2e79197e852c025e081c50a76053c029c012690dec8def437ca1b6c1b7c06e2038201c4c0e22074903af0464409f0066842f1a18f428242e790a9894b2071f21c810db60dbe038801d1c0e0a04d248c881351099005e3427c017b0282432f90ccc86d4436aa1a140d0e06ae0356829bc2a1c2e790dec8dee46f7a1b6c0dba0dbe038201c381c5c071103a48134913de04bd0270014490bc685fe09dd0b9e438281d24b0a413c409ea079842c087ed9011419f43344191033347f5c40341cef027981605014c32fd0de286f3436d836f80dfa075a0390025790a9885c1052f86689012a13d440449fb60f311b954e81a7974f67c124109ea07984ff0012610a521b260ffc86278248a217c09e80580021f021f83f9486da436e21b791b7e86db036e836f80dc00e3e039801d081c5c075606f781d700e24049a48068129436961ff842d682d780f4887a24d6c9cc388401b33865fa188c3fb011424b5f214ec0a9885874ff3817290b8005c103d2219a10cd2052e04f79eaf865fa19c00b68066843d1219c8355e79c6197c8d2f4dc5a1a140d8e0d9f0313a19a832dc13d4b5f412450932049b0fe1a152c201a875a43ae21b6c1b7c06f1036f07f1d0802843d021e04138ef4a172409e61df0372b1fb5427881604092084f503cc27ed809308d2f4dc5a1a14185c06c70c4f053636ff1fb103cc213c8dcac58f488cc7dd43f361fac0fa5013ccf86416b416bc07a443d1278343be8048d4379a36f80e40054c429681e69384a04f30e2b22bfcef8413d03f1685ad03d2278340b000401421e810f0082686da436d838f83c14054c4296879a8200a1608087a043c0209a1b690db886de46dfa1b6c0dba0dbe037001bc41c7c0742075f038b80eb807120247211d0f7cc11e83bb61f524246013d00b040401465fa10f4082686da436e21b790db606dd06df038f80e840ddf038701c200eb81f5c429e043f8f93c1245197e854c4251814c014bc7cce0c4e865b432d219cc8f3c7d313e9c04f30f2e9df0857f813ccef847cb43e928aff3bdf04f30248a32fd3e32079a4e1287c9c0a98893f0251814c014bc091f4378a1bcd0db60dbe06ef01c1c0e1a075a03a2013580cd09ed402e5219ec31cc12161c7c8720436d836f80db406f33bd30cbe4299014e00f369ed94284a1a140d5486c706cf81a1c0c4c865a436a9265865fa11d00a5a091f4378a1bc90de686db036e836f80eb40ebf03901efc865fa24790de286f24379a1b6c0dba0dbe038801c580eb40ebf039001d103df2852d02a627ba50a7843fa09228cbf43cd227bc384a1ee942a20128c0a601ed402e5219a10f4886790f538144c3cdc32fd0a988532029e014e00cd0879b42dc07b650d0a06c706cf8189d0cb68614062f8671865f21aa40da8050a432286668248a32fd094605300b3405ca8248a79c03d22079a4e1287a7c123c86f1437921bcd0db606dd06df01bd80e20071603aa81c640e400744024d227bc094a053b0beaa15313d5e07a442e0017290b6a09af0a630cbe42cd07a9c0f3685134c2ea19080ce449f6197c86480bcca367d0d0a06a9036a05c90285410050922847a0eed86d28093486f646f7a1b6c1b7c06f1036f0247d38b2104e080284914f41a11e83bb61b4a024d21bd91bde86db06df01bc40dbc102b123f0491465fa24790de286f3436d836f80dec075a039001269094a053b02a6214b80cd086720da606ccc313c12450a300a2f03cd21e6d09901049429c040a81b7c0def0384038780e40049a42a621200233284592c4b049142d682d7c16bc05c902e28171c0f4887a24f0c0790d0a300a2f03cd21e6d099005380f2386c350db606f60d8e849a8248a776c090011602c791ad903132186c3c1a1e3d0eaf079a8248a32fd3c32049a437b237b91bde86f8437ca1b6c0dba0dbe037001b881c7c0ddf038701d880e12075e02a62787c0a58052e0e81213580cd0848542772144033ec10050a98852c026b0277d085413ba0a766c763be81e070f04812350de68dbe0390078280f34852d02a6214c80a701b360f371c2538ad047a0eed9e04828c01e690a5a743208029d5e03cd214b43bf8054c471f277e4870414c80a701c270f370e3f436e81bec0948844b0f43046c023a01e690a306f020b00775e3bda1cef3bcf0491424c85c143bb404014eda091e8200a45091b7c06de037982479123e9ddb0209a11d80f34851839f90482399506f346df06e0c88cc1245197e9d03424c876fd0b4c17050ee3a1bc50de686db06df01d680e40111948069d7a8200a2479123e8475023981e89082685a83a1b04014ed2240350eb4875c436d836f80de206de0ed5a76b8123e8473023a0104d0f34851839a705ad05af82d78ed341235123c847502d682d7c0f449be00f490491465fa755c0f3485180e128764d39a61d90048f21bc50de686db06df01d680e401d7a22331d780eb58762116bc1c5643d121c810c6a0dbe0ddfa1bcc8304100509228cbf4b8282479082686f14379a11cc0db60dbe0bb421d680e4004a302dc11338200a32fd0b5a17540209a11cc123e97684378a42590b7006db05bf96728200a12453abc17050209a11cc123e97684378a128c0db6175e06ef048585af01e890c6a065b436821a1c0d504e2208e8052d0e860747c3a64847a0e9c015311c7c8e3f439021b6c0dba0dbe036d01c1c0e1a072c037d8397c0de6091f42d682d780f4887a24d6c8189d0c2807a145b79bb88299014e00f3697484284a16b4e02c32fd3a04848d46df01bc50de486fc039001d700db606dd02a621c400a7805380334213e00b70164909490cbf4e69812350de286f3436d836f81cfc075a039001d100a98853c0334216e00b9685cd42d685c3824187a4851781e6d0a70054c4390236f80de6103145af9bac8e779cfd8200a1b780de60413423b048d822f1cdf8200a45091b7c06de037982479123e846c0ddfa18d40f4488ee0e6984138200a1245201a875a43ae21d790db60dbe037101bc40dbc06f9024d2129436c285a636ed1c840e46872f939a4079a4beaa146016bc114246df01bcc123c8483398f1ccf45af073183d1445091b7c06f30818824790f3684830517873003d2416b40f489bed03132189d187c6cce08f40482368f04014e4b216b416be0b5e03d221e892faa9ca50209a11d839528dbe037801bcc091a9cac0b1e04858248a14ec09586c7609228cbf46f781c80e4ec1245197e86da436f21b6c1b7c0e3e06f781d700934853b0d8ea17040a98852e0cd1040148a1236f80dbc06f30209a247d08ec08ee2fab040142d3045091b7c06de037982479123e9c6838cb04914252812690dec8dee46f7a1be10db606dd06df01b800dca06ec037881c101c7c0e5e03740377c0e1c06de038481cb838c485a6048f2247d38cc848302d487a48200a104d11dc05aa0f4504014e1101e690a301c250e1f0104d38ac091f4236023b837801e8a197c85ad05af01e910f4486350d6c8196d0c4c8d9f436821a140d0e06a9036a01aa00ccc84fc4677019cc0a4a050a02a6214e03cdc100508201c2e45af01e8908f206350246a196d08f4048206cfa1e6d0d0a053403548509848f2410c08f4048303cda1e910a68179948b48509831906e39377a196e08029c18451781e6d099004d2429c012f8361a848208270cbe4e0822d780f449c024330018c4373a6e960802891e448fa40c408f4047603cda104d0a6804830284a1e910d52916a2f33040142d681e9135b206264313a186c0c2807a14dc08135837e08410023b01235090a8538022d09df8226815cc232a6fae35b28540364d0cbe42ae815a10d6686b5434281a240da806c90333230f8313412450a8c05480806a17200eb4875b43ae21d750ebc86db036e836f80dc006e2037881be81cbc070e036f01c240e5c06f902c106f14093484a536a91bac0d6c8189d0c281bb80f430635032da13f90da086870d5104014216010a427841005375c04a44246a112c08980413426b010b0085213b60922893e2f1f0518051781e690f3684740b1e21208246c32f90cb69aaf0368a189d0d12066d06af8543853f86abcb2ec1005092284654233222bc08b0593a0f30858136dd04014232a11990852041c082705180319014a027e432f90d30869a434381a300d4a0daf0dc1066685b787a1861f90ef8296012f080fc32f908a609cf435221a950d0a0687036381b549f342479123e88ff02408104d0f4888ee02d407a2865f218800c4c86c7436421a140d0e06a4036a01a8c26828a7e0537171a8200a40350eb4875c436d836f80de206de0daa02479123e9b51047f9b4d82d682d7c16bc6a4a0802891e448fa23fc815c41dcbeac1494d93411e80902048003d221e6d2f32864808b4850c8248a32fd0956053d048f21bc50de686db06df01d680e88066842da85ca8bcca19202df6367e09208cbe4617019990da88daf434281a300d44069a024c2111c0a521372092086c7436421a140d0e0d2f035181261088e403a173c8cbf4d83a6b65145e1af743cda132009001b0d436d81c580eaa0515433c017f832941bc40e080e3e0246a13490a0215320c4c8627430d86bdc3602179935ed0cbe46cfa1a140d5206d40d6d01e6d0c90050a467712a6851786b683cdc3bb80f1c161f43f921b253576868904370154c0d6a15b20b9c8b1f4657a15488b9c6b640c4c8627484006b111b3e8685036081b5086f417390c88061c09108caf82641ad58364a6abd0d1206442cab1aa60b1e236f80e100e1e0390013b9354e15320b9c8cbe4c8806a7c0ccc86310841032bd0bea17720b9c8cbe432d2196d0ce605f50b1501794d58c60fc200410010d8e86c94365a1a140d12068c034201ad40d2260da0ccc910c0bb90cbe4363a1b250d0a0689036a01b4422e4199a0a58135a11fe04c9022c8257909e08dff43700e1f836a21b590d0a0689035981a20c8541b1d0d928685034481a100d6a642a1a3e11860cfc068202a3015200a92054b034081718321204f434ff049049eb243e40c4c84984365a11140d18069108c104004200a1739197e85800d35a15340a9c0a9e03d003f3c0fd40668430301d6d0eb89776036e836f832381ec60c0c04004200a1739197e9a4e4259012d0096a0f3f03d481eb00cd0875b43ae21b741b7c06fe036f0104d11fe095e444f811640f309213431001b1d242c13a608008cbf4cfe210080806086e0d13869090f5a07eb07ff06888334468b90eb4875b436d81b740e0806fe0d1c21ea80fd0688a32549943428c028bc2d3a1a044d112227c0f92848012bd0cbf4334218381fde999f4ca1a28bccc9418a00ffc07f94ca1a28bccbd410050eb4875b43ae21b6c0dba0dbe037601bc40dfc06de0209a23fc091a895e423ca227c08b204f90d05a1fd10f728553268905ce465f26811183c0c1f033285b307b7c64a932868a2f0230a65511a3e91442dab055d2eed04004200a1241197e85820cf02110408860ecf03b803bbc0ef40774433421d6d0eb886dd06df01bf80dbc0413447f8257908b2076942ae8484d0c404f360800840142e7232f9197e99d00cdda18a00c52062a03d681fac1ffc0caf4334266c06cfc1005197e877e03c381e381e3c079103c5a19a10eb6875c436e836f80dfc06de0209a23fc12bc889f022c8597077fc100108028cbf4cd4a18380f5407e803ff0587d0cd086c743ae21a141b7c0684036f0207d0842104e325499434517865e83332199b0ccf866750f3c17320f3307db0b9907b8865fa65ac33441f442e641eca197e9992033421d690db607040b4e998785cf232fd0c4606120309817780bc007ce4264013b932d81c36173c8cbf4311819a10eb4996b436d82efc0bc407c9438201d30099059a6173c8cbf4311818b418bc0bbe02f083e7d219e048003dd2144d09900716436d966b8200210050eb6875c436e836f80dfc06de0209a108411fe081f44af21a11113e0459034281a380d8e0460431325a94088e43a6197e87f503f101fcc0f4607d507bfa5aa10f968668424001d6d0eb886dd06df01bf8323058f208028cbf4c8b81fd40fc407f303d181f540cd0984e03ada1d712f32065a436e836f80f968642037f038b80dbc0480028aa104d0854257a08028cbf43fc83fbc0fc80fae03d2819a12e64075b43ae21ed50dba0dbe037f01b78082688ff022c895e82e725e5c0cb4865b4323018cc0bb886c1436221a140d1806b303458439cb6ac1005173c8cbf420801044082404140c72218380c240613077783c780f5207db07e783ff81fde87f343030160809e817970bcc85cc80f9c87b84240063940f8684760246a1bc50db6070d026404ee828c18428c0f213900c0c18de0c67813ccc61410010b9c8cbf42a702a780fd406684a59016080eb4875c4bb881b6c1b7c18c50f7d0cbf476701eb02faa86684a5901d690eb886db06df01bc40ea407112f6b040042e7232f9315c8629031501de40f2007f84657a16081b3e86d2434281a280d0806b6040fa439c0ac015ae197e98330334252c80eb4875b43ae21b6c0dba0dbe037881d481c5c0756038885ed413de185d0c4b2587d1fdc87cd4364a4618bccc1001092098890c31a11000882077443b5a16082f3286d143448347c23041001092085ce4234011a408d4092e020381e010f16878a43c0a14600c6a0582032405e651b3e86d04368a1b490d0a0687034481a280d3a06a9036081b500d5006c9035b0143109fc86264b6e2267c17dc131a0b04185807bfa1f010f7697972f330b9e42400144d0a2286010ca505180c2101f540fe0984e0bcc819690f9686420240051386cfa1b450da48685034481a280d0806c1036a01b240d6c10e72db90400431a8196d1b3e86d1436921a140d12068a03420347c0d6c081f4873844402b5c2e79197e862d062f01de80f2207fe03fca1fd50b0417970bcc83e7d09000513438b21b6c0de2048d423b05e6c3e2c13d03028862803bd01e440f5807de03f501ff8232c1eea197e86684a5901d690eb886db06df01bc40ea407110bda81818080085ce4c00a1538153c07be42c11771824825fbd125e076a43b4a1dcd0a30063502c10196d1b3e86d1434281a240d8206d4036484200872c5f542fd4878e03c805f0477fc32f92fc617d6433281f091ede97b60fe505ce465f218a40c5407b94657a16081b3e86d1434281a240d080d1f211917af2f4f0400424821739096604b603be81e700f3487a2428c018d40cb68d9f436821a140d0e0d2f03540126108e213fa092097af449701e010f148518031a816080cb68d9f48d786d1828c1787823b01235090004f8080625ccc282c46150f7887d547d7214600c6a05820bcb865b83cc01ed11dfe07b542c105e5c2f320f5e42400123508ec07ae428c018d432dc28bc0c90196a1b3e86d2434281a280d0806c1035b0439cb63415cc2bcc190488b416a8b54417310a988746437107218255854c8248218d40cb68d9f436821b450d0a06870344834bc0d4c06a806af812610a4e0471091a054382b42485435ac2e7915bc85fc0ae305a605af015a10fc286b6428c018d40d1406d20cb7091f48af11198200a2d7c123e891e42e6220fc090a8b3f15bd0cbf42398247d0de286f3436d836f80eb407200b2091198248a32fd0dbc938e46df02dfc1bde075c088ca58f424d4100108705c1a080284914b828104d08ec16fa448fa1bc50de486db036e81bd80e20071403a98126909f0050542db016e00a0684c118fd060623030490465f228fc0d00150e08008431021b081f8200212410d080d2f0b5a081f8b609181829a8666823e014d0284c34bd0d3286850344834f80d8616ea09a30666461704dd836b16718342818588c2417390d0886884345a1a140d12068c069f01b1c0dac06c40268a59c40bb88bce0c4f0434103f0491436d21b790db60dbe0378837bc2232891f4250049a88b4050a8248a44650b9a8dbe03a121d0d0e2206db036e813e00dec06fb0b248126908f012920c2c17720b9c86032ced068c036205dc865f21b050d868685034481b1c0dac10800953110f82a9856c82e725b042ce2056c42b5a189d0bcc5b0a0800856c42b5a5b190aa6056020bd05e602fb05dc82a9881f887c843f40c4a9349217b11814b4a96c182e7215b10ad68552055f85dc82e7218100c041772080085ce425a012d40f308620022a813a508c296870d4904500931040042e7212d0096a07a442ae8188008aa056b4274a4858359c1e280ee611810f6906201ebf068e4348a1a140d1806d40365967482b9857a8200a2e7912dc096f09a51671493d06b3824c21150230c1b050d8686c4434281a240d18068e034c81a2c85ec19a10b705a120d0a068e08c504604342868e825221120b3cc170c2e5432fd0db486de436d836f81d7c075c28bd05b602e2016282d0c188c0948844b0b0f06050bb9047b091516710c4f0dbe0eb9075a0cd10cbe467f10d3834286d9826404ed855f081f833d85c3838201d300c1a134e16fe19a20b00055d0b2c862682a6227fc288c1a140d1206d4036481999185c189e0aba06200909a1b1d0d0a0d6f035d10e28368865a848fa4578825c1005092286da037b0104d0890126a0a06850544bf0c7e8200a1b700e280413420e81070281c18f4185e19c60b70054c429d0668831985dc82dc06688200a2e790c4606de037981c140e2a074d0209a12f808ec04d448c881349091a860d450f017b0283432f90cd405820c4f06f1436d87168200a40a8123c84d24378a12f887041739197c8c1e060f862483198b1f88c885e3820021229091692fe2c2311460c4f04d448c8818302f1c4be840fc18242f1c170024d410010b9c96074202010200ba605d629db05ce465f257702bd015f30aeaa307c0c2205d002ea018912aa486c74364a1a140d12069502452122d08da548e080084904220811081ddc0402020304f3029da861e08ba92be8200212410b9c8cbe460f0575508820442020101018279812c029db040042e721538080a040902e901754a24c10010920920002452122d2b5e846d023701270093a13cc0aa921878254a081f42130109c260c86430adca56fd0d0a56ee197c8d9f032da19a89f2432f90da84a9a25108624434281b210d928687034481a70231c04bb2b430400465f255c52b0e159c0a2a84be00ccc951c431805139105e04190a9401b0421a409bf43122417c351c1001092085ce453f014a825c21283093781261272204a6023e011f4103e84d8020d04e10268005dc431224cf0360c185809b2049042e7232f928aa156a4342834bc0d4806c1036c812610bb890d2029b0129809500c2e0275a19990bf033be2a8e95640a2a855a90d0a1523430a9551865f21ab81b3e0543432da29b88f3c10010b9c8cbe4336855450d0a06cc06cf8196d09f405e5063724d0008e01552495284af90848207e2a224fe6092085ce465f234bc0da81523424c21999173e04a6246504004248217392a5e92e1024c211ec094c047c023e8486c2a6a868503420548d103e8b9f020d1380865f2367c2510065a432da19ac9b2432f928aa12f80333254710c601523434281ab825100543429b13488248234bc0d4806c1024c243480a6c49c20cb68d9f436821b450d0a06870344834bc0db00d5f09628543820021739197c84080204853f9183c0c1f0331818910d8e86c9434281a240d9c069503688122925fc196a080085ce42ee248000d8286c2424521a140d0e0426047f011f808480d9f03528367820424bf6080085ce49a22153829c413f9425a012d40f50149f4a5314cb8200212410b9c8cbe42058110408840eee024981771240012320360a1b0d09168685034481a481b3e06d6032da19990b1850c6080085ce465f24fe5096604b4025a81ea0293e94aa4537052d12974065b43350199924f44f920da0933b4343823780d6415562966189e272492c90d910713438a21b6c0dba06f603ad038fc21364b2e0a8686ae434281a909a0c1241197c8a7e024e814ac0916947c0d2904904a488196d1b3e86d3434281a301a5e06a406970126109148536025309cf8248232f92902048b434a21a550d0a0689069781a900da80d5f024c214d809d092d70a870cbe4a270517514fc1478434281a900da811c109d10490465f21a380d2806c70245251a00ccc86d546d7a1a1c0d1806a5034d0273d094c126209208c3f0312213a109b606a5434381a60093084a6117d06710cd10cbe4a2a8199914dc0c3f02a1a13a1242c1aba092086d446d7a1a140d1806ae034d13e8865f218c40cd6063209f784728200212410b9c8cbe4a18210300882044207770124c0bb89200091901b050d86848b434281a240d240d9f036b0196d0ccc8631031904728200212410b9c93f9454f015a90d6686b4435aa1ad91adc8685034381a240d14068c069781a740d4806ce034e01b341abe06c9034b01b480d40048a4245a19690cb69405024c214d808f8047d02530150d0c968c3f09182189109b4134609208cbe446f011b8093a0c6e42a1a19a80c4892d50272812ec965410010b9c8cbe440fa1a1123a48685060f0307c0d8e1892092086924349a1a140d0e0d2f06af012610a6c150e0c4e9080254d069403660122d11bc046e18dd04904364a1b2d0d12068c034a81a440916849c08c50400487e881f820021739153c0a9f0310011540c4c90720afd05ce45cf817400ba205d202e984ce023cc11d202452122d27548490447f011f82722849d09d80196d1b3e86d04368a1a140d0e0689036a01b601abe47760b9c863002f284d6825f013640cb5040042482207d088204420249848c82738863403198488108e486d443428692865f2196d1b3e86d1434281a240da806c90333218540c40189208008406023d9348836d21b790db60dbe03a101d708484149827e418d009744d5224f4199a26be863009ad04dbc32d412410b9c861609afa18c00bd011e6093224d680916865a423684d210a6c04a6023e011f426c88c3f031221b1d0d928685034481a740d480d3f02689230865f219990c9686d543438d9e82002196d26a886d3420c933a86cfa1b450d0a0689036a01b249174196d0bd486d0434386c5834606cb8248232f9092a0536022b048c033344648365c1241242412620ad891450c4f05800909a45142b641880274432f9187e10d248860666834286c78369a1a301a5c122e080084904206811a008d2092e03c701e4094ac47f4245c1001083404180245a45b823141739179e05e6032da45d0313c1ac41b3e055542c6065b8248232f9234a918a42b6212980d6686b5435b21a140d12068a03560347c1abe06c90369011890c4c8627432d219cc09b60543429001420139c29be0cb485f946cfa1a14363412f821041b710dba377e0a00145208fc4bf20c96196a11fc192e0d0a1a5208e008df18dd0a6e061f818910d94868a03580543824d2153122381bda1ffe06bd06bf016cc2c7432fd0dec86f9436d81b881d7c075e0806819a116dc19c6197c8d2f434d21a140d1806c706cf836bc0c48865b461f819ac333410ec0ad486b546b721a240d1806c903500189109cc1342201a153225908687258d06c8242705550ad106a309bb0490429b029f80930849e0cdd061e095881739197c865a432da17e00c8604e9435221a950d0a0687094421b548f3c32f91b3e86d1434281a240d4806d40364813a90c488a6e06170666865f21a110d10868503448367c251086d623d505ce465f218a40f20065b48eaa367d0d0a1a12240012260b9c928d42fa819690da6868c0697048a88fe848a83332190c677c207d08f612620b9c86c706cf818910bea196a0b9c8cbe493c818910bea061c032d219991b3e86850da90cbe4363a1b250d0a0689036a01b440ccc86430cb504a609d50cbe434221a210d0a068903638367c0dac0624432d219cc333432f924ac8685036a0199909148695469721a240d1806c90369818910ce6196a0d28122a0d0e1b560800849042e7232f90bb886c14361a1b110d0a0689034601a500d5c06b1035981b301b3e069903458196d23aa048a4245a4818093084a7023d8150d103e866b027d011c0637414cc13dc13f614dc0c3f24591020432284c782e72471065f4173909d486a44352a1a140d0e06c706cf81b080c48865b42f285dc82e7232f90bca06300333229b8187e0624427521b1d0d0a1a920d1206c9031011fe82e7232f91a5e8699434d21a140d12068c03638367c0d860daf238d0400423682378103e85550213856a88f3218788fec1600313432f90d288695469721a140d12068c036a01b240da647ae197c8d2f434d21a140d1806c706cf836bc0c48865a432da190c0cd4199a0b9c869448bba17391a5c91c04346017940da6196e09208cbe424e812780a868a6e0333218c089a410010866086f103f05ce465f21a110d10868b434281a240d1806c706cf81b580d88065b42ee217940c600624461f866682e7232f90d288695469721a140d12068c036081b500d9206d302ee218910cb68c3f03180666834281a240d8206d4036490ee85cf22f7c8cd4100108600435103f0582021c812290ad88696434506b682c1010e40c4e848a48b886c982f886718269213b509c0135a0c0c46160aa215e2098204c00a63068c0d230b9e426a217f4269410010d100d3f0870881f82c1010e422e0916d0ad906890da30582230306c10bb9105909a504d609dd10ac085d842f50d1c8691434281a300d8206d4036590ee82ee21a14360c189122861b460c8c17720c62196e0d121a560872058208c3116c0d2b06b543448d1f88b386d083428d9f86cfa1a14354c1a1c35ec1860338c1bad226486e005b701d142e6c36f81bde126a1b7c1bce173c85fb02fd067d865fa1bd90df286db0371038f80e84075e02a6217350b988b6e2249049142570448d0a988b6e0390a17350dc41d1a0ad686c9434486b5834486c98248a32fd1bde072003a201d702232849a42e6212b80b82054c433806688390054c830a866e8893054c8248a32fd0dd286eb436d81b800dec075a03a2812690cd085c10b99053c0cd1067c0a99067c0cd10491465fa1704095c066842a621d690db638fa1b7c1d120b8219a20e88075c080685cd85cf21d241d5e05e3432e217ec32f41094230c32f9210010d30c4f06c3434486d68248a32fd0dec06fd03ad10ed836d87428200a1d0920e086db021e010f486fc19a433441739197c8684487a90bb82e7232f91a5e90ac434283078183e40ce173c85eb05ef065e853704e8884010de824d219a10902053d12bd0400480284908200210c8830c10010816077921bd05720afd04c409a106db036d041382e7232f921b08c1f08692420833341739197c862543132307819fe199a0b9c8cbe460f909c82e7232f90c50077a03c881eb00fbc07fe0856042ec217a868e4348a1a140d1806c1036a01b2c850c10012160421a0b9c8cbe434221a210d168685034481a300d8e06d6036210a18248221b8212e1098093105ce465f234bd0d32869a434281a240d1806c70361836bc21000666467f842080c4c861e0bb9049144af812c024d4114c230c111423141bc50de686db06df01d680e88100d0b990b9e4305818202f1c1001210c84004248211000882118220fc207e09208cbe44970666867f81854313c33f8187e189a08a2043208c30620022a8afe848f2247d090608ee08270620022a8189515fc86c7434286ba85cf21d090e8886db06df01b680e8e06f303828178d123e8608082c84d38437015502b6421b840fc11b0246c1a1c3644207d0d88868c0d17068506cf865a8200a2e79099a05fd0209a20f826a412802e6c1824269c1b6c1b7c06da03798104d0906247a0eb8100d207d0401437981c142086891f441f04d28200a1b780de604134241091e8375037bc0e8804664232a12450b9885cd42568128824d41b6c36d41b1c312c17b8269410050dbc06f3048f2247d0904047608270491438221c190db606e0037b01bd009348480123d0a6e061f84eb8200a2e790dbc0705038881c540e9204d2426a217f40bc685ec0283a141108ec04f842658413827984dc88008cbf8200a1b780e2207150209a13e008ec140e103e8498434421a2434cc1a040d0419a2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 12104 16199 == neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 12104 16199 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 73, 76, 79, 90, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b36 b38 b39 b45 b56 b60 b84 b96 b103
