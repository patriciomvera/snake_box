import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42334217707533) (leaf 80999653353768227677749252))) (.fork (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 43433863536647)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 1187857) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 97316510998665) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 18143619768341) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550643867)) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 103915996995733)) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 30239992635415) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 136902151184567) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 48933703852103) (leaf 48933703852101)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147913)) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140421)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 130305886871749) (.fork (leaf 121509793849485) (leaf 121509793800333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 61029271330887)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327135158293)) (.fork (leaf 51133264076869) (leaf 48933972254741))) (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 119311307415701) (leaf 134704738771093))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 65426915254343)))))) (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122610110882003) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804116164759)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882121) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699514015) (leaf 123710025212121)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 70926084202577)))) (.fork (.fork (leaf 70926084186193) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332411)) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 154751987681179281534091488) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4211015))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4358513)) (.fork (leaf 4227445) (leaf 4243829))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4489613) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4538831) (leaf 4407763))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4424169))) (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4522497) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (leaf 1138747))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (leaf 1138803))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (leaf 1990803))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (.fork (leaf 13691543628) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (.fork (leaf 109962706092076) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 14698266670) (leaf 123156980039726)))))) (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce7050b85e5c1c02312907298b2a418ba176b047985e2c3e96091b0f898268c1ba617d317e4834642d512ca9958487c4c2e3609f306a5827a419521f29069485f9c3dce0905066c8324415a216db0f6d82e6c3f36087b0b3d8f28262530d851094c250c78913e29858e8eac4132536298400823c4163a089b054d823cc3de61f4b048d823ac3e260c5d06ee820f473e22fc98400823c43dc20de1050b85a5c2f2e0a57048c821b43dce0cd9064882b442db60ddb05cd8296c174e0dc7190083872659308010478833c4163a0d930b5687db46be20c810b70827841bc21767050b85e5c14ae0e0105788e6243ee20d451e248ee2411360a9b047987bcc1616091b047587c4c18ba324986d182e8c3e613c49858e82e64159616cb047982bcc2fd6091b0fb585f0c6f131f1313c4c377418b93b8984c98364c12860e5304e985bb415da3c890f694e62613260d9319048d42411e6099b0b7682bb479121ed304e98bfc41ca53c89867882e9c18ce0b9b04ad85b6c1b0e173b0f84822443cda17511d84c32d418692b09858e8264c1bba16a31df88394a6a1309930615824ac123617130f8982b8c189a0e530bca85a8c3d460b649904c2c7411360a9b047987bcc1256091b047585c4c43621f129ff8c22443e112ff186c28250c15c60ab29df8c3614128617c305cc85fac5be308f305654d7c6100208f11cf8cc9c43da209d10fb8487c61a860a7504114bbc61ace08d706eb85f5c126e0b370bab85b5c46e234f19938893c6163a09930f458362c171608f30f7982fcc2fd6091b047585a6c6d61237187218f5c658e2327096b8ccec41c86397092b8c2b8c1ca5397184c987c2c1916168b047987bcc17e6089b040d87c6c5f613271847885d241a921ff09638c264c3d160b8b047982fcc2fd6091b0b4d8bec62f8637b18b8987c4c19c62bb186e98394a67630b1d0f858ab44163a168b169882fcc1bba1f1b0f89486c618ba1fdd062685e526d631f13062e8eac61bba16a30be188ac612860e529e58c33c41b260d8705c382e6c3f360e3b055d82e9c3d8e2d811900838743cda166d0f8489d043da52d31858e8264c3e160c8b0b45823cc3de60bf30bb58226c10361f1b062e85f0c3e2609431618c5a8c1ca534318f79823aa4863171d136085d0c79a130318b8e85cf477a13fd18b7e82bf43d7d37d184f985caa4fa32cd1040d4ef463e7a093295e8c300411861fb50bd9825842d9a0c9492e8c26a43d520c8494e8c360c3d521f1890e8c20042de6094b1b68c8d04170126d186b487ee275a317f506464ab4618ba08f30bb548b4643220b1a9e68c59f42f652cd18f798322a69a30e2d1268c5c4c71a309e906a5827cc2e3520d184798246a7ea30d9305618db026ea30b83049949d463de63b5184a587ba256a30ddb10888296c2cda2d5186e3834726aa30b890ba8495461a3a166d17884a5462e3a1fbd0bde85eca7ca31fa106684b9461b260e3b0b9d82e6c12b60a070b638319c114a0d1d048e859b46ac128518678829244ac208a50b368341c1a3a095b05e34ae463f2a3391840d87bcc16553d918fd08b6462dda0e489ac8c31743e060c229cc8c27a41846319184a5886463de6081a9f48cf784174e0c6705cd8256c2db6173b115048a462d8e3c91964087c2259231f09071d85cec1736095b0b638319c123a2f11857687b4a6e230cf106c9834ec1c0e09c70fd38b6843e12091d052487bb4114a3111871987b4a42230cf106c985b6c1bb60b9b052d838ec174e0dc70f8487b4c3dda091c9208c7e5470231ee90f9582fcc16952011862287b4a7fc30c010b8e836942f4a0cdf0f368347457820c349ef0c300416e60a251900831fc1a7e0ba70fd3879b417360c5b0b6d87cec10b60ad10468836242f4234e1851085b0249c30cf106c9899841a3a091d0b36895843e120e3b0b9d82e6c12b60a070633822946ac30bb30f694958619e20d930f76829243da608a505d382e6c140d26619430833c274c30c5b04e34a98644c20cf09930c7bb43da5226184ed834ec138e08d10f8483124123928618b638371c178e0b9b052d8256c1c760ddb068387c2411a2084904524b686138e1fa712d0cc8041a3939a18b8e8209c134e1edd1f50c2a4c3f7a1e929b50c2e6c12f526a185b98b28275430cf104ed834ec4543260104684f28610320b189650c30042e3a0d1d0b6387b1c138e0b9b0fcd8316c2f8e174704d387a4c15261fbd0f6e836943f4a0c8c9290c264c3fb217a305e98a08242430b1d19108e884172a2621861e827a274431f8d0bc682aca64430b1d0fff831741b7a0b9505e685eb450431ed505b24c086100208f10f70827841ca137c184c98ea046a820c2295e0cf504170d33c1844d823cc149616e896e0c2bcc2d96099892e0c23ac3de60a9a94e0c7c9464020c1d1f60c2e9c5d830b9b0b634db06186617829360c2bb42e861fb49560c23cc14961ee89160c358c176d3cc1858e8264c3d162e41047987ff4100629009060c5c741c7a0b3d0f494dd061b0a099893a0c29141c913b4184008d00411e1334185e0827a246831fa90f744f5063f361ec696a0c366c2d81354186398394a4a830b1d04c98200c5f013141847887d2416921ff09720c2c7413261e8b06c582e2c11e61ef305f985fac11d6169b1d408394c18e6368104118be061c860c5c9bc0c2064113127818b7687c2277030ced048e4ae06123a0d1d11c0c5bb43cda1f0896c0c33c415921ec90f844e6061c761f0894c0cc804123931818f3187b72430308f104c982fc41ca53681863985c0c18453a8184398250c10453281843685dd41a393c81857987faa59030b9b071d4d20618ba0b81057582fcc1be5308184798246c2e253f018fd38c8046e0309db069d8271c56030ad10668833c4123a0d1d062487a243e11390185cd8366a520317eb0fe14c40612f20afd04f44f80612b21e989700c34ec19a22601842887c2274031f0906c885b026403300106c948806100208f105b78d00617021ff10b7987bcc1b1530018f39835cc3da5) (ReplayFast.packedGroup 6 0x9f305f987dcc3f560a6b06b58206c1a96172b0b4582e0443e217950598825c411da0bf51f728253250eb0cf10f8982a8c17460d6f04368f794125a3b59062d834ec197609c70fd38c8041c3a16ed0f84822447d6b0d0506c44bad6163a34c5040082c743ee60b81169a85c4c3e260ddd041e8f4d43ee2088b057985fcc101608cb04108386412212b358f4c826641a8609909e9ac31347bb12d358b8d87c6c13e60bf306a585cac2d1617951f7282aa469a126358400823c413261fff12788cec464e209e106f08380415e231291d6a87dc43e8a26d515848394c3e261703068d85c6c15e609f30635825ac3d36172b041985e54175a084d058649b565ad2089a9d6acb35411e632d585858246c64921f12966ac264c11362b09072987c4c2e060d1b057985c2c12d61e9b0ffa8ad563ffe1f3105d68281410652d5592aa8d1647891255584c98250c4a8225c10729485561596176b12a082e626cab08f30bf54995614a620189d2ac2004163a33950be08c45411e61f73056585dac17022541062e879a47ae2379584788264c15f21ef904cc4ce5611e20993144a833e415f216f90f7c85bc413e2179310fc8991411e61f0b049585fac12361f7110f885c4c77f216c3062687e52512b237110b44c256100208f10f4087b4413a20bf106fb8203c513133158fee830f47a2b38d10f894b456163a1fdd05ee8e4563e26291591688308a622b0c2b048d82d941a1a1f129b0acbbc44aca32b89d0ac30045b420c5b042d85b042e220ad10b6d8376c17360a5b05d38371c4b412fe58545827cc1a9609e89df2c7e6c18752be5866882b4410a23ff09ef2cb6841b1a35e5862d87d1a4bcb16990f744e7962f2216c094f2c216c2d8131e5843187c4a43cb0aa904f44fb965aca08009772c7d141c3136e59d728351471f13ae586a282004163a21f9047987c2c1496092b048d8c4642f2a1713062e87dac15d60af305f985b2c1be62ff905c08b596189a33410fb849596100208f1058e8264c3ffe08f9067c82be42df21ef9060b8385c18ee167704c782e3c1a3e0b1f0f4f8267c173e179f062f8297c2de209f10bc982abc1392230513228dc9443f208f30f85824ac1436091b188c85c4c3e260c5d0fb582bac15e60bf30b65837cc2f2a2ff9062682e043ee20b3106988218a6e4b20c504008d89412360d1b047982bcc3ee616eb05c08c49415520a3c9892c2c741546083d0436880926c4b0801058e87c4c1546083d04368b31411e61f7305c08809415e630258725827a2404b17f304058232c1c320c2f048883364192208210568828c42db61edb06ed82e6c3f360a5b072382e9c2e8e0dc71900826341b1a0e1d0ba685fd2598b0a4b04f44d31611e60a4b048d8a3163e26083d04f44831610020a0119a282b2c11e6092b060a85e52668b080117fc85e541a56172b0579827cc2e160a8b0b8d87c4c17460da31ec24991610020b1d16c287f742cca0c3d04b287c4c12360d1b0f8d823cc15e60bf30fb982b2c2e1617cb0b4582e042fb23d858f98882125b0b0801058e887e411e61f0b05e5830ac1436091b188c87c4c18ba1f6b057582bcc17e616cb06f98dc1417020b650686882163ee20aa104d087a626e0b08010be087f043cca0bd9043148c1610020b031abc8e3e443f208f30f85824ac2fd6091b10f885c4c77f225410b6187dac15d60af305f985b2c1be61f9517fc82e042f820c4d0fb84bfe610021ea105d087a6277f30801058e87b8c18ba3c490fb582bcc141616cb04c88c7e62d42099890fcc2c7418160acb0bb5831744a820b9904cc879a4137a09910b8988b4443e138f9858e89ee411e60acb0bb5881e418ba25410bca826642e5609bd04f985c6c2e253579858e83774110617dd0f89830bc1a360cd9064882bcc15a217cb0b6d87b6c2fb20b9b0fcd835bc10f6167b04828de0240f30b1d062e895041b7a099893dcc2004163a092b0bf58246c43e217130f89837742f2a1ebd062e87dac15e60a0b042a85b0c78921ea104c84cae610020b1d14ec82a942d4a09170f3b884e25173094315f44c2e615a20d890f6d87e6c1175373987298b8e411353b3985cd85b6a56730cf1056885b6c3db60b9b0fcd838ec170e1f090f36838d2427332710f458b8e611e6092b0bca498e613261f8b064d8394c1c0a0a050b544b0e618020cf111ec82e6c2db60ad1066885c4410a217910f848ef662d820d3b19ecc316c10b523d9916c833c27bb3179516ecc7cac17e60b4b04f44e76611da0e4c94ecc2004163a255905e485f2411ce08b71d6ccc3a411e60a4b057448b661c760abb0f8485bb410a20e489c6cc35141a92327104c582bcc141616cb04c88f80276b309470fa385fd41319235985b285e527ab3171b04f98352c15d125598400823c44032219904f0837841bce0c571d348390c68b2091b047982b2c10d20d989a2cc2c74132617130f89826f419c60d99056585b2c11e60af3188c8326c5761239984c987dcc2de608f30f798246c62320a9b1bd848666163a09931f8c8ca6447d20e2304078e7a265330801047882c742d3a30990f68826dc51332d710fb84c26666320b1c904cca7a42e253f198400823c4163a09d1128c88fa4663330e904798246c2e263519865e8f5c24a330b1d04c98388c73d13119858e85fac123617c3065e85c4a4c330e53048d8a86611e6089a990cc264c2fd6081b047987bcc11360b1b07298338c2e252019858e8264c3ffa080305cb837dc57d317c319f4ca3a42fd523e99d348379c136e216918f48e7a63e2629e994748246a63d30b1d0b518377471d12ee984c987dcc2de608f30f7985fac12360a9b0be18d3a62e260b3307294e3a641d228e984798c3a63d1632709074c264c2fd6091b0be185c4c64e20b3305c58394c17e6169a96b4c23cc1256091b1cb4c5e54189a171298b4cdf442e352169858e8f9a618ba2e6984758d9a63de60d8b19384e9a63ffe24f116b88d1a4132e2c698f7b8c9c268d30801047882c74132609c919648d8a46be216e10f70827841bc2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c29489c2c743ffe0c5d0bb587dac19d608f30579827cc3e16091b0b65859ac16d6086b0f898bfe477fa1f7113f1839346b0608ec93f1c303417e93be3858e87c7413ba2b8310218227c662a080116518b4b414a209c910d68b38c1236171b0479827cc3ee60d4b1e71c879417012ce3858e87c4c15460da3041e82e8c1ade172d1d4182a7c68c609b11f3685f0c1086398318268200418021f73060582b2c17022b350f6082ea42d820b61058a85e4459060d61062d85d6a68c708011662823cc3ee60e2b0fd5829ac1ad60b8105fa8ca8c73460d4314d185f0c1382081b166887dc273471fff1cec4a68e3ffe0d43063a85f0c3fd60af30b55825ac2f5a0dd49951c38541a863e6d0be14b28e10020a0104a4823241bae21ad1991836845ff20acb047987c2c65aa1f709991ca88c5b860c230bf587fac103608f3057987bcc1596170b058d8eff43e2632490fb84a88e3ffe1f0b064585a2c11e61ef305f982b2c3f560a6b06b58206c3e363bfd0be187c4c1a860da3047682fd41c992dc39aa185ec43ee232d5047987eac17ea0da30f8982c6c3de6081b0be18350c3ffe08ab0fd585d5417ea0da3040687c4c4a5a0d1b058d82bcc3de6080b0b5582eac1aea09d50f94838426a87244305518368c17460d6f0b968ea0c153e0c750bd887ffc3ee21f310585823cc14d60d6b1cec4910e3e26171b04f98352c468120439ec182c7417ba2d150632825d44c892b83843a8b4545b063d8390628af325b0708f5044f4d60e1a861e911e244e60e19e2085b1e368316c2dda0d3b16d0829b43e113a838bb2821b474da16b11fd64f20e57220c229641c261c5b421f5505368833251070d750f7982eaa4107172d0572839525e070d2d048a82734118e0cc705cd87e6c2d8e17a714c04d40e180209211c81c5b041b360b9b0fad823827c070a5b06e34b80e3ffe081b060d87bcc17e60b2b0bd58b00a78071e6d15a84b00e2f2a0d749a01c3004174e1fa705cd8316c2db6085b05688dff62e2216c093fec21b462d93bfd84008268415423e0091fec200411e20b1d04c987ffc129208c906a287d142e920d4916768eb742d021ee104f08378417c20a170b4b8265c172e1797052b8380416020d6716b88c5f47afa1f1d06ee85c0c60d93d7d84c98855411e6091b0f898374c5aa9317d9df88e1f442aa08f30bc58292c3e9617eb048d834642f861f1312aa8268c4cd9387d858e8264c1b261fff0f8e8f1241a860af515ee823cc15960e2b0fd5829ac1ad6089b0f4c823b41ca62b0905d48274c3e262b6d068d82c6c2e3609ad057987bcc13e6170b04b587a6c1756081b06a58308c507a09b11c1e894b4579a1f1706ba838541b5a0bf50b968b68418b61ffb0bd4832a43fce17e7052682de411c61fb90be287e14687b0d1d1f6087b4a707b2621058e4a0f63ee22fdd066a8243456a92fdd8fff894b4579a326d06ba4af76163a1fff0555836ac3cd617eb048d8308c3e2616a306d187f742f5a09d515e6835d275bb0b1d193887a2c13160d8b05c5823cc15e61ef305f987fcc16161f0b052587d2c12560aab06d585fac12360a0b0b65823ac2d3617130f898238c1546365d044e8f8a26cbb0b1d04c9889743ffa0dd312b84897610020b1d04c987ffc517217c306118200c10860d4312a0821d41ca60ca5055285a943d4a0b1706bb8213c2e3e0adf0f6f82f7c187e0d01044085f5c13a61ea305e98268c2f2a09910f98888041aea175f0b9687dc411aa09d504d8838444bca2b1c9d8ec2bb412392b1d860087a641c320ba90b9c834a413de0b7913f685ac41562241d0fdc85fec3ff61f9b062d85e6c3d0e16c10faa82c544199241d86788364c2f0a1f850f8487b4c2e76095b063349fb61b2639ed0fdc827143f0a09390f69827ec4bdb0b9b05d34e7b617f617fb0ffd82e6c3f360c5b04fd85e9c5b4209391900829b4104a37109676c2004163a17c90fe48239c3e0238d919388350c5b82098a93b6c2a0c1ca53b6d9e408232a56db09930f898246c1a3608f305798226c3d36083307294c5b62e5a17651e564f9b610362e6d8f798252c13d1266d8b54827a274db176504368acb264db0dad065487cc278db0d9b042d82e6c18b616c70fd38a60260db1f131894898627f5b0c010b8e8b68418b6085b06438251c3e8e08270b60832343dba0b610bfa822541ca921ad858e837742fba3d149b56c38ec1a760b9b062d82d1c128e3ad09e56cc2b45b022da1062d8251c3e8e3b2c9856c38ec1a760b9b062d82d1c128e3b2d8bfa82a32565b0d8d1ef282d1c59022d809696c23241bae34f09296c7c4c147a0d1b057985baa425b171d0bb2821b45382081d0b638271c17360c5b046385f1c190e09cd0f6e87ef414a9302d84648359a405b1fff057a833d43e7d37cd8fff87c5c1bea099695e6c23c46fea290d0464897342fe2263492e6c84344a1a3ccd040082e043ee608f305858246c3e260ba306d185d243e613ccd840087b0413820bc10698838c416622b4c9066c33c41a760c470f848214417693b4d93c083872569b08f104c987ffc5a1a08f9067c82be43df20e170b3b82e3c163e1e9f04cf85e7c10a60dd7054f835bc15ea09c91cfa821b412e2204d1826c23cc5989204d858e87ffc18160acb0fd5829ac1ad6099105fa823b4173208431f46837742d861f1318b4821527d1b0e4d060082f94604a0af3046583464185e0cd906488241457ea16c10bc8823442db61edb05cd87e6c10f61f870b3d82064176a0bd5044c4b43611e224f10ff84943611e209f11a784a4362cea1f031b064843610023a0d1a0682e026c1b085519c88308a741b1f73047987c2c1256091b1cb487dc2681b0b1d169a8a032701b0af30b554a0362e261f13041e8f4d45feb2fe50fb84dfd614ea21f119c88215257eb0d9b042d82e6c18b61f3b1d5082ac47d6939f58400823c413261fff131a823e419f20af90f7c8305c1c2e1677058f87a7c133e179f052f85bc413e2085304e4883145d6a0a31143a8246c1636171b0f8d823cc3de6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5305998338c4f1217c294edc2c7413260dd30b51880ac2f8536db84f782de416dd3adb966d8c9c255b71fb10b5c4cb6e1b260ba70f338cbaa59b709930f458362c171608f30f7982fcc123609cb0b4d87c4c2e261ed904d1886aa46b7370119ec8e7aa5ab70ddb10888296c18da2d5094adc2e6c47b1315b858e8264c1b160b8b0f7982fcc11d6169b192dcb0c418b9225b858e87c4c2e260ba306718317270b709850b718c2044b55205b847982bcc633617cb0602824c417b12b9b85d18278c18b9239b840082c742f9208e7045b8da6a733728ab12b84a66e18b6229a98cdc23c43d161fcb182587fc26d370b591d6c49a6e1b260e070fd3895ac1149229b8b7d87fec13b20db89a4dc8ff43e1d249b8f69829141149289b84c987a2c171608f305f985fac1236169b1a748208a6637396b04c948c6e13261fd30be98e4526a3709930b99822cc5237171311688208a42372781048e4f86e1b260a07068382e6c12b60ba705e38886e3da63c1b86368347258370cf1172887c24108a285112e54c06e4fd60c00900dc2ccc10453feb84c982b2c1136362a93f5c334415a20b911bfe4cfae113623eb9b2a8208a7bd71e6717954b7ae18463b6d070c497ae2f2237fc9cf5c300419a234cb05c885b027dd708450fc88229443960cd09d75c264c16863cd29975c5ecc3da522eb871d85cec1736095b0b638319c51d7265306c94c3ae13262b4b05748292c1c9608f3057982b2c113608cb13158394c1c0a238a92b5c7c143da5396b8bf58246c18460dd30f894f9ae2fd60c229735c7e9c45262da09335c33c41b36085b05cd8316c140e2da11a35c26241149246b84c98292c12960d4b047987bcc13e6089b040d85c6c104633ab861187c4c2e260b3315d84d6ae11760d8892d5c264c3f96089b045c886ae2dc60e529f55c264c1bc633cb048d823cc3f96089b1325822e279573d5919e54b2ae19e209db069d8fd4a7157090504524a2ae1346212b139587c4a7e5720d119e54bcae3da6372b857685eca4e570d1b1d95c2bcc2f952b2b86008798414c20a589e95c300419e20cd1056882e443f2223929895c34842d81212b8b3c8268c140a17d89b15c394c4c5709431ba04e8ae3da60aed04368387244570ddb1f018347258570c01057a8334415a21791068885b0240570cbd062e4ff2e6f96091a97e5c5fac6f9708f315e549f2e1ca625c1062e4af2e3d16314099e5c29e41bc617129ee5c334418b235cb9b5085b6a4b97091d045282f1c12b60d0690e5c241c14b60dda9765c5c741aaa32cb071e87b7255971f89048e4cb2e2e3a0e55043e835525997171b0f894d32e16220ad09265c33c41b36085b05cd8316c2db60d3b056887c443e113b4b92a085f0a569708d7066c82c3a46970d67066c87b9a5a970dd7066c830ba4a970b1d1839827a4616608231f25c7ba42fba16bd062e4992e130a0e529d25c7c1c190e0a8705cd8316c14b617c705d38271c1b4e38f29825c36c43d0a1f389fc5c7a2c1b1608f30f798292c11d6307304f448e2e15060e189ec5c290c18b92d8b8600833c41b360e3b0b6087c243d82210a9f45c2a6c43a52e8b8fb985bcc1be608f30f7982fcc2fd60a9b05758874c6b21248b85038381c1a0e0b9b062d8256c2f8e0ba704d382f1c71e52b0b840187f0a6617171d072d8d02c12b609fd0f7e8289c3db9290b8f948386262170af304154842e11123b409f05cb9a442e52e0b94748292a6c1737f319054982e2f523df30fd887ce264170b1d04c98248c164608b89a05c366c10b63c6d05cd8316c2d4e1fa719298b6826fe72ac10fe549fce67e60ad70fac85b5a67e708d9066c820ba7be71fcb0415823cc15e60a4b0fb58c1cc3dd121f39b3485bca7de70b37046c829ba6de70937046c821ba75e717d7046c87aba65e72973040048bce5be20a4a9e79cd9a443a12cf385d082e0269e728d306a5493ce102626d09c79c5c74195a0d1d048e8c94c5ee71efd04fe87b724ee709630f6e4edce1802171d06c9830a414520929071c836e42cc629d294b9c7dcc7e260b8090b9cc9c47ce71e8b06c5823cc3de60a4b0b79889ca64e70d4b1139c7ba410020b1d043488d0479c60c5c9439c220c18b93073858e82df460653fb385f982bac18b937b384c985dac11d608f30f7985fac15363a8113b68df024b67234104f48a6ce2e520b8098d9c2294140e090705cd8296c4f260ddb05684aace182a0b809959c2f74157a0c5c9e59ceccc69652cb38bba82cfa69670b1d0fbe835f418b928b3846485f5a61670e0b0685823cc17e6089b060d880ca766708eb0f798362c62812333847a87d7a7a670ced05384b4ce1c960af30465494ce3dd20e53150c8292a626736550f45484ce2e3a0d930bf18204c3da61edd0fd38c8ce18b608269119c5dd4129d3c33851d87fec13720db90609829c25067235316d04c0ce11fa0c5c9019c874c18453fd386c98b6841a3a0c5b0b638e6841736166305d387b4a5ba70aed070e4d74e3f4e1ed304e38ec7253a717e30f694c74e14e209b890e9c264c10e635409769c226c153608f30f798292c43a2172904f44f34e4eda17c29669c214419e22c9106c94e34e10da08349469c27cc151530d39e608c9c241a70cad15a94fd4e3e121f9106684dd4e7c060dda93a9c2b8c41313b538448830d256a73f01072a88d4e18b60c869ea9c281c120e0d0705cd8296c12b60e3b06ed82f1c56012e5391fe826ba6ca7168306114994e4aa2091c9d29c5a0c10360c229929c364c3d26169305198d14e3d661ed29229c23cc3de6089b040d8394c15060c2297c9c256c144d37939a4985b024f270c0106788366c1c7623938b60834443e112d938bc8833426b2717690f8a8358273270b6304c1824ca63270cf1069d87aec5d272d910f844da4e3f0a1ed29349c364c1b120e1d04428bc424527096d0f694f24e18a21eae9649c7bcc1995349386788366c10b60b9b062d85b6c5c013f13840082c7413260acb0bb5831744a820c0318fc82e625a270b1d04c987ff41006) (ReplayFast.packedGroup 6 0x1fea96a7c2a4416da0d8892a7c364c1c76173b05cd8256c2d8e0c67048e8347415da31109527c2bb414c61ed29127c25b411ea2da09627c200410aa1fc104f44e13e2e3a0d9b072d82e6c12b616a705138bdcc2d253b8f86fa8fc02571f09a71afb87bf42d253d8f858e8fc3c511e0cbd04de8208c2fd6081b047987bcc3f960b1b06a287ce43f6e177905bc8243c176e3e3704d187c4a511f0b1d1847c3174528e176a9f87c2c74701e090f0bbc87de43f6e0bb71487831743ed60af30415835141971290f84c9829a415721fcb0415823cc15e60bcb0bf58326c184608230fa28310c57621fd89c07c9ddc522a17129807c8ddc1325200f847a8b09c5fef08c90bab4dfde1bea0c5b1b804efde3dc60e4d048787db46bee3a61048e4d7de2e3a082704d387b742d26093d05494fbde2e3a091506768395412aa091d069e85b1c3dba0b9b0be34d3de162a16c0927bc5de43f6e0a690f748d3cc3ee13f779e8b8ec9c51d537778bba823da4eef0993043c891ac5aee2377943b82e4c70ed2d77858e8264c7c6e231b05418374c3e260d1b058d82bcc3de61f8b0be58206c3fb208230b5485af415d124778636824ca70ef2e37058e4a1de606e3a36983bc2a6c1ca520779d93834727f6f089b054d823cc3de6092b0bf5823ac476f35d704114f6de3ee616f3047987bcc2fd63e8b06114c6de15ea3b27048e4fade3ee616f3047987bcc2fd60a9b1c5b4cade12560b2b047987bcc1136081b1c5bc874c104528b7867882b442db61edb06ed82e6c3f360a5b071d82e9c11760b8706e3838d41c3a0d1d0b7685c344d261f089f1bcc864592d2e37862e8d69c47d6176a9d1bc2c7413260e53198d823cc2ed63207062e87c4c45a23680981bc2c7411360a9b047987bcc2fd6091b04758de24184523d7857a8d79c764e3c1a9aebc2c7410aa32b30fca4a75e18ba0c4307294875e163a09931fe58bf2c3e260c2304118374c1bba35a69e6bc2c7411360a9b047987bcc2fd608eb1ac84835e2e3a0d930b918228c2d192757862e8ed5e1886082295abc29a418b9335784368279415193d578b8e8364c2e461f2305494e55e1b260be30b59823a414b13e5798cb8394a5caf0e1305494d95e767223d8932bc29b41a393a578faa836d254af16db06ed82e6c14b60e3b06e38846a48af0c5b04d34e15e19e20c8917134c15e1b26281710088d25a5f2f0cf106c985b6c1bb60b9b052d838ec174e0907124d87c224b2f0c0106688d32c73c9319786418308a432f0d9306ed8844414b60e3316a84ea5e1b360e3b1d004ca5e154a16a504ca4f25e55a217ea964bcd69c104534979f75822946366090705c88296c7a4d3f178b638e40449cd371792738e7ac1a3a2b178b6d8b20444cd23179ea08599a7a2f0ba7063382e6c12b616db0b6385cec560121179760825ea7c2f08f30f7985dac10360c23041187c0c7b1522178b9685d7a782f2417058e4b05e163a225b120bc5df412fa0c5c940bc2e9c3f4e0c6705cd8316c12b616db042d85cec7a5533e78400823c413c20de105cc4d79e1802171d06c98314419a216db06ed82e6c14b6097b0b4387e1c174e1e6704838371c640227669273c5b1c1b8e0b9b052d838ec1bb63d2a97b3c5d9471a537678b63834724ecf1ed319b385e9470cd336786788364c3da60aed06228230c70ce0e1d196d8229414b2243118338af1c3eaa1eb904c48b0e244cf0cf106c9825b41c663eeb0f844e19e15da08c30bda4c19e1802171d0514838a4111e0c5106688d72c10b133a7849a835d2474f09db16558224415a135a7858e8264c554e0e53044d82a6c11e61ef3048d823ac405617129553c2c7413260c43059983174784e17129253c264c1596089b07298250c1b0a0b989793c3474123a272786368bc42764f0dc716938296c2f223d2786ed833425a4f16c706e382e6c14b60ddb066882b4410a227929713c5a2444560ad09313c5f1c17360e269513c30042e2208911bc94f09e41a2176a9613c33c4174e1fa7063382e6c18b6095b0b6d8216c2e7627c786688b0ac4c012bc786288364c798e0cd1067685b6c1bb60b9b052d87e1c174e1e6706e387ed464021ed3048e87d34188a17b29e63c364c18a20cd10b6d82e6c114e0ba70f338284c64021ed306228dcaa768f08f104c985be43db12347858e85a2c72e20bf3065e87c6c2e252947847987c2c3ee12147840082c7447f62987048b879dc11021e9d06a287d14158a08c90ba48352464e21e8b04c5823cc15e6091b06258cf2c75ba096899c3c9d4c1ca52387980d87b6c56a21f9b0f36822446b552987934387c4c2e3609f306a582d64620126878400823c416b23d070f68827441ba20df7158382edc16f21fb70534835147e561fcb190385b8c19712b0784d18801c3e8a0bd89e83cb81c680e210714838e41e7f1632709483c7f9c16f217e69083c268c4df631009703c29a4680e3f2b190385b8c49a13207858e8264c2ed6089b192d4d01e5a26081b0f798252c620130078fd8832e2400f099305e585f2c11e60af30bb58226c1a362e3a91fdc200411e2217b04c0827441ba20df719bd82d6449f6357b1d1d89bee13260a4b06a5823cc13e6176b044d85c6c5c7524fb9455888ec15d20a4b04a5823cc3de61fcb0bb58206c53b60ab899bdc7c4c2e3609f306a58e8ea6af7223b05748e16c14962a1910c0485ee10020993105d85a04172e3ebb05ac82ba41496094b06a5823cc3de609f30bb58226c1036171b0f8985c4c53b621aa9dddc2cd416852bbb8bd68359415a923bb858e8226c153608f30f798246c11d61f1315cd85c4a7d770993111d82d6415d20a4b06a5823cc13e61ecb0bb58226c2e361ed9112d8a2ac1ca520bb939d82d6415d23191168949cee13262a3b1b1d82d6415d20a4b06a5823cc13e61ecb044d85c6c3db2399b0b894b8ee44b60e529b1dceb6c51563eaa9d1dc2d6415d12a3b911d82d647955223b858e8264c6db60b5905748292c12960d4b047987bcc13e6176b044d8206c2e3633db8f8985c4c53b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b062e87ba41b7a16bd0fca82e542e6a08ed05c9832cccf021683109056486100208f1058e8264cd3820c810f7082f842fe20c57070082c0415e26fc106118208c80820a8312aa831742ed61f6b0475833ac11e60af30f79827cc14960c4b041582a6c1b961ee904f48394c12d20b290599822cc2db23006b7e0c2c743ffe17eb0ff58206c11e60af30f7985dac1456096b04a582cac18ba1ee906de82e54cf0208d517a782194bc020e050bd65670618b61ffab4e0c2c741326554123a08248c1a460c530b4e87e4c5c161ee904f485ca4a98208013a608208ca58221f305c054b0610020ba12060823cc1856092b33c082e52e98378c10400553061002168306119e3062fd608f30fb9829ac170209a105d082d32818308ab0f55837ac16aa5a80a7a0c2ca4100a09e9189785f628e830b1d3ea08308c10461fcd3240831746bae16bd1c085f506163a17eb23c08ab429a830c5b11775d506179a0b64aaa0c200411e2099304e88374417a20bf1040785c049882176b0fb5823ac6f6608f3057987bcc149617eb0625820ac15361ee906118208c80820a8304b48860416662b5ea620c2c7418ba40410bf58206c11e61ef305358252c3dd209bd06de82d3280830b1d04c98308c10460a830b5e8310c4a6567818ffa82d928f0308010bf58206c11e61ef30fb98252c3dd209e90b348a6cabb030801058e85dac3ed60aeb047982bcc17e60a4b0555827ac2fd609ab05f5837cc3dd209e906118208c2d7a5a8105c085ca4a5021e82ad40c20042d420ba10fd48eeeaa50308010fe08370415a97c818bba8d5bce6016c8184a58879443a17481844187ca473216481840085dac15d608f305f98292c12560df30f7487e54589e2cf2af80c2c744a820c5d0411821a4655d6701867882bd4f603091d057685bb4497e1f08b980cca0445de16c7062d82e6c134e0ba72680c5a4cea031e932a80c5c741b261e63053187b7417c61ed2a480c5c74104e09a70b4987a4c3fc63180af00c200411e216810f7083784172e0c570f738325c2d060d190fa58232c11e60af30bb587fac69660c22a600c7f5c1bea1f5eaa00c92fc18b6085b0b7d87fec190e082704d38fffc55fe3d6f041b4fffe1802171d06d282e943fae20d30faf4cffe73fe08a506788364c110a09891a1e4e7fe1b260a07068382e6c12b60ba705e387b4c12da0d1c957fc30042e3a0d931c2b8f45c437e1ed304b6822141a3a16c70f638371c17361f9b052d822ec2cce0ddb06c48bb3c19a227931fe987b7414c2176904ec8204c2f71367f913f82d642d1e2c3f05c287c3a44ff0801058e82f242f92082905ac888fa50ff0ac519388c4cc10453fbf85ca8df2c125537bf86c9829b41a3a16c70f6382e6c3f360ba70b3387b4c110a0a6317678e682437f0d931ea98f45c3da6096d044283474114a16c7127382e6c180e0e44925fcb9ac1b2538bf8f458362c617f08f30f798292c2de608eb149f49cfe14c63b3f863683232567f0cf1069d82dec3e1208450fc8831624a7f0e5b17c987b72527f0b1d0f748ad5c10021ee910f2881ba4c7f1e8b1a6f823cc3e063e6a911fc31e4487e0ae8961fcea046caa21de921fc264c1496094b047987bcc3f96081b100d822e24fbf0c01057a8247478da0dc70b608296c1a420ddb0ba84e77e15ea2c2694efc2f242f920ae890efc2004163a17c90fe48ffaa4dbf0d93057a8ec9c584e349718888347259bf177511754d37e163a1e8b06c5823cc3de617eb047589d5a5ebf08f51f7b4dd7e170a08a493afc8bbc7496236e95afc26141971335f8ffa8218a46bf0b1d1aaf82f625abf0b5912af4d57e107a1fd892afcf97c2e4a32011d2f8803c2eed3e5f8f3c88e7c11ea17771d2fcc97c3d8a225e992fc33143ee1225f8f858322c151608f30f79827cc2ed6081b0b958ad3a7f3f0cf115378364a6f3f1e790fb889f4418461f031bbb48e7e5fde094911778316c3d8a0b1d158f89a7c611d219f8b8e8babc793e23cf06aa49a7e613e090f0fbc82edc19522ff49e4fc300465962eaf057282554513f17150b604c27e163a2147041e87c4c3e360bf30b4587dc2563f0b1d130f8243c3ee21f0b054585a2c11e609f305f985dac1a961f1b1462831724c3f0b1d0fb887c2c151608f304f985dac1a960c5d04f482774195222c11cd04ffbe1ac639a097f7c22f41292171d0f6288bbc18b6082704d387b7463de24f7048788d1c3ee131ef977787dc45ede1f0a9777c5ddc3ee2234704878798c65df2eaf0f4948bbe19e20d93069d8271c3f4e2da1048e831b414da226e9fb7c7bb43e112f6f8479829ac102a346f06a64adbe3dba16e50b6048dbe18b63d6f84138269c5b5d356f86788364c2f8e082705cd8316c2d8e0d3b0fd38b684123a2a6f8f36859b444df32610f844f1be3e520883051e4d1be11c63bf69237cbabc12a9386f85418346250df1edd0b728d3da40df0c6905c04febe4caa099297d7ccfa45a2537af86008cc2c775f0b6115d7c5d842d8133af85c088ebe2cd20c5c9ed7c932c6e2d2daf8b8e8babc571e39af8f49825541aaa167d0f9e87b725d5f2f730b8e4dabe15fa0bfe9357c2bf4127d3aaf857e87cda555f17cd0baf4cabe4ea2081a9157c5f34157d3caf8be6822fa595f0801058e8264c154a16a5068f8377c2ebe0995195b824ac1656172b047987bcc13e6089b040d85c6c6755392f863f879d43e6d312f9d958392a425f1fd905e585f2c11e60af30fb985dac1c96222f858e8c73c585f1ee90b34827a419520c5c9417c7bd415a1302f869e87a4a405f0ba7047a82e6c6ecd37cf848a87b324f9f099307298955467d533cf8ff482162479f0ce50f6e4f73e19ea0e3696e7c2c7413260e23049182c4a539f2e8b058e4c73e10020b810454827a25d9f0c631060824ca4d9f171d040985a4c659f0c7d0bdc48b3e1a9a0a6b0479824ac3f2924cf9f5085c72719f0af5041b4a33e10020b1d0654822a469012f4f8b418308c7a9e1ed49da7c5e6410312b4f91db8308a669f0c230b6a8f53e701a) (ReplayFast.packedGroup 6 0xce7050b8345c2d2e09970bcb8295c1c020b01057887bc416b24648af24cfc0418b6085b06438209c433d66499cef8c8028c931e7935245e92611061f2916f55a926163a6c890fd9829cc43a60d57044d82a6c11e61ef3070585e2c14960c2b049582aac2fd608eb181087ba413d20d6705d4834a413927e89062e821a42d7a0dbd05348379c3f861fe7046c82e142ef20af50628906243e2e0b950fca83734b3121ee70b4199e02b3130c190b5483764e7c217e314cd88bba83130cad3cf85fa26163a1f290bee830f419521ee711a585b542fce0c97048287de413ea0c91202883734195a08550f8b5b226163a44910f8b9a3c460420d6704e48df34f2121f1d3a4087b9c46965f0906e699d42be13172d35848c80416e67f5106ab8379c50ee351b10945ac26163a5d9106118206c3de6094b058d827a41952083d0bf387c4c1aae1f793cf85e426163a099329d893bc493e26c0905258252c9062246b047987bcc3dce0d570bb58226c10360cad062e97c041846082306218379c1ca67f5135385b02618020b1d0f74827a4175275f106ab832b4f3e20dc50fbc85de42fce1fe7059485ea414d21ee706f3831742ed608f30bf58208c10860c51052c825ec1af60b9b0fcd85b6c2f363baf11ad5d7c6163a300f0b5e826f4523579f19bd78e92c46de3700a4f8cc80416e67f5106ab8379c601e246b3778c21a43dd14ef186e69bb4416064f7105128c804174e08673fa882e6c14b60de7053d831ecbe0237b3040c85dac3dce08f30b8c8292c1a5209e8b478c382c12160d0b047987bcc17e6176b04a58306c4a954f718678829446f9a53b12ed8837143f8a77b10f73925c411e60a4b0bf587ba413d2082305d4834a410866e61064b8320c4aaa656106f3525c6163a09930bb58226c18ba5f0106f39fd44f8e2094b0f798206c10460c4307299a9c618a20c83064b8324451d6375304685f1c6163a1fff0f74827a42d7a0a6906948208c3fce6e610ff585de4192e0af306ab8320c145616ab04b5828b4577577b1858e82a0c90621ee904f482ca4520e663105348f25aa763234b046c8379c6f665f00aed8c2c7413266b31064b85a0c19061ee737588292c129608f30f7985dac1136081b062e8ed5c1ca56eb1858e8264c1b261ee92c58823cc2fd608230b5e8955479ae0de707299fd441a661ed30f82952c47dd63daeaa58c30042ec20b611cc185b02b1630b1d04c98364c2ed6089b1253831741ca60de70534834ccfea21fe70f6982e143e0a3e1b04525acc6163a099306c993f443dce0a83241887ba413d20b290bf3998c42fd608f30bb58226c494e0c5d07298379c14d20d333fa887f9c3da60b8505828cffc58356631858e8264c1046404112aa831743ed608eb067582bcc3de609f30625820ac15360dcb04b48394c2db20b3305b88ad7a90630b1d05258252c11e61ef30bb58206c80820c5ca7e8c3244e3a240511270834a43cda09e9068e8292c3d8e0dc705e3823cc3f360a5b04ad85dac2cf60ddb068397c04113208d1045285e641bcd71d1860085c143e0a2a6110888316cf8a16ed186008308c616617eb0ff58c08411e60af306b385dac145616ab04e48df34be020de7046c9fd44640250d1064b8a3ac2d8e3f1705cd85d8416c22d40a868c7b54669e0a0d06b25fd4618021fa7140b8316c2ec20b6114f259d4618020b1d3a4087b9cbb220c23185985fac3fd6081b1810823cc15e61ef306b388d2c113616ab04b587a6c12960b1b04e48df3413d20d29061e832a4107a16d50bf38325c120a0c913a289014464020ba70fd382e6c18b616db3e28c216c11a20ad10bd08aebae8a309930fff8a41c3ef20d57058985b8c145a0e5305d687d14106540519270879b41a3a16c70f638371c178e0b9b0fcd8296c12b6087b0b3d8376c1a0e0b1904688ed3c11495d91858e8264c2e060ddd0bee87c0c13d20c9705258252c1a9616f5047987bcc13e6089b12538242c1036171b07298379c604208230fac8359c166609c9064882c4c18a20d57046882dcc99230ddb15a88296c3cda2d50a248d3c443f9a5891858e902441846360d040d830f45cd94091858e82f742fba2dd9042a53c46f9421ee72a8883734d622300f2d88c7cb41aad6b11858e98c44157a16bd120858c46163a0823195b8206c3f2a1ef306de8ed42aa230b1d04c990e84f1c26ee104118cadc2fd61feb040d8306c11e60af30f7982fcc3d96176b044d87e2c2f960a2b0b558252c1a165f010f74827a460420de705d4836f414d216a906b388d2c172a1f951da387f9c1bb209c905c282bd418a26de13df09cf841a660e53131c85dc44a417be184c99c7841ca60d3339f0c9a6c18b639830b7d87fec13b275e0b6f0c5de41c5a0d56baf0c300467fe26df04dc8b56c3f4208d1058885b02e3c309930fe98374c19061fd9070682d92ddc30b1d04c982af42d7a0c430f748292c1c96094b05a5823cc15e61ef305f98226c1456081b0f958394c18460b95064199e02f1c30b1d062e85dac3ed608eb0675823cc15e61ef304f987c2c2f160a4b05e5830ac125609eb0bf58312c2cd60b6b054d8372c10d61ee904f48308c104616a9313091182cac30c51052c825ec1af60b9b0fcd85b6c2d8e093b0468824743e222780b730c27d419220c99053d859ec17361f9b071d82e9c3d8e7261868e949867f3e091cb130c264c3ffe1f330476834d41ca60b950fca8320cea81446184c987f3410aa4fa1072987a0c4aaa0b330432825a417ea1fb104a653e8613261fd306e98320c16ca17310fec8c97c16721ed8b9d0c5a1c3f0e1f550bda50e8616e60d573b508308c104665a10be68c03acb430b1d04c985af418860cbd0f748292c1a9608f304f98226c2e360e5306e982c4aed430b1d0bf58206c11e61ef30bb58252c16560c5d0f74836f41c5a1f94be50c3064d9415ca1862887e62d9430b1d04c99648491420c2304119010415061f3313e552286163a09930fff85fac3fd6081b047982bcc3de61eab06b585dac13360a2b0b55825ac1296)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9b052d825ec170e0dc7042c8ed4c116a0e1cb9dcc33c41b36085b05cd8316c2db60d870b63834ec3e1208910f368ed4c11a20cb5070e526e610020b1d0f8582a2c11e609f30fb985dac1a960b8104f487ba43e5223aebd5cc79b42cda1f090f698211448622bd111ec50ae610020d1906e083862d9730ad106689d2e62f222a26aa5cc2cb4770164b99c5f8c9c2897339e90f518368c6b4e3d7110b45c2e653d21f130b8987b8c63d22168af9cc387419e216ed0f848224411a22693065a85c3476a56b398ff487e62967316db164090ce2a6730c6d217458ce69a720d92a19cc33c4d03231b7369cc29b44f014d39b40c89c9c636d553984ba879d4167d45398f5a82472f2730b1d0fb9837cc11e60bf3052582bac13d21ee906548ad5adc73173b11758256c18ce3200b31cc5fac103608f30f799a8e62ed6094b11395c8e6d93271e8a91cc33c41b260d3b04e38b604155a16ad040e5d0e618a23dcaaa1cc30041aaa095504728d3dab0736bd912738c06ca5b22196a81cc7ad42d220b21072a5ff665d962f66afecc21b41a3a16c70f6382e6c3f360e470be385d1cfe316bd9980d88e1c70ae2b50a9ecde9243ffe5f013ea085dac3ed608eb0411823cc15e61ef306a1879ac16d60cab047687eb416aa5d80a0ecdb26496b2356f062d8321c128e1f473f8c59b6611920d36a36ccdecc5da621d33a4097c0295b30cd1396cc59842d8152d98f3683472c5b30ced1be750b6612f27cd998a087a2c1b160b8b047987bcc17e60a4b0bf5823ac2d3670d8a46cc7ff4561570d990e98208c18460b1d1f258fe2abeb34b59364c8316ceeb30c8704a387d1c104e7f18bdacc271c3f4e3201147552d663f4e4e58b9acc30042e3a095506aa82c541a2a1f65129f85b02eab35d99364c8c804174e1fa705cd8316c3e0e0827358c545661caa1f07064382e6c18b60ba7272ccc804bc31765986c58f30468623c16a32cc308cc8b20992ad2cc366c10b60b9b062d85b1c1a762b80a12cc8e0412397c598fc38211c17361f9b0b6385e9c51d56459abcc89db288b3171d04138269c571e2eaf040989dcc3d25605984bd835ec17361f9b0b63824ec2f4e7260abccc2c7410460c2306218a1cab733091d108b87e6297330c871eb75ce6610da1765068e8355446a609c6aeccc5bd46ade5e19364c8316c190e6b18a2ccc364c3d26169305318d14a9333171d0b5387a9c17361f9b072385f1c2e8e17f50f6e8798ccd331ee5064651a6610da1765064656a661b2609730b3987b4ae5330e353e4c8361c4bda3200be4cc347457820e34b64cc216c78da0c5b069d87e9c7f3e2da0bc4cc30042eca0a55048a82c5469c227fcb04cc23cc1bd60b42bf8cdac64be33171d043685d941caa32cb048a87b742fea093d06465ac661802171d06aa825543eca08e5144f87b72ba330cf1042d8f1b418b616ed069d90ba4449e1f08ac8cc300415c2178106705c4663d16289b04798cc6a82332eaf3e405f866dbd208deaf0cc34ec138e1fa729308b682ac330a512c0c9506464e21e8b0479824acb8327c190baf87f341b297c19a9b489abab8330b95057a9b3a4e3d2175eaa0cc33641c5e168329f49cfa2b03353e9240c5a06615ea2076a40cd6fa464e217490f45823cc3fe60aab0bf58308c2d060af507088ec9cf6d20ad4adf4c33641c5e168339f4ccfa4184553e9935785bf42ebe0df52274577a6749658e8b6f4d1ba42fae69e90baf87f34b3d145e986bc833f4595d59e98b7e935a2d3d30a9506fa947a2e3d33baf0600547a61b266ee91cef8ec9c442e2f26b774c30042ec20b610b608885cd9d146e985288a2caf5d309150676824742d8e0b9b0b4387e1c74ad42e99ae98364af9d309c71d8e993a2d9d3085b1e368316c15da64e9925f8dc4289d33a4b1bd7963a67ade68e9862d923a61a7653c8b874c5ffc7aae17371bfb8269afed30cf135b48314419a216db10cb82e6c7dd63980bdb4c26b41a395b698454881bad6d3088f0b6b879bca6d30df53cf858da6100229df058e5f5a610020b1d05e488e6a9ad30801058e9e9a4154a16a504d28347c10aa092b0479829ac113621d305ac8264c790632b706418394c3e660b3305265e9a610020b1d0fff95ca4179217c90414822dc131e0d8f06a785d3c199e09cf064e901a41cb21ec50b748252c9f521ef31d298ad2a80d377a9046b85d642dd24fa99be58292aef5309c93ad4821e4e75217cf053982d64c15216e8b9d4c7de42ef20c8f0b4782d642dd26da985258816c1c9575a9a2d485b14678221d2a2d4c264c16b216e905258392c12960b4b047982bcc3de60bf3044d85f2c1c36081b0f958308c104608550b418320c10ca0b0f0729834cc1166367f057a982a42f9e1fa305b987cb47c3608a50ffc824143cf217d90647582a612f2246aa054c366c10b60b9b062d85b1c1a766700ab94c2d64100208f1259487b4413a23a5ea594c20043d8a6fc927e4954a4c59258c9042a87e5414ca2ab2aa94c200411e20b1d04c982be43df208533a14821543f2a0a653e14823cc2fd60c2304118d75c157a1f6b057582bcc17e616cb05f5837cc16862ff905c05f0a610020b1d0fb985dacf3917429858e824ac16561f2b047987bcc17e6176b040d82d2c18ba08230b5e879e43dd16fc986328a4329f930b1d3d64824ac7c2e0b2aa3e4c364c15ea73c8ade4c5a9c15256bc98fc887e62979325ed0b6d5cf2670ce221aa9e4c271cce0163c986788364c13f20df904525b7263cf62b3f0b8287c44113165c986368298c1b1979c9862e82854170169c984da8bb043f0d71c998a087a2c1b1608f30f79824ac2fd608eb15a75db2614e6589135888c03a8d9358913e645eb2610020b1d042a87e5418ca0a6533a458b267b6e0c8326645f326163a6b11324083172999309930b798a73c7d6e1ef306218c1dab1930b1d04c9824ac165632b7047987bcc2ed6089b040d8308c3e060c8314eb59d263fca17e51a405ed26100208f10fff83204150216810b7087b8413c20de105f085fc42ece) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91f0f3782e1418a26e9510b482054fd2a49150fb9837cc11e60bf30525830ac12560aeb290288d62fd2b16692f4acb82c3dd16e958600833c4163a1f1d04ee9fc54b12a0ca10b6085c44144208d10b6d87b6c1bb60b9b0fcd8296c1c760ba7045d8371c4d263b4cac4ad24543ee60cf3047982bcc14960c4b2c8a5fc562e3a6cb911d385b6c18b60b9b0413825ec3dba0d690fa182962962b08d9398acf82c3cdd5315854c88ff2c62b0b1d17348a7a42e261f1318f48d46418b95515846f831fc11ee791585399c2e2b22b09690f745a4562cea5728a48ac2004ea0a0b80a88ac21ec12f66b38a08ac281c120e0b9b052d821ec12f60ddb25fc5985610f6097b19e75e85660620983071a5a85672060c00a50ad92e417dd7215840c948561802171d06c985e042e2249e523f282294f5ca6ae50538821442dda0e1d0b3687b4c2fc624310f6e837944ba229d1045083214187267e58fb4836e28fcb0c01067885c741b2617850fc287c2414e21ed30f3689a4c11621f2104ec8ace4186609830f6e8204c659e0c92a4f2c33c43ce27ae504e29db943e122f970b76859b41c3976e58678820243cda2dd307225eb96114a23d93572c33c43cda0a89134954b962cd21ee8b172dfb143d7d42e5860085c74faca6a650560828a41c5216b70bc785b3c179e172d2fb285f142e4a0b73190098914ef095f658f6290d94828a7765a3b283144cecb3e0b044751d96c9723e0b0f478223c2ef20b8529b2c7e646d4246a4a1b2d9b143f9d7d658600833c42fc21fe104088342410ae0957233285cb47c160be730b28236411a161658b6d8376c17360a5b0fc382e9c1b8e47c91f0582f9a8ccb1725190092f2411a16a658b8e8364c974a0cdd05018380c1a0616d30ffb85efcf0ca1fb305b999b141bfd7865b4329fb141bfd6865865697e9411b250659f05831bac0cb0ced2a5c82454d3915fa59f05831bc15325ac50b979b72418b6085b38f492ce473d54ba5860085c74d94a0ba50bd282ddc3e3e0e3f0f629729416e60cad1f05826bc11b269a58628992e41bde177905c29069619e246a505cd838ec3f0e386706da8cffc4f0146a5867885b6c140e16c70468822941a3a091d0f448953c4f015ca5b362834fad94b0cf12992838241c1e0cf70f629a29416e648a4b452dc294914b66c506875c296e64a3e0b06db96b143d6e77253792c5de4c9720876bb92c922c64e238bf1fc5821dc11520b851c5585edae64b0cd936c254c96cc4a172507128236419b21ec5249299494d50a08aeb292da494195a512531c28debad24b23fd2d4252496105e5ac505d75449619e24b99062d82b6c13b622ef060485a44b84a1750b312db71412260b7306568364c9f8a4225066995d14e1d14225b81283344b84b0c010bc885b041b360e5b05cd8256c3e0e16c70513914e4f18970258b6d8276c17360c5b06cd85f1c190e219ea7e2dc7a41b36085b05cd8316c140e16c70b53834ecbb8a670131e490f162ef264b90f7757716ae8a3d56b6e2d9714fd8a17febae2c2c541bfa0954b2e2d7b14838a51c538f48216c18b6172d1177547162e5a61c59e8b98ce2838b0b5f3f62c29cccd895ec58fd9879cc1ae64cc505af99b1653d21f1323c285c4ab58b16830b94827a414960e4b047982bcc2e9608cb0bf48bb92998b0d930f6987e9c18b6085b3d225e316195a246eac62cbabcd63168c5b2228bd9a918b171d06c991d142e4608a32ba28f55c3d4e1f9b0ba391a62ae8b1779325c8387a8e8b0c010b8e9b2646ade60593f22828a41c5241450678821b42eca0d1d0b6382e6c1c762e6910b98223c18a24a79283c87e642f121f08a0a2c33649b097e45b8f48babceab16e45843696114191a564586b187ac2cc8b08911ff0519161bfa0a54bd22dc7a473bd5a458600833c42fa20c31070796112c48b0c010b8e85e9cfea21f9b0514838a41af65ca0b222c2e1c888b3d41068e5e11611b2301aac22c21b42e5a176505468d7945b4160458b9697864d9320c5b38f48321cbfb177858fe78223c14e623fca3c2c7b8c15c6315b19385ae163ffe094b1441891aaa70b0c51220258e16d50a0a2ea1c2c5ed41b6a1f1506615b616d50a1eb6a6c2daa142e1d75858600833c4f90216c10bc89da14830a1fb50b7682bb46f7e1f08a0c2c300412c20c6111ec822442ea176858b8e8364c158617bd20028d7dab50b0caf3542c5ca4720d4a85b85c82dfae50b0c0106788364c3f9e17ff323c87b4c174e17a70fd38319c17361f9b062d8256c2db616bb042d85cec2d8217910fd093c12de0b0ced14e053c1611a20891174955c162ed60d4b0b9594812f60b0c01043687cb41a3a68190b6382e6c1b361f870b6085e4418c20bb4ba82cc9c43d160d8b047987bcc1496092b047594812e20b0d9b042d82e6c18b616db0f9d8361c2d8e0d3b0fd397ce2cc0b086d3ffc5181610da1f2d340c8ca049bf263f937bc5481610020b1d10f2827a43dd20c5d0fe0836f42f2954058b3a935a2c80b0c910bc151016f7f24b593e2c929e418b60db5051d85bb47a6540058b598330afff30ac30f9683474138e0c5b04938269c17fa0892bdfcc33c41a3a22eb212c52fe611a21f99064887fa2c7f30c010bc8821442d82350339dc537e618020cf10b8e82b0c10da1f2d364c8d5bc1a3a22eb3e2c85b042d8e0dc70bc887e8418c20b9b052d85c9c1bb608d1044887c2447b216ed06e2829143f6a73010bde8330ad9f30cf1068e8e8542d8e0dc705cd8296c1c760ddb247cc334415a20d911ff8583e63fd21f09042287e62bef3089123bc5bde6180216c7253c82e6c3f422d40a3bcc300419e216ed057698de43e1208611dec58de619e2171d06c98324411221f09071d824ec1a760b3b0b9d82e6c3f360c5b052d8256c1b0e0d7b0413831ec18ce1fe90f6982164116a1f430f6e87b94d4f30983041a529e619e216c706e382e6c14b60e3b06ed8234411221f09042288f62c8f30d9305b9879cc1ae61fcf0bff8b09c3da550798448879b411a216db0f6d8376c1736) (ReplayFast.packedGroup 6 0x1f090f9d822448cca0d890bc882884d429796db2c683002b2db1fc538565a5b6819a6a6d065b829dc12ee468d34a65f9b611360a9b047987bcc1496092b04759481443a17a6dad2c833c2b4db3d570bff5a9b6a8da0b5f23469f1b411b23e0b0b575f1b6878a63c906838256c178e3280aa36d8b348d1a506ca236c7ba413d2234104349143290db0cd92ad65c1b69b9a764ca836d24b4178a082507128236419b267652cd65deb6d9324b59371c9efe4f8b20c5b0b6387b1c1b8e09a705cd87e6c14b61727045d82c9c1bb655ad84369d614c55a17112696566b6ea0a506530568ca042d8e1ec704e38371c17361f9b062d8296c1b360e3b0fc385c9c11760b2704d38376cba5a62ad9eab9c2b4eb0a17110600833c42ea208510bc887c242d821e6d06c487c84e53170ad90608fd44734160ad85a8821b4650216c70f638271c1b8e0b9b0fcd8316c14b60d9b071d87e1c2e4e0b2704d38376c9a5a5d2d8f379d13442e54d2d86008f55ceb0a092105109f264565a20c11fa8524b61802171d06c9968b415ba0a0307018240c1bfe764d04369ec142e2209213e4c568b61802782d05e7831041a824b59371c9efe418b60dc7046d8296c1bb608e12726510b62e0a0b18bc16c5c741b26764d2fe685c8c3e460a5d05ae998142ffd5fcda5ac8d5bcdc727bf9062d85b1c3d8e0dc72f2687d1c17361f9b052d82e9c11760b8705938376ceb994dcd843699732eb9b086d398a9973618020cf10b8e82b0c9bf2171104f282884f93208d1061a8acb4cb920b3d0428832d4156a5501196d85e0c3e1209c516a75cb3615a23c03367c58b361802171d05d285e943fbe0e3f234695336cc8a0cf1371c9f1643e1268cd842885bb41b6970cd843689a84ac8a0a8ca066c30042e3a0a73372691a34da9a0ba50bd2825dc3fbe0e3f05a08b94c11b25384a9a6d2134cf1a17130f899293416396d4daca6832dce171754d8b638371c17360a5b06ed930d2b29b631534a6c200411e21ed104e882f4417ee0c0f11cf5793618a25474b726c29dce1714e4d95f2833c2ec9b0cf1340c9b2e4636e1e6d0b6d85bb479214a4d8f7182b8c18ba32073a26823cc2e522cc4b626ded242cea0c96ba26c20042ed60aeb047982fcc14960df31b6852136d9021ef3040d82a6c7c521f13048d85c6c11e609f30bb58c9cacf1b0801048d85c6ca71a08f304f995c141701538d858e8246c2e3608f304f985dac1a9652e5062e55636931a798cb2c6c33444bd60ad0bcc6c2c741be623991fd952636163a1f7306f9823cc17e617eb048d82bac2e261f1314ed837745dd1468d84788264c921a08f9067c82be42df21ef9060b831dc2cee098f05c78347c163e1e9f05cf85e7c18be0a5f0b78827c42f260853044f87cb41abe0a732a0282a7c8e1a08d92d8651c36155e3be3328656c3618a242f506688a05c474e16db062d82e6c2e0e0e3b0fc38799cd0ea4834b286ce9546dc9450d840082c742e521f291a4052436fad2610cb886c236461d61f0eb086db834bc1a1f2d04ff5783614e63faeb706c200411e20b1d331a832042d021ee104f0837842ece0ce7050b8345c2d2e1797062b8295cf6921f170b3a8325cfbea08d911a58379cafea09e90f7487ca410d20c5d047587bcc153621d33afa55fd614960e4b047982bcc494e08cb07028e1bae7eb08050594827a45a660a18befad58d4a0ea42f506f39d7d63e5a4eb4aafac300419e216c706e382e6c14b60e3b0fc38376c11a2171104489a8543e120c610fd085bb43f6a23d9042182a142f0a33e70ff382b2c2f522ac0a17ac3144a8ea68f505cd8366c1c760b070fc382e9c3cce6875281a5a3d618020cf10b6d8361c14ce08d10b888224419226a15063082184faea17a704338319c3f360a5b04ad835ec18f6173b307c5f5d619e2171d06c99a9d41c3a0aed0b7687b4c3e12093b069d82cec3f360c5b052d835ec104e0c7b0ff4821643f3208b50fa1827143dba3031353c5a9d61b260ded0b3685f543da60db506228230c148e0a5904ad87deaa8eb0dc737bc8296c2e220ddb04685a1d619e20d9306f69eae2a0eb3b271cef9b2e42db61edb04ed8376c17361f9b062d8296c1b360b5b041d838ec1776087b067d82fec180e1f870be38799c1ab608bb0b3d8201c170e166704d38241cad6a7eb50f969a0d41aad7eb586f382064ed6a4eb591fe8355aed6b0b2d2e5a55ad618020cf1042885e44e9721f090b60879b4d5ca0d890f908ec241c395cb5867885c741b267335070e82bb42dda1ed30f848274c110a089106c48929cf42a0a31047987b743e161f710600826c43f621fe70bbc8d64ca42a16c0b99ac300419e2171d06c9837b42cda1e6d0f6987c24148a2431161c87b7413ba5e350b60821c43fce16850bd48ab0442a95e35860085e04e42a17790f38558d614e65b10b31adc8d4101e6a350f9682ffad46b0a7314f48b73ae46b1f2d35aa85d7c2eee62e4be1ac22441a0a0ab1185c530d619a20ad10b8882244886b0c011d4b833c2b06b08670f695a0d610da4835b8829db54a06b0c5127ea823442e225f7937bc838729fab0c01067885c741b2616db0f6d8376c17361f9b052d838ec2f8e0ba7045d82e1c2cce0dc7070e85bb415da1f090f6982214112226933d0a832c43e1a1edd0b608dd443e860b69330a5db5618020cf10b8e8364cd9723b271cef85b6c3db60e1d05cd87e6c2dda0aed071d821ec12f617c7045d82e1c2cce1ed30f848221411222693145b9e8541962170d05c187b742d8236150ff487d0c2f220b69042c5ad56eaaa6d553eaa9e454109e171f22aa5f556196e0a7722aa5b5563f9e0b5f22aa5d55617ee0bdf3c8a837fa8aab0801047895014aa2a625504c087b4413a21701048787b14612a325f0f8582a2c2d1623470479827cc17e6084b06a587c6cdf296255840082c749f2a0aa50b52822043d3a093f0bca829cca62a092b0b9587cac11e609f305f98212c2e360b4b37caccf2cb2294f95bc8a834fc1a1e17ff05bf87fd410da4b153882992e47c16))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fc38fff87f14184a09c52de1950141b7d5bc38f3c87dd4d23a0d930fff87b14d97216db05cd821ec7c161faf28e1831448d061ed3069782c143ede0b291c835470e3ffe1faf06288230ce87246830ff453b0e3ffe540506df9eb0c8d8777fd0fd75eb0e3cf20c510fba82524a2061fff0f6291a0c1a5e568332c19580c18020cf106c987ffc8a86097b06bd82dec2ef60b9b0fcd8316c14b616db050382bec2f4e1ffb04dd82344b5320c21044882294d42a1f090fd0821841c9209ed0f69992e4160a1fef04ec826e28a870c0139219590c11a20c21350a82184822a1f99045287fa4b5320c7b052d8219aac8716db06ed82e6c14b60ba7048396a6411497243860085c741b265783046885b6c3db60b9b0fcd821ec2f8e0ba7288a82e1c3fd20861062c9a8543e8608c3049087b743da609830719838d2af070c0106c987ffc18220c21350a821843f320a5906f487fa4118673f5063d87dbc14b60b052c1a5960e18020e3b049d82cec17361f9b052d85b6c1af60c7b046887fa418421f9904309a852ad071fff05c29380a8d070c0106788364c192208d10b6d87b6c1bb60b9b0fcd8296c1c760abb05dd825ec174e1e67045d836ec2cf60b870b338241ca60609c50be282114188a1f090f6985db41706093306c49e85419321721051c836a2a60776033181c33c41b265a99045285c143e0a1f090f69827b411860e490bd98296456561eb91cab5440e3ffe5e03057f829ccec055e038fff85de49c0764b90ff75d80e3ffe5603b85c82bfacc070cf10b64833243e115a0384e482bd4d1fa78fd36269a45419be087f047b8253c2d3e17bf04df82a7c152e7ffd043c9400c18fe0a73349e5400e2ef217ef05ac992e2fffb0b592bfe82364175e77fd8f3c8f82aaffb42fd3e7e82dcc3cf21f2d11778316c730609a7337e95bf42d8e0dc705cd8296c1c7616870fc38376c3eaa49fd1f0582eba93fb0c0106788314470ce08d11bdf830843e1216c106309a332adfb2f2706c959bf619e20ba7063382e6c12b616c70b9d94bf6123a6d39068e50bf699fa7cfd863f829cc12f270b8a67ec2dcc3e5a61c4aa7ec33c413b60d3b13e35e3f62ece6915067b5a3f611aa1e7921be5c3f67aae24571b80583f618021fa12bbe9670463256f7d8b3683874462e3992abbec30043f4208610fdc5edf62cc63692adbec30042e3a0ba50bd295332a6fb0c0105308f94286fb080104789acf4190216e10f70827841bc217f10bb38339c142e0d170b4b85e5c14ae7b4905ac9a9f4921a1fed0bf685f14144a1e7306b990bb4f6796a7d8600833c496b26c99371c8316c134e53bd0fd985f14144a172505b9879cc1ae632013d9e8355c174e17a7298a82e6c3f367b6d06f385b6c2d761e6d05f6831443e1208d1072485c443f4216c0a9dedefe4f8b216c70f638371c17361f9b052d821ec2e4e08bb0b3d82c9c1bb672bd05a28231443a61ec304e18226c193608f3057987d2c2d960d1905cc88d2c7eee5e4d06f35caf618020cf12f9e9d534bc9a0de7040c93ad4abea09510bd0821442d821f090490828841c421e6d221683624b2da7298af9ec2f14104a0e25046c833641bce55ad275a5ecf62e4a5fed19005acf618020cf13c1e913742da20e090484859dc3fee0e0f042082504927a1fb305b98343cd27b0b59385c524f6d47a0c910f5b835648d1a523d3dac8316c11b608e13a828f3cc1b6e0c513aee83342d47b743d211e83964a47b08d92a1e836da847b7b59062d8236c11c275dd05685d0f616b2468caa1edd41479e5643d86289d77411a1783d8600833c43e8208c10bf087f8410220d09058487d9c1c2e085704ab919949dba0e5907128236419b20be704f39f9b443a65edd0f969ed6418b609a734ee5d7762db60ddb05cd8296c174e0dc714755a776a3ba1f9b0f638ca02a3bb0b8705939c2b410da0a34af6ec2d5cab1a534ca76ec23442db61edb06ed82e6c3f360a5b05d382e1c1b8e4cdd04f38356451d61f2d3c8a82d5a99bb0d931d15859b417060a34a26ec2d64d1b978dda17a9efe2b1bb2c1707295a37618020cf106c994974155a16ad0f5682bdc169e1e9f0b6f879fc1aa61753252e838742d8e1ec706e382e6c3f360a5b06cd87e1c2e4e0b8705938376cc2ba481d1f0585ebc18a20db50468831846ff9615d8b8e82b0c11b20cd9332e830d4146a173d0bc15997618020ac30b8883544870a16c0a52ec7ecc16e64a84a92ec300411e20cf104c99b47411f20cf9057c85be43df20c7705c782c7c2f3e0a5f0b78827c42f260853278e926743f6617c50b9282dcc64020d5f05d385e9c3f4e0c67238682e6c3f360c5b04ad831442db616bb042d85cec11a21711044885b047b221f08a4ced1a34f4da7bf9166f9f16496b2356f0b6387b1c1b8e0c5b05cd87e6c14b61f4704d385c9c174e08bb05c382c9c1bb6649d06af829cc8e1a08d92f2659276e13a489d05e28209411b2486ca44ed7934e0d9709d871285de4bc9a16ef130582ababe3b1ee911798de529e3b631d0b9282f14104a0e25046c83364e63a531d06af5cc768d1a77aca98ec29cc8e19631dbaa697fb46402468d14755b476d2da1fb30be2828942e4a0b730f39835ccdc39691d867882e9c18ce340305cd8256c2db6173b247c5b8761b26681d065b829dc12ee0bf706078243c3da60ba7063382e6c12b616db0f9d85cecd972309504db8314410da466537b697de485d9681da3f695bb2903b16c706e382e6c14b60d9b06ed9e5b2bfdb0ba7063382e6c12b616db0b9d939328fdb0c01067885c741b260da505d285e943e3e1fdf071f839743da60ba70bd38319c17361f9b04ad8361c1a4e08470b9d9bbb43cda0bed0f84821441b696eed8561830d4c80a0834ab76c33c41b2670b905af85ffc3f9e0dff394287b4c2e223e90a176c300419e20d930f6982e9c2f4e0c6705cd87e6c12b61f3b0b5d85cecdeda6a150bc887e848cca0e491ff85bdb618020cf10b88828848cca0d8913005edb618020cf106c99b8e43da629c105d385bb41736) (ReplayFast.packedGroup 6 0x1fc2aa85c25d48d91650ba5cc9142e18b665f2bc85c2d64d41608c9058e8264c3e6e0a73193887a2c1b160b8b047987bcc17e617eb048d823ac2d3633dab505c200411921fd7193887a2c1b1608f30f798292c125616f3047594fcc17022273058e85b5ca0162c2f0f6b5402e10020b1d04f48a4fc3dd209d70b3482e84170a0c5d0f94830f415ae27f30bca82414b3e553f384f48a4fca40a08a904eb820dc45de1ed7062d91162cbe70cf1069d8271cf60159f384528922c106d49f386008290416820cdf25ac9fbce18b608db064387d84ede70c010b8e83694174a0e550faf56bce1aaa5eb304aa52bce11920cd6b979c30042e3a0a513149995cc15820a290714832dc171e0acf06e783104149e0df50f3c82d643d8a7773046c8223c9ee653150fe753dce8ee63cf2bbb9dadcceeca1fceb3b9d92e43d1d4773a46290b92f6e70b8535e48f0cad6e7558d298a8b9a4111e7eb30f4782e149ae66d73862894d929ae7214705bc9a6cc151d657384789f9cc17e2097706fb8203c2eee0df50f3c82d64d2997e73860085c749726687306d282e942f4a0b1f0bef839742eba4c010faf879e415860b593c39923a418b60c870493829541bfa69a52c395e1ce11b258739f05826bad0e774b3043c8389485660df524e99fece771e3d17062d8216c190e45b333d9c300419e20d93340c8c6dc2dda0aed0f69825b43e120e3b05cd8336c2db60ad106688965ca07145b386009cb34cf266cf8b4d9c2004163a72a30454832a4675e1ee8bf59d3a8c527d5eb3860085c741a2a286ebb59c7ba413d20c6905348a33af5670c010b8e9e3145d5e0d15058a8adbc1aa942b3844f822fc16b262e50bbc92852e9671e7905ac9f74c9c666e33044f822fc7c160daf046c880b4815248e906288316c3f761ffb10f98b9a45c167b33860087ba4527e0ba905f782e14b9c646a50fd082e6c2d820e3b055d825ec174e1e67288a82c4414b2630304688230c73fe21972b215f8cebc9a78dcaf19c23ac44e56e3386fa8deba9c671ec504c997f4c11b20cd935198294c5f5d6a33a119821d4c4663e0b2819588cebbd2089ea119c23c413267033067c87be42de209f10bc98214c155e0c2f3fa98d94ca7b17033b019940ceffa60daeb019dff4c8db2092ebfe9c37d4bbd15fd3a9b48227c117e0cf110168c6dc2dda0aed1ea992854a8021f091f058953c6ebe0daebee9dd74c113e08bf31725374e15326f92bae9c37d4d3a555d3842d8316cc9d237110622899aad3a771d324e9d02a4e3d171d384788264caea60cf9057c85be43df20b9f0b78827c42f26085306af829cca5a60aaf046c88f5aa5a70a991df19234c1c862541148985dac11e60a4b050d8246c13d21f1314678cd7a91a740d316a598712a1a70dab37a982eaa81a744632f8e5fd4e2fd6081b37a9c23cc3de61f73351c55d4e3d8a6753a2a9827fc7c161e6f046c9a064fed2096d1af358d4e163a09930b418320c3e060be907298317410d2262aa2a9cbebcab1a665334a9c24d4d70a0b1d0fff8cfa413d21ee92b29835d4184617dd3af85594e51d20daab329c235473d20aa3298a82004180240a924748316c190e09470fa39871411b20cd913f99249493720b81065085b0415ca2083048a85fd43d1a17b105188c97adf270c511af39a064562e0cd0b3c9c79b43faa171115a892b641ca94b93858e8264c1c46092305918314c147e0abf06fa95a4c10f20e2505ac92a4c2ef21f79050f82bbcc6c64f41053787cbced2671e926a08216aed27702511ad55a4e815271e924748316c190e3d6f2549c2ffc14e6529394f48344ac5270b1d0b8e8264c1b261fff054a9c58c14460e2304918348c16460c53062b8395c101e0a0f06e78397c147e097f0f7f823fc13927c13072c85c941c4a0cd91f7987cbccc260bff0f96879e4c6c64f41050f82bbc91d20c5b04a387d1c134e0af5337e8358c15261e931cd08304c2fc60d3d0bfa8ecfc3da5561384fa92d62cc2708010539825e41a26091b0b8d823cc13e61f7306a5896caf8271e792a0987ecc16e639e905ff5504ef0260bff05398e7a2f0271f2d34b190d8cb1c60af520549f3a418b61ffb04d39758c143e51e310f999bf4adfa16c705cd85a1c3f0e69e3040083004459e0be5060a82e043d8246050b6087d54aefa68cd0bf19c78ad3c717850fc29c78eddc60cf0a8f1c33c4136256e30bc287e14ddc766fd2b7e8defc452156e3867882ec42f6266fd2b7e85b1c173623d904048cffc5b1617e32bbe5738e18a20b85127991a946bee0b9b0bf18cffc47b158e3843a859d43f7e7ce91ab79b8e4f7f20c5b0b6387b1c1b8e5e4d0fa399d8e17361f9b052d82e9c11760b8705938376c9b9963638b429258a86c71779050f9758e3f620d451938832e46216098ab2b1c27d4d9325838bcb1c27d4192272ccb4b1ce77cc67149638bd48d82ae2c7099323318294c16b21ec5100c5798eecc621d104a28cbcaecc71729215c85d1413d146638fff9680c3efe0cff04cb8365c3dee09f70fa78267c1b3e09df053f82d64a0c608d923615118e163a08690fd4831748a1a304d0bb55418e3ffe4ec3261182bfc14e66c2304a48364c3ffe5ea304e2835e4a80a531506df87ebc3eea691d365c85b6c1736087b34d187dbc160a09050f6987fa411867438b4d1ca7a43e26327118f48268c42d235a7163857a8ef24617c53e5153a8e14960d4b0479827cc2e361f130b898278c2dc63206b951c352c4df609f304d18b32af9471fff06bc95014a62a0dbf225c87ebc3eea0c5111d39b2e418b616db06ed8209c17360a5b043d8259c2e3a0ac323419470ca22a1fe90bb982ea4e87209d30f74829f41c960d4b137d87b7415e609f304ee8386c2e3631e4bc91c33c413261fff06bc95014a62a0dbf0fd787dd47dd630571a4b9b2e41ada09d305c285b6c3fde0b9b071d87c24f86a1f6f11dd8a7a45cd258dcb611c21e4ec054c23a7e19908c10f25e02b211c7ffc3cf21ec52a0291b241b7e087504a49b2e4ac863e0b0fff95a0c3f5d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd54abedc79f4b7b60b73057e85ffab7b70c0106789a76c101249db04aa825849bb60b9b0b539ea6a9bb7083b053882b34123a09c7062d8269cf53569dbb0ed9276e150e0a5b06d39ea6ac3b70c0106788355412aa0961396d82e6c2d8e091d0fc482b343e120a711df2824eae5b70c0106788366c1c7616c10f849266c16423550ba6dde56c1cb2172505e28389411b2166f0f3c93d6cfeb66f5b3d4d5036e3faa1690bfaddcd6cb4da6f5b94ad85a9a9eb7575b21ad8321aaeb75b5b21cd829b4888a1746adadd756cc6b65a6d39adc29cc105a5314b1adc269c86b70c5b04e38995abab70c010f3e9ea6c12aa16a705cd8366c69ed795b86789b96c1b360b9b0b6d82d1c15a234930f44832242d196e5b86009766c2f8a0b73202d9a96c2d82365716c95a96e6cae0c01056882c841a421e8d14ad82d1ab8b70c010f838221c190e0b9b0fcd8316c2e8e09db066882b44886a0b21069087a3280b76f9b06438316ca9f96f9b86009ae6c2d822c2b04ed8316c124e0ac33ae25ae6e1a220ad10f6d87e6c2e8e439b8572829b419195d9b9b808316c190e1f4704939066ce1fa6e9b05619c66c93372a5706785c66e19a20ad106fe92a6a83370dc5274d8d95cdd373857234d53a6e19a20c0118db87ad48355469b85368835af5371e7d057e8224c2ffd4a9b86008355412aa0b21396c50a6e5d5e5af2be4dc5c741b360e5b1c2782e6c12b61f0705138babc1aaa09550fb2859f43db9509b85cd8296c2f8e0a872c6257c6ec5260e36b78dc3144405a0cd0bb8dc38b43e6d571bb58d99c6e3f9a1776a38dd98e4ef557b1b862d8271c65016b1bb5f590c6ce6371fcd041687afac637606b0f3750c6e16e66d1b0fe68227ada37441b043a9e46c3f9a08beb28dcdbcc19b25deabc8dc7f34e43608bd288d821a4bd29511b8b8e836bcc836083732f9954e418b6356f04a387d1c3dba0b8d0bfa8798c10da6698b90dc2c747cd209dd1705827a41952176f0fbc997cc18b63feeb20dc2364c389441b8fe6822fc80362169170582c7413d217dd39f45006e50fe0b1d0b5e97a52dfd70b1d05258252c11e61ef30bb58206c5a260c5cb5f5c7f34157d4beb8698820e2e7d7082d21f5967ac17fd43eba2f5967ac13fd5debaf3182cbadbd708010fbc85de411de5b69040f517aed3d679eb86af967ae16e641eab4f5d33ac14a2175927759fbac83d708f53db55fbae121e5ceb0b7a907629dd7320105b982e9c3f4e090f05cd8316c3e0e0b47042d8251c104e5ceb0b7a9fc62b9d70c7f1c979932a99d778eb0b9282dcc3e6e0df5323c5e3ae16b208f537b59fdaca7160c3713af83894bc917f6b8f9b9811418fd6f6b846a94dac1c4a7b6b2c3559dae527e222f04b75edaecbe65d19062d8321c104e7ab2a9b5d31acca160c0104c98364c121e1f37046c83364ba3248e90f37832bc18b67f530b418321c104e17c304218250c5da60e5304e999bf43da656fd057685b1c173616870fc39ce843eaa179135d585b043d82744ca635d322c18b6085b064392e64bd561f36ac35c7cdcd0d73b8f062d8216cfd55506b862d92e62c0d71f3732b1831faff5758cb04c957eae18b65d19064399ecaef570c231d4087c0c190627cebdd5c30049d56171cb5d5c30042e3a084312a0827743dba32cb068a82b9473ca0bb4bad5c292c129608f30f7985d2c1596176b044d8206cc6a63b4ab0d5c5c94cc9141ab90418e792fd570c872f55cf45ccf656eab8bb29ff629d570ced048a8bd7cf5d220830fde85b0414c22f02a555dd32c3f6617c50b928c80416e60ba70fd382e6c18b61f0707138216cc85608750464942aa9157086d378289ff2a1577f2b0feb98a4ce6957f2bbb95832dc2eae6bcb1cef5dcae16b2632b05c78373c19ae1fcf31498293cc48a6ecb044758caeec56592b3295934acbc561f36a695d8a4ce3d2712b0f5f594ae166e629338f482afab257093731499c7a4117d712b858e978acc52671e9044f938aabc570dd7058e938ae1af2522abb15d50acf45639df049b968aaf45764790f9b568ae1af20b1d1cef8375ca4572e69193887a2c7f1608f305258246cf6961ee8aa15ce77c166d642b858e8264cc0560e2304918314c101e529305ff580ae100208f129e587b4413a20bd105f8832dc12ee0df716af82324d797175731499c7a42eed53cb858e8264ceb961ffd04018294c67d20bc2bae5c2d64119242cb24e587f5cc5264c0139a55272e9d960cd731498293c1bea624518698223add970979298a53b2ee59646cb38f498b2c3e6d46cba5659c58c3e6e09793b6452b2ec5961ebeb965d8b2c73be1f36b165c35e4d71542cb85c782c7c1bae62933d228227ae99772f332a55532e2dea5158b265c7b14132631412c65c7a2c1716263f047982fcc2fd6169b1f2b5fd2e2d060918afa5c2c7413261ffd0401837dcea160936a3a5c29cc43ad7b4b8f8985c4c107a09bd062e5cd2e1802171d056183694174a0e5d0bae919143ebd754b844d8c2fc1535654bb4c5821e4c1160b5927c5821d4cbe60c5b042d8321c104e08f126259192c17e20cb704bb9a5328c9708c906eb87b1497161f372ac68851c5cd27eb334d98275c16f21ed6a625c264c14a60df7056785f7c126e1e7504ba82efc117e33e91689829cc13fe2eaf3c4c976629f17518b354590e2c11921ec525c587cdcd7177119193852e2e2ef264b904eb54e2ebb32356f175750e2e100208f10f68827441ba20cb704bb824043d8a3d8f1bcf9a532d317668b28c59822cfd15518b8464824dac31708f516595062e11ea0a4ebf45c2324bd1708f50bba820dca80a0c36ab45c39243e11668ba5799aa2c95157a8b84138269c65dd6a8b84648375a95176c8b04bb837dc101e17570bac879e4d2996c8b8f3c9422a99170e0704e38b684123a0cf106c9993a46e220bb31a355c22e12ea71c8a845d022cc11708c9059b5022e163a09933c8587ff4100617df049b85d649a1608bf19f48b44c3f860a7332f9879d413fe0c5b05df8209c82314d0b84ba9d42e5f96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61e705bf9d5643cfa53fab0f3c2bf4bdcd41e7843692deafdcf0afd06ff57b9e19e20d93387382ab42d5a1ead0b7b82d3c2dbe54e70b6387b1c138e44e705cd87e6c18b617c705c38321cdd5554e7860e87c94103944e78b6382e6c1b3671e92473c2324146d70e7abb3832941aee084f0b8f93d9ccd4e28b2a7b3dcd9c139228b2abb3d059c1b920ab706c787e3ca2ce50a739b3db26496b27559062d8321c128e1f470b8e821b42eca5fd92ed3839545382093d234c823342fe95167b3539859e119208d6a0b3d199c11f20c170b3b82e3c163e70a733539aa2a8ccf0c010b8e97e9c1b4a0ba505bb87c7c14820b41072e85d7488ce59fb3b7987c9446a65238a233c21b4e0ce1f2504e49c69ca4717067856192d64b6f60c5b0493837f2bf4f097937d3dee9c18ae0a0f06e78397ced4e70a6bdd3d169c142e0a770fcf82d64874e63a7846482f5a874f0a5104169a54abb4f171d05618cb2c1aaa1edd1313837f28b4f61a7067385adc95e649a784e49d01ae34f0c5b046d87d82c34f5ea737539fa9eba4e5f58af53dda9cdd4f46a704e496912ed4f17652e939ea9acd4f09c9391c51a9e11921f56bd53c3004f6b26e39364c8316c3fb60a3b06438251c3e8e08270f939e2648c4e27fd067691b1c3f4216c106109571ae14f74072853c7c94a4720c5b042d9dd62be4f086d0bb2830d41b0e0b870bc382e6c3f360c5b072385f1c110e1f472f8c83552864f086d0bb2830d2ba4f1f250f648b604a4720e3b0b9d8316c1736095b042d87f6c190e09470fa38209c2d8e0c67060094b1c1b257627862d9589e190e092739a55189e18020cf10b8e8364c144216c1058a87e842f42176504369e264df8e17f5234c824f43dba17bd3fe385bb43e120c8905589ca6418661f62bfe3ca704f8b21fb4b7e3c33c42e3a0d9306768bc0ca1f6212d1e589f164cdfa0e3d071a87ed4191216b30f589e31c3da609c537be5571e2e3a0d9319ab821b491563a6d337e833341a3a7299049e85b1c18661edd05cd87b4c2f7a60c7196d51b1e2e3a27fd3c4c8e9b4122a093d109654b1e2eca086d3f8c8207419da0aed13fe8dab43da60a210bb187ac2f18f0cf1050e85b1c17360e3b055d95a2ac18f0d930fc28291413664407178153d1e10ea16f53f0c55d1e12ea474ab3a3c2004a68e0b1cbda3c2004163a0a9539c390d1ca68f0bc931a3c35e447354347840082c743ffe7047065282a942d4a09170f3b8213c15be1edf05ef9851c12ea677ab0a3c30042fae677b043a859d411be0d79374385e54a62a172b1e4987abc13e67e330b8d85f141a4a3201233285c4c3f4e08910b888238c2dc60c5b04f78216cc1fa16c0b823c7ffcbf0e09970f7b9ae1cbe355f87a7c39ee1adf0f62930feb53e1eeaf66c4d043a825d4d1fa0d66bdc3c2324fa0e4506b5c3c25d4bdf63140b9c3c2004163a0993334382a942d4a1e770f4e9e61c12ea598705418dce2f30f510724835661e1af245e90b3a829d42f2a2e03298a824acc13217c2b743da474ea9a61ab391a8a3aacd0f0801058e8264cf10e0e53044d823cc149617eb2e4382f2462015c87aa439f41c12ea790706115521eaa0e09751fdb9b41af10f0a83070282004163a630705e487f24116e099d16f58386414ea1f4b0465823cc15e60deb044d87fac75d60a9906bc8d26ac60f5d072183c2324fa0f62930bab5741eaa0e6d0784ba9d5ec5f960c22aa83d8a4c1ace450786bc9c2e2f20f099305418fedc1ca5490784008ca5c1639510784c9824ac48a60b2abf03c5bf4113d5e079d998c1cadc0f42fb0f8b5381e3d8a5618bb03c5bf4157d5607bc9c9dacc14960e4b047982bcc3f9617cb070d963ec1a620d7105c0831a43e714c07857e9d01e105a4aaaaa03d2e6418b65238a203c30043f420c70ac03c24945b0252390b9d8316c12b6082715c79ea2cdff70c672a8053fee139277fb91778316c10b60c8704139c7a4433d6bfb97579e26297f72b8f2a809ea2aa7f773eb255558fee19fa457aa1fdc5bf45f9648faaefdc7f34e1156dfb8678834ec8bf575fba91c92d62abf716fd0fe69c7228bf709c7291c8ae02b3f70c010b8e83694174a16df0fef8337ca9961f5eaf7dc7a2c1b160b8b047987bcc17e617eb047585a6c782e4658a57dc2dd4a87172fb8fff85dfc11fe777aa17dc5bf4eaf57cfb840082c74179217c90fe48263c2f9e08d704bc9c432b1f7235f0fd1884ba91f70b1d246c8264aa1f70ced0bba8a70281f73fcb16e75fdee499e2e56afbdc5c743cc6302f0f465ddee796664caabbdd680c1a6d677b84bc8b2ba8ef75a0305eb5edee2dfa1f5eadbdc5bd450660a54a5bdc5c741b260a030481832fc2dea68c4aebdd680c2e6d6d7b915782ffa9af73caf04ff5d5ee172e0c573da4595eecd3239a0a2bdc38b4e2c5797b8b8e8364c144617230f918228c19460a5706078273c14be0c3f052e82d74d4f616bf0b7e969ee3f9a6292b53dc33c4e9b657db3bdd87c1c190e0b9b062d820ec1c7608c704ed8271c90f65c5b0f8485c945595487b8600833c410127c3b053094df42ea217250f4483472ef770cf1269d99aec101279bb3add82f141c4a08d93edd82e6c2d8e2656beddc20ec17760bfb33f2831c2eb773701062d828ec158e7c3abcddc300412c2635b04aa97aec6e023857062d87d1c8d355ebb85618389415260dfd21ad8249acd770cf105619876c89760b890fc482474138e0dc7062d8296c124e09a706ed833441c4a0a9306fe512ee18020cf10f84838ec12760d3b05cd87e6c18b60cdb0b6d85b1c1876085b048e834748676178104b082984a6fa0e550ba88336481b5433b8600829c42d820acd1041534ee19e21fb30be2834942e4a0b730bff9a8ec173616db05a38334415a2537d05c49e8ec3e12093b0fcd830ec198e7c3abd1dc33c41912469ab51dc366c10760bfb0463950ecb8767c3bb16c829c2b8770c010f30836e4c5b21670aa1dc33c417120cd104ed8316c124e7fdb04388387c105a29e919e55ff6e18020ac30b60837f415ca) (ReplayFast.packedGroup 6 0x8c90f9b9ea3ce59f3fd1342754b3e10020a732a67836043f1e6a7706279ea3cc2cd54cf858e97d3c2f3a0c570407828fcd4ee0abf3d4782cdc12f236af207d57d3e163a7b4f06ce85f7cd4ee08bf3d479462af69f604f20879913cd89e544f38a785d7c11be0cfd24a782d64119217d704bc838b4bd6e53150648990f43d5d494f84fa8a2cae29f6a77059f8ff441af20b5929278294413ea09353f199693c1b5e765919385693e3ffe0d753f199434c1b5d524f841b9646485b208db043a9142ad89f08010b409a9dc3e2d544f9fe89613ac89f080104c09a9dc2eed584fa4279a13ee6364aaaa427c5d7c2cea0e2d26b45813e152a0b59060085c749b1e0ca506d282e941a2e097739c7919dc9802762726455ce3e19be16f538739322c3cfa0c5b0643829529b1f7a8f24c78359cd31e08750f3a96f9c192d698f857e9d5ea931f080130c782604980d618fbb47823242fae0c370b7a8eabcbf4d768f8464825e42fae3aaf341b5ea3e1bea71e919ec9322a951f5be704a75ca3e891e528f86e48339c196e0b8f042782b3c1b9e1fcf2a47c29ccc91f097921ab5123e1002770f06c087e3c2f9e6a7720478313ac11f0a113fa55023ec2ce0df51dc78f45ce6ce5faabb87db83c821e08c932878347c1bbe083f0beb824fc2ebe0a73067e82d641c5a6eb72f5b859d4f2c608deb287d843c14e66a770f8b820dc16b209791fe8969dac21f69630f9b5043e194a1f5f353b834fadc1f0a952bfb9e03c127e0d570487834fc13fe0bff06af879bc12b2540f0528925dc3cf208751c97879d4c82d540f8f9b837d4cbce4c6abc07dc03c1a2e08c93ffb8359ae01f08c92ffb9301c2fae7ff786fa9fecabfef0c010b8e83694174a65f6abfbc2a64d7ee0c17068f9301c1abd6bf78400823c4fbee098106f89301c121d7df7860085c74f3ee0da505d282324cbef1fd726008ad4af3ef0b1d28fb83674172e4c0704ff547defcee6ef704648359c1bea4dd2b77bc2004163a5377327b973dc154a1ea5068085f5c127e656305398237c4d5e0b59240c573de980e631b0f9b823541bea4c6ab27bc21d4991655d3062d8321c104e60f705ac903dac1ef4dd30beb503deceee08d52635829cc1af253fb0f3e96bcaceef606b324b829cc1af20c37057e820b4cea553778bac915dc10ea1e75324b831fc11be0979053982bf4dc6d4577a4bb9f8649e8e6977846a9925a92ef467730bb85bd4c92d6177863f82bf485b17e77858e85e7418ae0bff0539835e46d5e53faa33bd781cf6ad7a77be3b8313ab4ef571b39795a9de152a6476a53bc2e2cff560bf30b4d8874a84ef17593bbd5f1de11ce08b70b7e82d643cf22e0b31b4591de12260a73067e921dc131e6746a43bc2c74132667b707118248c18a60c570407946dc166e6d7b314959ede13267db7052982e5ca76e0a5126bd98a4aa76f09370bac825d4836d7db786bc916dc1192175706b38375c16b27136a2dbc2944c7f579b7bcbd85cdab36f49b7057a8335a936f777b11195c6de14a25a02a8dbc38b47f960d12a0dbc22fc19fa5f4aaf5bded1c1c5d6eb78716917a29d6f171d0561838f43f0566b78fff92adc1c6e09750f3c9f362956f0a512d3d5cade4a826feb223182ef2856f1f250492922dc896e09c90464820dc3f9a6914a25bc7ffc3e7e1675397d902da916f1fff3f9b87cfcbbf640b7ad3d838dafe6f09c9291c8b60418b60e3b0b9d8251c3e8e0b9b04ad85b1c18ce59372e9b82cfc186e55392afd574de8a6e17f506c9821b4a9ce2a4f32bd514de19da086d040e564de826e7137249bc2324106d7137b09b9dc6c8a0d61378be695d1a826f1ebf0f9b825d4abf56e37854a970dca46e649729fd87c94124a5239062d92e64faae0c7ea91bc7ffc1b7e595721ab82bfab86f44d7381b94fec13921f250492948e418b64b99341bded5cfaae1f36b81bc7ffcabae0e2504929ed5c1c6e7d57057f90f5cb7ae16db05cd85f1c85355bd7866882b44f5ae4a9b069d8c8cc5d5d43d78f838321c17360c5b071d8276cf5ad55d78fff91d5c12921fff0464838dcc5ae17c7041382e6c18b616db069d9eb5c11b20cd90fd7834bc5c16446cbd6bc300419e20cd10568821442f222392b16bcbabcb5e61f07054382e6c14b60ba706d396a649a0144d786cd8396c1736095b0f838289c1292171d0fff94fecfaae0aff1757825541aaa0d1511e751d5efaae0afebdabc79d4c9955b578b8e8babcb53239af1c2754d5ea1a60d75236c50d5e15fa7d579938820b43d1608f3048d87c4c2e260ae30f718c56ab2af5e572d4c879e482ae092505ac9e95a82af0b5904a49095abcaf0ba70fd382e6c18b61f07042d8209cb1897a578f3c87ffc84ae17790ff79495ec972625797348c1ca84af7c9b25cc8316c13b60d3b0fd39ca5cc52e1fff0464838dcf08a0c010fff992e43fde71973ccb9465c2eca0a630f31884cc2d262eaf0f7e85f1c3f8e0c2705cd87e6c14b61f070bdd85fec3df60e5504ec82ee41b7209610fb45e65e19e20bc50bc28ffc4505d719786b19465e3d260a931757827f4182617c70613884cc17360a5b05a38351c2fea176506b683232e52f16a7284d8369ac52f1e7d257d87c1c150e0b9b052d85f1c1b4e4d00b24bd7c5ce12e609705b99af9c912f09252a035c25e142e171f2d8b5825eb7ce093f06ab96c5abe2f0d8f06a795c5cb7ce17ceab8bc2dccd7ce75fb0492941aab62f0cf10f3c9905c2e12431705b99305a862f4c173f0b9145ce7322eaf0be382e6c2d8e5e16a28bc366c1cb60b9b04ad87c1c144e2eaf06aa82394e6b17e1784e498e9abc2f0c010be38309c17360a5b0f8382d1c1a8e086d0bb282e34a9ce0e550bfa87cd4162a0a8d189597c9a982f0b5f053982bf482cd6417a2f391f9c124a5239062d8216c190e09470fa38209c134e2daf358c879f4cfce0b7f2f8c59f9e14e65ee6a3f3daf9ccbce5be785399879ad7cf0cf106c994e2c155a0d1d0b638271c17360c5b06cd85f1c190e58c4b2f3c2dfc83b145e78fd987c9416e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa290714824a42dce16b70bc782d3c3e9e16cf05e7831041a82095d0fae917fc1b9a4dff0f3c98ffc3f9e0a733eab58ffe195a0a4f38db87b14aa160cd6a6ffc2bf42dfa1fcf06568293a8bff59ff043a993bab3ff61ff043c82494bdfe177937df587feddfe1f2505b997bfe980e1fceb77fd8bfc3f9e6a77052792bfc15fa4a8f233b9269c19ad4aff872c85d64d9fe49ceb17fd33fc1cb2175928cf9b3fe13920cd6a67fde5fc149e16fd0f3c82b0c11920cd72d018272489de0cd9046c85c3c111e46d90b4a87a5488da2ed324748292c1c9621d3062d823cc15e6092704d385dac3dd616eb05fe87a4c2d260aa304718f1bce56d797f854a9a1fc11aa75fb062d8236cfcfe09c925795f9fe89de667f0f3c9cebc111e08d90fb0599fe126a7bf906e38296c11f61e79213f85c3c19b24af2a13fc2b0c1832787f054c82b6414a273990f3e87ffca6ad787f84478236495e5687f84a7919dc19ae09c9227782364111e1e7939d75befea4ae1e8ea7dfc30b49b9d77bf8600833c43ffe6b3f0bf087f8410220d09057382c5c1b2e1f81072082dcc11ea61bf175785f1c17361f5b0b6d87d84139208d1046c9cebc17cd61bf86c990afc2f8e1fc7041382e6c3f360c5b0b538211c3f4e16930f499166414c61ed30b5985ed2857f573f219382a5c8cee0b6704e48e92cd17e7a8b3c5fc316cb17f533916d05a2fe2e3a0a630f3187b7485d20c5b15c795404de7f167d10178223414a9573f86c385e1c17360c5b05d392fead67f0d930fff954fc16e609730b398367c3da61fa7062d8216cdcbd553f86788364cc2be695f22af837e417f217f90b8f8302414121f53047a8300481be0bd7233b85a7cd5be0b2505c6821b42eca71df33ef9ff7c17360e470bfa9c0fc1a2a0a55044387e6c2fb61747064682a341ac64f9eb81fc5c7493321edd0f3187a4affbf171d0f8385a9c14aa1e93068a8c602cfbf0c010be387f1c17361f9b0f8385b1c2d4e0c3b0bdd835ec2ff60ca7052a9539c2d260c61068a85ad43d6a0e13062c9d57ae3bf0c01062a8babc2f8e0c2705cd8296c17b60b472c2f8351c1ac617f527cf82a32d5bf7cdf2a5c85b1c173617c717579c37af9bf7b1b060087f6c128e1f473d4585fd410da1e630bb282a34144270ccb86fd52e4138e0c5b24805037ee3d20b6104e48366c2f36384f05cd87e6c11c60a07061d85eec2ff663c9046c85abceabe1eef0b4285ea47be62adabaafc204c18261f6918e95157e11ea580732e7997cad2bf0d8f30b3837d4139237aeb0afc7ffc1b3e1fff3b2f9b97ee3d24e5f8464838daecbf085b072d8316c12b61fa7051396a645d5e4d9eb92fc5de43ef2676ab12fc80b4dc6d425fad4c92e62f8bf08d9066c9deb2d8bf78453d6b82f14104a0e25066c98ab2f0bf08c90f9b5617e3e0e0b47052a832345d5e17f506138296c1a8d5f9f8fff99adc3e7d4f9f851087ac2ef3f5239117755e7e18b6082739cf51e7eebf60c5b042d8321c104e6bfab9cfc24945b027a8b15c785cec12b66ffab6cfd225c83d54d9f86cd8216c1cb6384f05cd8316c12b616a70fd38289cea01519f840082c74ae3e6b1f065282a942d4a1ea5048b879dc109e0d1f068082d64119217d729b485d7cd93e08df0b3a9381ad93f09f52b098d5bc18b61f473dfc9b8e4ec9a16c70f638371c17361f9b052d82e9c11760b8705938376c9139571f86e48263c3f1e7a7729b49859ad63f0b59258fc30042e3a73cf2b7783694174a17a50fd28345c12ee17df052082d04ffde087526458316c3fb60c870fa39d87c12ea16750feb96df419bd761f86788364c3ebe0a550f3e9407cf6ae1fd7249799bf44e7e56fd0f6985b1c15da0b9b071d87e1cd19a09b50f84836cc14da08a5054482a32a03f0cdf24f999914dc897fefb4f792aac8fde0cdf0bba87f34b6fa49f2a3f7d8b243f9a0d930faf823d499160c5b046d8321c3e8e76f30fb0879e4d85e09af0628906944e7e66fd10085a7be3cfa7eef26458316c190e0a553dbd5fbbe15ea1fd70bba8337c84ee2332ab77c30042e3a41af0614828a41c5209290673832dc159e0d412277821d415ea0cd720c5909dc446564efacdb9062a89df4c8b062d828ec1bf61ffb05538269cfede5fcf05275fdbe152a0cf10f3c995bc43a6089b054d823cc3de60a4b0b79823ac60e622733aa58223c3d1e0b8522b7826e43f120b892dcc595be1192796ea2b7c2e147865796f866b90ebc9cde08d5302c9895cbcde088f3db999dcabcdf1fff28698ce9a9cdf0d9304a79b6bc111e52570f479a1bca4de1e7d38d787a4aa4df099306c99fd4ccdfa406f0f699c1bc13a66c810f8187bcc2f860a9b11585a1be2fc61f8506dc5c1be163a0c5d3ad59bbc280df0d930bb59d13411e60a4b2236827a42e1e08a905478241476e67b7d071c5cebe64e22e6918398f9ca875f625718698223cdb5f0d9306289b5cc170a0c450422831c4c35e7ae93fbd9c6be14c666fd0f69586be94f27bf8a0d7d08bc965e087526458316c10b61fbb0ffd8209c119272af0f8b94da41acd72afbce785ddc117e08370f3c982bc64e21e8b06c5823cc3de60a4b0b79823ac60e65a7711399acbc1b5d60af86e18874c11360a9b047987bcc149616f30475889cc1b5e641b3597c3144f6654b2fa9979d73c926d532fa9b487c5c2eee08bf34b19d4bc15ea66fcba97d98bc167e692f34748209c134e622eb497d29dc64e1492f86788281c1a0e3e1b05cd8256c1c760bc7068e8247414da3f6eb317d584c13ea356f062d8269cc45e30d33f19836bac45f1e7d2680508be152a582f370397f3ad85f471b10e98226c153608f30f798292cbc65582f843a825d42cea4c8b062d87d1c104e4fcf2fe7c7f342dfa4aaaa7e7c325c1ace764d166f9efe4fc6616c70f6399d8c1b8d73cf860b82e3c163e75cf044f9f81c3f9a4aaaa6e7d581c100175cf847a9322ccb9f0c5b04139e73ef5162b8f337e95402939f728f29479db3c1a3e0b1f06af9a9dc113e7a8f35455db3ea59e093f0be78355c1a7e) (ReplayFast.packedGroup 6 0x5e8b723092aac16b21ec50f3c90adbe8c3175904ba9d5ed28c31ec538e4791861b9ab861044f9a9dc3e5a0d5edc30c2d6530c1d861b7c387d7b30c3b0610bbb822fc3e2e1f2d6cd0bf00360c36a777fd082e5d00c20a5104ba97d2b00c36293049b7fe86e36e2ff7181687cb5f801efa18600833c43ffe1f41046085b842fc21fe1068487d9c1c2e0d970fcb8395c12aef3a145d09a9dc3e5a0b56c5d0c5cb4112df3a185acbb68410eaa3a104baa8683474308976390ae6843cf277bf6ed0c5de4a4ae0816f6d0da4bc152ee1a1044ba72842dead1a17cd082dcc8cca0b57216c82d9bf34399a15cd0c2d5db3430a734c406668611920b670f3c9defc1c4a30d3321e82f9ba34309c9046482d9bc34308c950d0d69ec16cdc1a1e75085c5c12ee0b770fef838fddd431f5f0b96be4039d4332710b6887d9c14ee0af705fb8303c2eee172d4d508243c1192daa1a4d385d5b35430b737550c23242eaecaa1dc2093feb15430cad7f407ca863ffe2c68d950ddefd3941d2a18fff87dfc19fe0a7f5c5087cfb05431fff06cf8217c12bee820ce50c364c3ffeb8a106698255c1c1e0cff0464b128329436dfb062d87d1c8d31c4a18b9b837d41392797adc50c7ffd3082a0a1047c8305c1c2e167704c78347c133e094926039e7ab41430b1d0fffb1c842f3a1f9d062b8395c141e0e5f047fadc841392608adb90d301c17fe0b7304649dfec166dc721858e87ffdc6420d9d05ce82e5c3f2e17f70fcf85dfda6420949260374c8613fe0b7336cf78c863d8aa321c3e082d6418020cf10fffa78842e8216e10bf087f8410220d090fb382b9c162e0d975490824941a4a5f27054b919dc16cea1210fa86a4863cf25f27054b919dc16ce1f515cc090d5c16ada1218b6d8376c17360a5b05d38371cadf99e218fffa20856c421ef704fb85d3df681b6218600833c5c84216d10be8830c41c120ab706bbaf08419eeca21048996f9b94430d0f043685d94151a0b470ba382e6c3f3617c704438babc1aa9bc21f610827248cee1f56f610d923c1a1e0b730f3ca50842ef25257043b65086f17e4b98f210da5ddd042d8215c109a1ad3041b821b0d5a6083b04309c94c10c2325d081e821853b8363c2e3efe80c410c20043ffe0a810b4085d9c142e099734bb8325dbf82bfc184e4b4103bf83b7c105b98355c15fa757b0f3a986add081b7c1f3e09d5ec15fac5c0f3e0c325c3cea686b742061f06100208f10fff83964164a172505e2820941c4adcc1054085a042dc209e106f085d9c142e09977ae0907ac1aae0afd3abd879d4fd4e0c96fae0c8d2dd0820c19046c8379d0b82c5c1a0f58355b0b83091304bc82bf5d3826fa7064b7a70611aa16832e8c997cc18b60c8704a387d1c104e5af36d60824742d8e1ec705cd87e6c174e1e6705938599c9d6e0d933dd585fd4105a8641612087b4c11e609d3125376b061b260aed041699bf4adfa1ed30b6387b1c13a60b9b0fcd8929c164e1667047993add8481dcc1ca6085b44156e0d770f3c823243eae08d939d7836db29830801058e87ffde882a74105e487f2415ce0d8f0ba7a230483d617cec460c244c12f20afd3e7d98da4e6ce0a4b07258252c1c9e08f3057987bcc3cea08cb040d9823c18460b0f064187d6443be1f0ed3a0c7ffdb6820d977da0c367c3dbea780eda0c300419e2ed410bf087f8410220d09058b97c9c152e467705b3823642ea20be75cc082d5c12f273aef6a0ffa042e3ef541324b8237bea8308d50464ba10419b20e2f0b419edacba3265f31357824fc18b61e7906438251c3e8e08272d798264c1b2666fd3dd595bf42fea16c70f63820b417361f9b0f3382c9c2cce4eb76120823cc113686410f698274c670d8641867885c741b26095305768a5443dba093d0672839543d1a0c8d058a89f7c2d122cd2e120c364c2fd6091b0be187c4c2e26084305518238c48ee3deafa20c20043ffe1e8104c087d9c14ee1ef7260389d7c121db84186fa82d9dd0819841847aa8103d08308d70beb8359c2eae0b37049bbfa03a0832ff730458c0b5fd01a0418fff85dfc11fe09970f7b85d3c133e1edf067a838dc2eb21fff233b82dd41b7d97818fff823247b9da7818fff879e5cb021fb305398874c15fe089b054d823cc3de60a4b0b79823ac60e6d581233b838dce4be1fff25ccb260573020c5b069d9980c44e61faf046c8f4abab031fff2cab836fbcb031fff291b919dc1c6e6257312f6e6062db609db05cd8316c174e425ee4c0c366c10b60e5b05cd8316c12b61f070b5387e9c144e5b56ff40e52042e7eac81047aa98042d8e09c706e382e6c18b60a5b06cd85f1c190e0ddb4e40a2a048cee0a3704e4a8a0416fe0979794062a06b62e09bef940d19dc146e09c9514090d5c16fda28185b992e645d5e0e25056892a6c19a19c8185398867c16fdac81ea40837d42dea0a37233b826fba90344e753006520619e20d935780827e41bf20c9f0f629923dd101988184bc9f55bd1030b5f05b9879e411920bd704e4837d53e0277bf25cc8316c1c0e08a5046c9cebc2d5d9f018bbc9495c3dddaf018f62b5c0411ea38cf233b9862bae03b3010f3c82324106e09c9312b92aad1602731b05b99ac7c2ef2525705f762c0611b273af06d76cc063cf208c95680bb4043e4a092504e4ae80418b64b991d579b8dbda034c0773006b407ca02c50105b99defc2ef249d3292b8275bca031f252c03b1407b402aa013eab7e40618021fff0f8f85b7c13be0a4105a0879e51c021fd7260082725020209135c009589b0203da0105b99cebc135e08d9258f85de4a4ae0deec700c29448cee618b24f99fbcd7401e601acf5b68034c030cf106c982ab42d5a54e6dd00c7c94a471da018bff834fc1bfe8c00d500c2bf47fa217ff069f837fc2e5a8c00c900c5ffc1a7e0dff0f5f85cb56801fc018f5f87b1558021f370b7e9c58b580309751fe89c723180309493967ad0063d8a785f06fa879e50802625729fd61006e3d2085b5c00c316c3f4e32013bcf7a0061802171d0fff82b041852)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb040d8373411e60af30f7987dcc1196094b0f74827a4dbd6651b258f630c6126e097521fd6d0c770620a770b8f87c7d1ba216fd064f82bf5f821b831d01882a55a062e031040082c74154a16a50b7ebf743a063080104c0b80c62dfa8dd0d018c20051fa2098104bb85ddd1ba20afd048782dcc195aeaa0c7e8edf44194aeea0dbe8f2f458fa2175f4a4087cb47fa1c7d1ea08aef4416e626aedde8e6f44195a26aecde8c9abc1192caa10beb72f471ba2175f62e8824fc16e60cad4e50823242fae83d184e49274bfba3175f4ee8b1744127d9dd18489b374599a217d6e6e8c25d47f7d8dd1d568bab448d4e6167336c87ffd0ba24e5ee2e8c25e535a185d1a4738bfdd1da2302d58e882a5513a2c9d1846485cdb13a31fcd53307c74616beda00d8e8c5c741b261ec57470aa3842e4608a3066985cdd9822087f0b7aa504581a217fec768c373575a20a573abd8359d4cc2097506568355df5a30a7352886eb4725a20a95440866b4614e6bf10f568c2945a5a1aad18600833c42e820b090573a4583a5a31ec5716864b462e5aa8e0f168c7ffd19a216d1057b87bdc17eeacd10bbb837d59aa1acd1b53bb33463cf2f850c668c300419e21fff5da8833042fa20c310704824242ece0ab704fb87fdc1c1e09c97ea887ddc1beac0d10687832b501a208793792703461af2bf10c068c79e57e220d0f05b98e92df6a22eaf0b8e962fc18b61f4704d39ea2c571e5f7b2a809bcfc3db9fb51bc5f8209b76a30d930fffbcd4415a61f7f0f3c82bd562a1f3518fffab5442d2e0d4f0b6f829fc1afedd517ea8c2a543f9a71b6eea8c5cfd1542a5115c706b5471aa2cd518f3cac5431aa31fff043a9d5ed52a285512fcf87bd568220dbec2a8c37d413ea99510fe6a204332a30b3f253bb068352a31fff0ba79f1dc1bea0c4ed8a8ef945eca208b706c78333cf8eee0510489a94437ca3080106408285c2f2ee05104899a9dd4a21f651d328825dc3e3e1fdf5f88b81434ca31fff7528837354822ff115f8885cb43dedea518fffa494414ee1ef705fb8303db5428c90c928c364c3ffebf117c28a90442da61f7f06ff8272416e61fcd065f833c5a5c271e906cd8216c17360c5b0b63834eca5f9f851e448a324550a20dc90673bd04350a31fff70288285c1b1e171f06cf8257d8f21e0518fffbde4419fe09970ba787b7c13be5f9f057fa9044152a0dcd4f307de461392879106528345c3f1e0e3f63c8f9a4548218791e1c88295c139e0c3f0bffa904416e60dcd3cdbb4e443f9a16bee9c8dc7a41b360b9b0b53977138723080148c882a042d020d57520882dcc1b9a77fb0f8b9b1356b235613364c932446ade7bf911759f16418b616c70f6387d1c134e0b9b0fcd85c9c11760b2753489b17b23230801058eada44154a16a5042e824fc16e6ce9106e6832b4c219ce91fb489dfec2ebdf6918fe6884e36d23e2913d3ba9985cd231fcd564869a46f7f222eb0b6387b1c17361f9b05d3822ec170e0b275948838949139b291ab7782f14104a7c5ef148c2004163a0a95564882f242f9208290be79cea5d821ac91f4708373548218c91840087ffc3d020981065b829dc12ee1ef706078243d482209c905b983734eff6671ae448c7ffc10ea757b484882bd43ded9091857a87ffc2e9e1edf4bc097e7bfe23644f5f88c7ffcfaae0ca506bb85c7c15be1edf05ef830fc51660a5104e4a0c44152a0af515578b2bc2cea08df498897adcdd0e0c91718894c5479264664c988d4c5475e5e311a98a87abc75e67e32c188c5d7c1bea082d72889c7a4a62a085b0f578ebcc18b67f5119008885cef3de511910bae2834a231fff06bcbc4442d2e0d4f0b6f829fc2cfe0d7f6488c5cfc2e5afe80f888f444415fa3faee888c2004163a811105e482bf4c68d81118fffb7844132e4356ef08c2bf4faae0a17068b8295c3e2e757b043ab18442e5a1e7522d38325b8c230d6704e4820b594220d250b96a7285bcc2779ee508e3044e3d25315042d8379c18b608d90fd38c8042e5a49cefe08c5c7d15420b5eee08c5f3c2ef2ec11854a832b56541cc118f3a9a4bb1823172d4e507d046109ee800da08d29dde541d4118b96a520328230b730656a528348231fff5ff082a552022c8110b68827dce36ed0110fab72046860e8811afcfa9984baf6d01184baa5183202308010fff832042ece0997052bb49837fc31fff65f085d9c19ce0a17068b85a5c132e1797052b87c5c1aae757b05b9832b410ea9ca155f0879d48f3e0c96d5f0d3fec1acdcbe18600833c42e3a1fff6e70ba00551c2d1e1066085f443fa20831061883824121209f70ffb8383c1a1e0b73065682325c2c2d16106fa962fc18b664b90ffd87d1c104e09a7043b85de44d9e5f7b0f6e747863ffe81e104ef87f7c1c7e84e0c0f0c5c741b261fff61708380c1a060ad30b6987dfc1bfe0b730656823241a6e09c969709c7a47c1664b90bcd831bc183e1f9b046c83144170a0d7b062c74b86e75e0c6f046c92ce4de35c2e186c9af38411a6e0e0de70ee385c1c1dce18fff85b44196e0a7704bb82bdc3dee0bf7060785ddc121e0cad5fe092aab09c30d3f0656be40371c31fff053fa2a8416fde8e1fc80bfa0351c31fff0f9f87d7c197e173f0fbb85afd64c1e0e18fff823243d8af76123aba7d84faae17fecfb0e9984152a7d5705afb45852401f7618fff8244db6c21f1f06cf8257c17aea6613149832b50541db618b8e8364c3ffecd610b6e85c8c3e460cff0b9b82dccc52616bf0656a7284e3d264b906cd8387c173617792de4735863ffec5615730a5984c52609df2fcf822b53cc1c5618fffb458413be0e372fcf98a4ccc060d3b062d8216ce3d208ad6950745861392e160c8b0c215ddf41e1618fab85cdc3e6e1fd7533082a551541de6199ec9c7a33cc39ca12f019defb5cc31fff071b87d5c2e6e1f37069ba598695560cad5330f49843ebe0cbf064f85cfc149e1f17593085d64106e09c97930f91849555b261f230a5203a4c371b77a30b61848ef60cd706b395dec146e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc3f61786abc785e20a23417862bc63ffe16e10bb38339c132e17975178c295d85e30b59795860bc63ffef4f1058b835dc109e0adf0f6f82f7c187e8f70fa78f65c410f209250692ae5c509e217f76db8613c619e288f1058487e5c10aeefa105acb76850ce188f18fffb9dc5bee217fd0fbf834dc2eb28dd1233b85bf483ce17beefb8fddc59ee2aeb10bac828db9ee3c9d147b8c2d65d261f7718fff85dfc1c6e175954d879dc63ffe85717db885dfdb6e1fb71cdb885ff5b6e30b5954d866dc716e2cb71071fb15c396e3f37166b862dc612bec570f9b8c5c741b260a954e509c7a41b360b9b0b53b15c42e461f230b7f9ea6c16b28dd0e6b8f55c4117e16bf05aca3f43aae3a5710b7f82d65ad61a57185acb80c38ae30b596e58615c63cfe0b5957586e5c616b2b270ecb8c2d64163a09930fffac9c5fce281710bfe87ff410060c030fcb85fdda4e18171df38a3743fce31e7f57586f9c63ffece7104fbb59c415fa0d0ee738c7ffd2ce21f7f3f73b59c616e6f270cb38c7ffd0ce2f27105b9bf1c30ce31fff65388365c15fe0a73353b835e5a221ca71857e82d5de3a1f2718489b71c364e30acf7400749c63f3e17df0b7f82274153afe310bbf7f1c619fe09df48d8771c62e3a0d930fffaf6c411ba0cdd0bfe8380c12060ad30b698215c3fee0d5d05a987dfd1ba21e7d643885bf4197dc8718f3c833c416fa3073046485dac19d60aeb069b823cc13e60bf304e4837d417960dcb06f998195cf620c5b069d8271ca5f9e7b184008300410b60c8705538269ce3d21e930b498355415460d63070982b9419de0d390b608ed1c19420b81146792fab7b63171d5758a66c42dba0957070785bfcb4da8dd10b5382e6c1b3608c90b9bb66c4152a71e94e50766c62dfa16beccd8f26c42feea9b1b12ba374393631fff40d885dfc13be8dd148d8c5bf43ffe1f3f0f3caca8303630c01795882305df4216fd0f3cb2ac35d631fff0f4b85bdc14fe0d7f795875ac6163a09930fff87ff410060c030fcb85fdc3f3e089d054ebd8c42efdcab18fcbaca84112df2b1ee5885a5c15ee0d4f056f85b7c2cfe097f46e885bf59221dcb1840082c75a1620d8105e485f24105208e7045b87e3c119e1ecf3e3b8313d1ba20afd0f3c85f3dd822dc110fbc85a3c191e6da90674742c6163a0993659885e741c460923062b8203c1cbe0a3f739882afcd4ee0bff3b0387f343e5a0949255579cc6152a9b3105ff829cc12f236af14f482c4b36630b730656a64c53941cb318400823c5d26216810f7082784142e0d1705cba37442dfa1f177298a14c416e60cad183985dac11e60e0b0728b2a841acde531843a8370df2628531857e8355bf2630b730656a8c85326383d14c107a4c6163a09935a18836743ffa08030601837dc3f3e17df044e82a75fc63f631045fa38c416e60cad4e50a0f44a3158e31fd68827fbec630a95353b827fc16e68c31052882725546208750b3a82efc2dfae4615ac86a8c62dfa1e790fe198a4c2fd6) (ReplayFast.packedGroup 4 0x3ffe830906e482b9c156e098f0ba78333c139ec2f0c184c23c43ffeb5090b6882fc43ece0cb70f7b82fdc181ec2f0da84c23c413261fff4204823e419f20af90b7c87be4182e0e170b3b82e3c1a3e0b1f0f4f8267c173e179f062f8297c2f269209044f9a9dc1abe0b7305ac9f81c3cf21ec54d04ba824d5160a51046c8b52c155e9c0904419b2045926290acd04c2724d515ea09f93083734e79e1f790bbc835bc9f7e16eec904c2a5598120afd04648375c1392082d0b9692aab3813446d20698390cdfd5cc0986af832b416e69ca152048b604af3e0d3ad204c232493a60dd6c204fbbc41b9a98090673adbc330130c01067887ffd3fe21741058482c5c1b2e1f97042b8395ddf42bff152b88225b7fe30cad057e82d5b3fe31fff6df885d9c1aee09f70bfb8283d4fe20cad2a478343b4fe31f770b7ea3744e36e17590fab76fc70ae21fff79f88277c3fbe0e3f61787cfc63ffed1f151f88288d85e208fed1f8c7ffd1be2177f0f6f82d654ae28dd10f9f82bf4115a0afec6f8fabc545e28b7154f8a95c4163a09930ffe8200c180616ff044e82a7416b2fe30d4f8c2d65e56216bf0656beb442ffdd1f18fff85ff417be1eff0fbf82d651ba2a571065f832b4fdcdeef1c578bdbc417be1eff7a787dbc72de2b6f184278373d72e196f1e378835dc141ef4f0e378c7ffdb5e208ff0f6fbd3c3b5e3aaf1072ba0bc3d5e3))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106)) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 25, 33, 41, 65, 87, 90, 113, 152, 168, 193, 207, 213] := by
    by_contra hno
    have : (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 25 ||| 2 ^ 33 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h33 : (2 ^ 33 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h25, h33, h41, h65, h87, h90, h113, h152, h168, h193, h207, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b12 b16 b20 b32 b43 b45 b56 b76 b84 b96 b103 b106
