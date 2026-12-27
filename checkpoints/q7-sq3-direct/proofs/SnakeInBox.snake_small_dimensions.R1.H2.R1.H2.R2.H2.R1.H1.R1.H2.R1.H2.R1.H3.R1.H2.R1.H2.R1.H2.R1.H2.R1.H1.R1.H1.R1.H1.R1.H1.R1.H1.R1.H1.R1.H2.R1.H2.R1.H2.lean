import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760605864921497911300) (leaf 110512261111943))) (.fork (leaf 110512261111941) (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370723245044590043146) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279848181778))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 29139809902597) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 26940786663433))) (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 128104984289417))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))) (.fork (leaf 29140480991253) (.fork (leaf 64325255864341) (leaf 33538661720085)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 46734143692805))) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453641)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 110514274869385))) (.fork (leaf 114912455614601) (.fork (leaf 128106595147913) (leaf 119311039013061)))) (.fork (.fork (leaf 114912455598217) (.fork (leaf 119310502109321) (leaf 119311039013001))) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))) (.fork (leaf 59928820162629) (.fork (leaf 59928820162573) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 52232238784527)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 140243660158007591654981776))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341))) (.fork (leaf 64327135158293) (.fork (leaf 64327403610181) (leaf 48933972254741)))) (.fork (.fork (leaf 64327403610133) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 134704470319301))) (.fork (leaf 117112149942421) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232641470535)) (.fork (leaf 65427317907539) (.fork (leaf 65427317907527) (leaf 52232641372183)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 135804116164807))) (.fork (leaf 118211661586583) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 142661511833270045606740120))))) (.fork (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626341195803))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734))))) (.fork (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 70925010329689) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205353373736)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (leaf 141303419363561) (.fork (leaf 132507191877809) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 132507057856689) (.fork (leaf 141303419347153) (leaf 132507057660081))) (.fork (leaf 141303419314385) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4276503)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4260185) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4538783) (.fork (leaf 4424097) (leaf 4489633)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4522457)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4506087) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 4522495) (.fork (leaf 4555263) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1138755) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 1204291) (leaf 1597587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 10201292824) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13423108168))) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 116560447045686) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362828886) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794243) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 942147))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 16107044955) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37850546188))) (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 38521847846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39730249820) (.fork (leaf 40133034092) (leaf 5046837)))) (.fork (.fork (leaf 5128759) (.fork (leaf 42149421623) (leaf 5210739))) (.fork (leaf 42820592185) (.fork (leaf 5227125) (leaf 42954826297))))) (.fork (.fork (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5325441))) (.fork (leaf 5374599) (.fork (leaf 5390985) (leaf 5407371)))) (.fork (.fork (leaf 44834103871) (.fork (leaf 44968337983) (leaf 5489301))) (.fork (leaf 45102572095) (.fork (leaf 5554845) (leaf 5571231)))))) (.fork (.fork (.fork (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161))) (.fork (leaf 5669547) (.fork (leaf 46981849669) (leaf 5735091)))) (.fork (.fork (leaf 47116083781) (.fork (leaf 5751477) (leaf 47787254343))) (.fork (leaf 47921488455) (.fork (leaf 5915337) (leaf 5931723))))) (.fork (.fork (.fork (leaf 5997267) (.fork (leaf 6013653) (leaf 6079197))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513)))) (.fork (.fork (leaf 51277341265) (.fork (leaf 6259443) (leaf 6341373))) (.fork (leaf 6423303) (.fork (leaf 6431319) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffca1624a0c68e2a16480e6451fd427e0389c1cf60ec703d201e990f5051c20f4125e068fa947e50e45479ea3ccca0c68e2a2c9c75b542c494188e5b28e2a16480e6405d8071d83a481db60f4a07d783e59a2403dbe0e10072c03991477d1ce60ed603b701dca8e5d2831a38a8b27072583adca3a0d0b125062396ca38a8592039901f481f26d1200f6d4a0c68e2a2c9c0e640eb3285892831a38a859205939448c757439381cb40e57a3810e5b2890079c8733039a81cc650a60913039281c1e0e6b0727897810c48873228d82316c0e3c51771d674a0c43201469512be4e19038401cb0a16251790757239be891c11b194188640072d94638a32689ab28cda23b8a2f838aea332d0ca1e7550b1072d945dc1d5c8e6f288f0eaaa8588396c1dde870c03bb5162854314614a30e070c03bb039d8a29a1de213560708a3054a0c432002aaa6a2545f4a2ee51760737944ac755d021283a542d81c5ccd1f0e31514c4543516ba8b8d14ca5062190015544d1f26a20f6ba8588396c150c073047338392e88f43ffca1620e5b28b003be91dec070c03bb01df01cec511f1de74a0c4320134784bc0ca0c461b819000e645156455549f683840d8040e585144073392831186e064028115149a8a2512b8397328310c8134c6a1620e5b07b523a18a2403dde941889a204d586f941cd60e67285892831186e0640072d8392c80508726491081cc19a3c50d34555144bca23a1cba9418864002c91349672852831186e0640072d81648a0448ad325b50728872d83a7ca2383aaa1cae0e660731839a81c9c0e0f072512831a19a89a205250292c0a3c0a4604d5826a8134e1be509130396808028624685892831186e064009108a7a980508726668f1268c1cc4872a45951433c6b4885ca05d382e88203485f006ef2377d0de086aa06ab835681acc06da06df81b981c0c06c406d301ba01c1406de03801434d14c428ee0317231aca1ae0a9f472fa155014fc17ad42b022068083135de94188640042b82a5a714d2831186e064024fb0e5e856982b6a860439681cc60e6a285ea2b6894188c37091081cb094188c3703200489a810528310c804a806c031226285b928310c800e5e668f8e5f89cc4a0ca85892831186e0640056d4e658571142b11ffe073463ed123da854a1900146f28161cae0e632852a28ce560448981c940e6b073503938940a8c370733141b5a1228ad3070783968935e072c0727897811cce40282810994a872d0397d36f60e0f02002235d98922f5925b70bc4437860b5e60be06c391a3c8c8b0657819f81a0e06a2055312ba8228c507665882107816951ef60800cb0f101d0fff038a01cf80ec80f3707a5931d07a74383c1cb425e06823141241c9e505a0733941840ef0ccdf0ca50b5ea82da2b68a0b80ef268118eefa65936018396502084af8399c08d88e5b28291413911dc50121c5d0ad3039601c201c9731ca1c964b7f456981cb0a024652a15544d442486ca0f84d1026ac135409a707278396c0e10503a072f3283d0e50c81452690aaa0733940bc8050b5b6265581cb915b44cba472933430729c215ca04c0728666f8da950e5c85ca056d13f9a812d20bc39443aa96ba63abe15ad2b261c9c0e5a072d9404913c409ef04f701ca10e644d0d43840db31a0080bae1f9e839be5745399515c45001439914025905e1c35262212b2477941cb9a00807080725844767fac1ab9966c8d5e931d4ff927fd21c701d1e0f6e6730120bc77b4db3265a53fdd175d3fd60e104fe403942d6d8932c07264a3c0851835f4865446458348c0d4412440ddd81c9928f084ee16b485a21cbf0e4b0236218919f98859c0bb1136b4966c4fd84378235680dbc15529f844fd4429207bbe785c25cd0974855453688840d0b708ab705c90550a7e521cca59b411b10c48cf44459b05d889b5a4f7027e0a13e937c410050c488b5327cca17909456a8d51081814900a4036ca2785a727189f686aa06f9237cd1b1e0dfe06ab835681b2c0dda06f3037580b30cf7d453182ae80a640a9202dc226291316840c44bd217a83914c9ba459f175aa7c6a1490201a8973425d237f94da206aa02dc21b0417244eed0aa14f0b4355036e81bfc112f46f9237cd4d148d5706ad01b080dc00dda06f3037589dda05504200a189116a620f102cc2103196f8853e05e3031980b70849c0b79040142362189116a60dde437821aa81ab40d5f06d58374c0dd806f803800403463c0b4350e4e02fb90bec8c520b56015780ab8063c059fa15412d72847e027d027c841e2040c420e224a81ca48e564729a1ca90e4c8bff022801404142c58d69da48a470292028ec0a4004fa04f913a089e268dde46efa1bc10d540d5706ad01ad81aee06c1036d0374c0df00d7b0362035cc0e001c9c05f7217d90bc207320200a11b10c48b1e05a1a82f4c18ee4f16429902aec081884a1022c0d2fc12e4848152034b7602a8283c64da41cc82ec436ca2785a1aa81bfc4f054b7c912f836081be0393821b46776939a11a442d4c0d600dba03720373c1bfc0adf0897a37c91be6a68a46ab835680d840dda06fb8381c1bac0598677313bb4157c855045e34b7c8200a298c0a6405b842062128412ae25ca0802846c43122179067d88abe4419810f814c60a920206223bd0b708c1602310255c18d408564317230c98db53b2d67d2cece03994a2b8378235680e00730e9cf44e9946ef2377d0de08de243550355c1ab40d5b06b301b041b1406da06e981be00dd0070006e5825cd0974a6d11fa33399d0802846c429902a48081884a15af4021489d4c0bee42b0a403508e821fa08d88624674fa2cdc50f4b6ed063b85f685a981cc86dda47d8056f82c6c2cc53a390d5406c106c501b6812e684ba641c09b440942853296ed04016743a298c0a6405b8420633a09af442af9157e85e102dc33a050e6536b608028973425d24378172405c8041949ba86dfa1b810dc286aa06ab835681bbc0d8b06db037c81b0c0973425d320e04da204a142dc214c89cc815420aa0a61b96ed07329cbf0b9202e3043690a4817da80f931ca9ca80708272d01ca16d993436150c072845d701cc11c964b379b8d095f270e217280e11393e99a732ae9c348a86080d2dbc81bbc8ddf437821aa81aae0d5a0365038180dd00e0a03800392c0802862443983371910ae054e054b01c999a3c49a3073121ca951dc062e6714839490bc80a0b0e2a2b43c2d54884a221709a61b70920804526046a45b3a22c8438296aa1b678332d192606a046071762270c01cb99a4a397e150c0726668f1268c0e100401423621cc114c44df0444981128112e0e8b439e22ca8153c853e26fe016e11826057e4373237390d540d5706ff037c90e9418911bbc8ddf437821aa81aae0d5a037301be00dd007001b68c9b28312337191cc4872a442b82ca82f48cd27054f279d4699005e105e303949420c053e0806818b95228b6e102dc2d0a482168c6b0324011a91bbe8e53463b833bc1a8e08b206ab818a10d880da60374038280a0815a6072b213e0a26429889b56895f05d705d88966c055048be244b40a6c0b2e039b21c991cc48e5f42d1136b49b5e0e56460f934999a6449b30e5509f21252cd4386c525bfe30f41ca19062cda40bb1044b40e4ccd1e1cc5040143122172820348ba705d10dbc81bbc8ddf43782378d0d540d5706ad035780db406e6070301b101b4c06e8070501c000d5c0726668a9268c1cc4872a45950a3b8153e862e453f031ac1cbe840c440d011589aee84d210832394d0bc8410038a9482026ae251e1191486464cd42322c191c0b67468f01a7819d60c3b430f2307817f60630072b215f916b49674427c02c480b140b4a050f21318a264100111aeb6e1046b211a96e3088b2064583228195e0cea04072b634084208b3072b2238d09f00a22030d0705d13be8a1e4263095b856bca76a69da1aa81b640dfe02a1240341724461e21b50d8a04b9a2e480a848db346ab8377c1bfe100d21c505a29a5f0e5f456b4b77845d0307c9a56b7980d3d0c3a666b22ff814ed1f9e0bc883b29a4630ee15ac1c288fa7069e464581a180d149cd20ad52ac690ca4d1549222348d0d288c8b064b019500c951f669a2614786e410c8a43252322c192c069e034a2307a6224cb49adb1265899be0b5a668322b5e655c1cb99a02c8c502d1125f9490c398999fa4cfa45554a0f86a3a19208b48a45299d486380314217f899e6061e42e535d3834f234f919160c8e03430348c19e60d1208a34819846bb338c0c508b4b0471a8a41140e9ca60a0805fe13948a38830f434790d208c8b03240348c0d440d3f0bd924910dddc3ffc16ce98c5173d08d7464521919191e864a5adb0322c191c0648064b019d81a3c0d36034f0346c1a8e069409220187918768b6751830a3bc183427ea180f07320396120c5186e0e6b2658cad883840399e658c27ba417d32b113dc0e4b2014131c83944392e6555014e41853275134409aa04d3900a10e4c8e524729a70a04eb6147809220bd2117fd31e198e405ca031221ca11cbe9c28256391f4c0c3c8c3b4397331e46de4101a4398237790de086aa06ad01be01c0c070003933268c28f02f4803952da8951dc04d21083218b91ca685e405eb0beba41d8b5e872d81c201c96072c98e74b7f0eed073298e3095f96f14c6607318396898ce0e4e072501ca10e5c9c282029a7cd84afcc4585431311c1cb40e630725131600e4c87305788870a01c9c0728529712658d7d531240e508e4e03932d8041cbc976208968398938b440a9643281920191e252e6d490aaa07274ab184af8398c1c952db610ae0fff261c22fbc0c4c0c4e039001c880e9807d803ed226ae5bfc3ffc9810896f2605130b90e2407a645d701e71807c3a9a1ffe0e5a260f83ed81c7e0e96076f03e980fac0fae2610a44752002dbd21ffe4bb51ee50bae260d2385c1c6e0e3b973b0e0f260a239c81d1c0e920749cb99a60823b880fa80faf972b4c0d43e9101883db52dfd0bb00eda970705920593974b87ff92f0897904bef25ffa39ec0f4c87a804d5cbeaa5fca39c81cfc0e8e074912df474352fa41cb4402825f223ebc0e420ee203ea01f0590c32ac209f80ec6079b03d181e952dfa97c88b27058f85cf02fd28eb2957d0e5702002235d1cb44bdb4405023881c744ab10e2d4bcd454312f4997a685d8076d01f4895603dfa1cc72dfe1ffe0ede07d301f5895603dfe1ffe2f4b25c212de08f9c1d6a1c2e0e270715038dc1c764b7d1c5d072c25dba2c9c6dcc89ab075b8d2ec69720eb3039912cdce6ac383c9768978295961f1a13564b93072b83968973c8b32071b83a380ed40fa303ea09cf5966e0d1e434821ed9191606480691833e851c627411f0f070897370e2b6565871887358392e5bfd2e5496fe87416565874487b9b2b2c7c7c17600e3c0e93076d01e900f6007d225c2a354d0d5406f80dd822b6897001ee2223a47c31d670bae03dc2164895963e2e0e592de20f3c93989563053e02dc215500bc2843a0e652db6150d2b66080286c106df82af9157e85e402f0820c8250c6de83434396896d4939890634ade0735120c890628c3707270399896c28aaa95614b2b259c92cd513c404fa04f912b591cbc8ada0bb101c990e548e5665a381cc1225a0a6207312154136c88c1f045d014d80c900d0e068ba9268200270a05e220bff022811f3111a6841e045d0203980c8417c08a30207c577c1cb91cbc911d4d8c3c6f872f32cac965489ef04f58279c37168eaa43a922b6a57142eba56bc1cb90e4cb6010bb10397d80c8275b17ac92c3516bc8d1e43482322c0c90067e0351035481a7e0aa6258a01ca995d320d696220e536420c855a4c3ca03a507040082002103a3594100111ae873042b7044b414c40e6242a826d9192b01c5a02d1014d80c9031c702d72345c6d488d1e468fa2c291616841e064583238183608ca045b021890d440cb70471a206c0c508a0a08f54ab465628b6784f58279c0e54bf14472b32b7e48ec6ed0923aa8e84b7f8d8a8543039a81ccc4ad243204ad68e1447caa5588e5e873501cb91c9c1c2823e50726a55c11f240fb848134db181d718154cf764eb635ff9459275b241bc842834f29f0c69fc2dec0b7c0b7e061d217f885941c9913df28162e7c17400bf40db8c1d4c0eb6941f0fff048f83b798f923b9a0c3c8c3b42ff35e6a53b12a0112be4a8425558383e507c6f0c36f649ec254c0bd645e220b5e6054a34790c900c8b06870345c195e48c302b7128fc0eacb7546d490400446ba21a810d6086e040312a2c1c5e85a202d723479191606a26f3d4a7745af2347919160d0705b3b29e4717c100111ae888f02244a538707929e937ca490d439d31f84743c392a507c2dec16fc2b3e3786d7e6150c0e0f252eb29a494d489ee072b929b5378671e6901487462513a73da530ca66876383b581dc720261ffe07da03a501e981f4d203a94224a1023e483d4e408d2831080088d7461b92945111e0448046f0237c1d2e0e6e44f7c1d2a517a160094444a3e251823cf90b440a6e02d7234790d208c8b032401a180d140d23067d0a38e4914b6545b3c100111ae859a139eabd091a3c8d1f4645832381f0e8c8a03400b2c18bb70196931b255a1cd40e63072bca0f9471a741949591f411b1496ff80df0d1e4645832281a464053374705f805f902fcc0b600f9f650902c7c1f1c85a202d7234790d208c8b032401a284f6a45560ad43e3a8f923eae8f921f720c8127ea107c083b159d0fff250423b7d8fb43b9e1ffe073463e887368727920c52f0526291b1486c64355035681aa60dfe06f98dbb4816c30dc273025e047278392c93da89ab0394227b8244c072664d19265c72fd27ad13de1c9a0e4c848e24c681cc81cb649e264d781cb01ccf277a1cd6072c07338dea839741ca10800c9bb072fa15a816bcaf110de18bd641a3c8e5b073581cb919160ca606578341c0d4437a44d7d2d7e5936a8b7e02df02dec187485fe03142be4d0b48227a028602b498d74883b08c10bae0e5d040146a981bd0081889571727056a4ea5095e12e504fa4c37062e4806842a82fb4d6d8932c14780d7d285180ca88c8b0691849101876861e42ff291b9b87a51e119148c8f43252322c0c900c96034f0351c0d28124451e3056a6e070cb2432d21920192c481a549925ec91a946ee61bc6406a15ae4861424740aa825d225cd126e5d5a08028dde46f1a1aa81abc0d8a0357025cd806212ea080088d76438ad6d8902847fb644091fe40c3ca932646328c341a7c86480645832380cb80690034d035381a540661068902d699020a92405a3831880aac08e3518302bad16cead96022901604101c849891990c9a485e0c9b856b92185927a495117acc9508519c9178db222d7936f649104324034791a3e89e70653834381a2e0c8b0647015b80cfc0680248f02a9c460d24b60800852c2033924b816bc9b7b17ac834791a3ea8e30645832381514867e034049208519c8a182002235d924a841e045f2121016148a7216cf04004587220fa429d24798f8e2a2a14dc083e90a923064f6b040144b9a12e97f1684aa049b1002885aa32bd19648c8b032401a781a4d243a36f61bc31471a307820023ffc919a29332467923b836f61bc30db222d790c900d1e468fa19e81a1c0d1706970322c191c056e033f01a00460c0c3b461d22e796e6cad95062f82a9c226c42ba123610b54657a196119648cb34645832380c900c930679033fc1a56069e068b034381a4c0cfe02b708c1808008fff061da30e9173c8b7e16ca82c29154e28a9462f9bb7a432842d6433c652a461c3ffc248804a604b3a171109a42f4a0d3d215690ca488124890fff2429122a091421b7b0de186d9116bcb5f94324034791a3e8d1706970322c191c0c9f0657819f81a0e0d32245528c180bfc489816cf0c3a430748a283512352919160c96068f0196885c49d49123610b54657a32c919160648068f01a781a4d223a0c508b7b05bf02d182082c88c057182efc215cb5f8154f48555af28b57846ba2d6916148d1e468fa15c819160c8e1088a32dc44f51efa11ae8d2346932322c0c900d1e034f0351c16b48b4705a30238d0c508a0a02ff120b461d4235d902847fb5499219200cb8069006a702d69526e40ba36f6124490090cb2432403498460d206a15ae485d085a8cd45afd432bd19648c8b0324019f0191e0d261471a7669b33061e85539176c407520cd216a8caf46592196919160648064b034785264c81a4bd92352816ae85fe0637110d9471b5f982ff02d9d0c50a91b05e70286d7ba417f81a3c8c8b523736f467bf069e5afe8d3f85ff8851c5af42c8a401c19008f921cda80fca0626b6c405380ff0400467901a201a3c0d4b05af22d6918c685820575a2bb9104e055614bd0d23434a2322c192c064a0a3c288e869347f182002cfb915dc8aeb42070a5e82ff47fb87ff920147b946f864054235d228ea27e901247c647ff91f8871f5201c397438580e711f1a1c1e0e4a8f8d47c90f751bc3460f0b5e468f21a41191606480691834fc2488d7e68fde0628460d82d1816b48d1e43482322c0c900d23069f8491061dc1a891a8e8c8b032401a781a4c17b2492228d385ad234791916068a148d8b0fa3e48e4782d106dec0b5c92440348219201a7e8c1e186f1f4a28f0da920c488df30380017d94ccc2fba80a69d461c9e12268f9304d408a6897387ff900f87b94114013d4235a80d500fa0c880e5b8f89052c0add2f592029ab1a8733c7c2a01f07b8a08222a18175607328f792d9211c726e711a70e6b2286039281c1e0e63072b839388d8207264cec11c4915c4072c0735018918ec88ad31b00a1c201c960e624733039681cbe9b1616ca2b7105e22275b17ac8ec690b4411310394234791a3eadaf04f1028c814540a2e04f50c71c19160c8e072b21ca90cbc0666033601a88196e0cd320260394912ec09320505901dc1ca68a1f0254012e11b148d8b4363236390d540d5706ad0356c1bb60dde06ff01c101bcc0dae037f0ff75149c8a97093991d940c5c8bc706058730607ccc73543bc39980e100e4b072d11d2d13c40a32028d028a8145c04f604f3027a822620728472b21ca98e9a3f1207292a4ac80de111d22452720088ec6188d8086c301cc4a709138122d790ca88caa4655a322c191c0648064b8327c195e0d230351032dc0cc20d1203530342c8e5411310394227dc52660e5e53900cfa4223a0e526349bf3b87ff8f201080088d742b50f1fc8d94a93f45a382d1811c686284505018005b2c0b6744072126008b804a6029e0847d108e84d208890e624735039981c96072c237e227dc1356470703840f22a0cbc2b4c0e100730578886074165c2f0f56d785a901caca349784f31e3039431b381cb42dc4237aa2b4dbff51b2d0b440b47038c0100111ae8fff07c322cb88d8489f304fb03cad11742daf432a232a919569c5a4645832380c90072a46450325c193e0caf0691832dc1a163b884471a15b109a43c5802220203916ce894a78d509a204d50396a106439685b880b5a468f21a41191606480645032bdb83caee83984215c8c088ad3039321cb00e100e4b8d6308d7465781a8811c69129022702d692dea234e103e15da8d5a3c8a039831434ca54cfcc8d3a89e204fb827cc13ec0e5a073121ca908a0252e46452322c0ca808d3445d0e5687312397d0b44468444d1039988d260e5a0735118303944964c3294a725230f0cfa421b484ba472929b4413460e535661a6c7c1bbc90d2686b194a4733039681cd4460c0200a235d2262072853900cfa41ca4c618230f043690974892a231c1198111b408b623332322c0ca8461c4469a20e808a0040c449b072a865785a058bbc0a170729a12a072b4235d8c960b5a468f2347d0d208d224645832380c900c9606578337819c60cab033c0238d80f6044e1f8a222e8469c100111ae8516028c044a52ce806a246a52322c192c0654065b0196811c6844e1ad4a234d1036041e101d0400441d9189c8c2c8516028c044a52ce806a246a52203919160c96040d810380ca8065a8b3504004200a22d8110c461c4729a322c12a40c8a4c3b0d8a4b8031a58200232680ca8454210c509e604f53f14945202d691a3c8d1f46458323819140c9f065b91564443c51e119148c8f4645819201a3c0d4708948b5a872d039a88b5a872662dc2cfcc8b942f591788839891cbe840042d109b3182f82db618e3834791a3e8c8b0647019981a0e068a0699832dc19a606800699117848b9a080e441d820f825db14860800c5d962acc5d6846ba238d1434a2a20800881b8a13097722c89163c4074100111ae89a31fce2206c10ee080e4471a2868cf9c10011ffe081b8a4b040045d902ecc0bb407ce47c5216884d988d1e468fa322c191c0c8a068381a000ad08ab3441dc51f83960399833b02f590a3c044c41c960708039821ca1165cdede6c02072c229fb168d22628e62473302c785eb214780e4d0e66039322c8c5eb2252e44fb8964c0e100e4b8b0908d7428d044a511a686a2445b0322c11c68cb66b530400441dc52182002235d1036040e040f0d6a411c688b60469a28c8145c12fa1ccc2f1117ac83979080088d759f4839491cc48726472fa1688638e45410db2216b90c900d1e468fa345c19160c8e064f819980cfc0d070699832dc19a60aa622aea28c8134645472290820391036040e1ad4b72fa2a9315640ad08bce2f650400446ba20ec110c080e4471a206dad4c100112ee4549441d9151d101c8a2e040d8207825f42b3914ec5eca0800883b0443a2039116c040e11a71129603486a2a29e114e113ef14be148c0e5e439822cb9fcbd14a10e608b2e215c81ef10f7c0eab42c80bd64a3c4257c135607304597104208a3c870859550ef343bc22cba15d41038103e0ab6486c85788200220fa041c206c407514650e7c077644fb826ae28851451148c09f70779b0ae43bc4985913560ef35fcb8778838a01e7915b51422690245f20b000596039644f8840f8558a02e0990889f484ba46fd21bf92d480d5706ad81b080db83f4645bb855293451c9c9fcb25c013135077512be44b144d102918135409a719fc1135515a644e4442b8395c1c940e0f0727039681cd40e660731c20c8551a15493294853e0531848d91bbc8ddf43550355c0df80def0623230ac17aef1d20e100e4b072b839381cb40e6a0707839281ca48e66073181c997cb2947846452323d19160648068f0351c2dd6bb7b072f239381cb40e6a0729a39491ccc07265f2ca215c6e1c8b23091ca53c072fc39381cb4426444f10291c1476052004f9827d81c9442dc072b9114c1cc6448545698383c1cbca7251e378d2dc1cd40708073301c9988da42bc472581cc10e549b0c1dc3a84190bc81c9c508181be11be486aa06ab81b901b9e0dde0370410ca23b111f40f8007be0755a3ddd0f188b23667d0ada1a5b839a80e4c8e6603982ccf8395511881c1e070807331119d1cbc8ada1e378d2dc0e54baf308948ee1d1c963b2b420d0e6f0755b03d915b43c6f7657072203a601f0115b427251e378298877363b2b215ca79d42f4897aa0ba126e26085c2aa81cd44320073190c5132940e0f039321ca91ccc07080725839591cbeb80861831080d14560a2f026902698420cc0d8207a8394d81844323080f22d6d0b420b4a02d2018a118bc3ac24355035980d6c06ca036d037180dcc06f2037e11050882c37d62080016e18206053e061fa2a8915e60b164374237491aae0d5a06ff8382c8b4c15300a950fea080088d7444d82278119608e34657a196119648c8b0647019200c9c0cf2067f81930191e0d26021e0203916ce8a5f04a5029dc0ab08acb108f046c61ce10fc117764352607fab43c10fe88fa030334bc8200a235d08d886244da683f1981fead0f02fa23ff824fa86060885a2f580ffc166b441d0212c0848084a031723fec12540dff438123fe81aae0d5e07fb835ec1b360d7603fd0123013368ff20477a13041fde047807dda238d1f8e8caf432c2322c191c06540671033fc0ca0046844dd22acd110e09cf02b201f791f7e87e147e521fd81f9c8fea07e921fc81fac87f007ed21fb81fbe8fd707f1a3f4c1fce8fcf07f5a3ef91fdc8af203fc21f891fe687fc1fed0401446ba11b10c48887221a906d3486828fc644c52262d81fead0f02fa2159015960aab07ff0265c0998092a093ea442d17ac07e143ef21f810ffc084a031721f911ff60dff438123f2d1ff40d5706af01fa11fee0d7b06bb01fa90ff4048c07f9023bd1fde047803fb0238d0fe80caf47f18322c1fbe064e032a033881fb6043c4234226e91fae09cf07e983efd0fd8c0f007ef23ef91fc48af21e4d0fe682002235d17760c5f04c5ab43c1254110b44df220e819c4867246458192019140caf032e40f882002100511ae846c431226d341314ad0f02fa2133022168bd60425018b91bfe870246ab835781af60d760246023bd08f008e34657a322c0c9c0cff021e21048557c1be10d542bd081e30ae2218a21d610f1c972702280235919568648034809cf50ad43e1e85d6430742fc017e81f1c8eb6479123e5d0ad40b2302280aaf90a309ece86081cc20a2c40d8225342f66180215a81f150bca85e28b5f075923cb91646215a02280aaf911ac8a364d1936a7478d22c8c0ad4c6aa329442ef1d998726828b01460146c12394d350400446ba21a810dc0e3a03900384d1c3e8e224717a38c90ad40b23022809af216d4215c1c1f0b1a16bc9b7b068f2347d19160c8e034301a881aa4068006890451815668aee462f82d9d0c50850c02f3018457ba50a44857642bc07bd03cec857807c003df03ddd85561e3215b50ae21cbc8ada1392917c831229c94246c855246ef2c78114c606aa0629030ac1bec06fc060b8c3f846ba3aad1e54842e0a3c22c8c08a00c8a4647a322c0c90064e032a032d819a40ce2033b032c8199e0d470469a44a4819c045a043d0ede8471c2aa832940e63072b839981cd407264a3c232290c8c8c8f4649219295eb28c8b06470192019260c9604670119819a40ce2033b034781a96067406590333c1a8e0670034a044a484dc426a1cbf072a449581404819c6fc60e10072a4725848e51cacb7f31ca5412e0384039281cd40e630393213d81c960e570733039791c1e194a2127a215c6e1ca6164591848e5680c2c301cbf424d091c9b1685710421c7852c0ba158584ff8574e86fc46fd237ed24d42d0c072fa1aa81aae0d5a06bd0363c1b3406ce036901b901b9e070406b3835b81b440dce06ed037981c0e0dae06e3907fc84068c7f028b01460225296740351235191a8e86a44645832380c900c93067f81a6019b40d2603341083112f60976210581ca95b060e565e2902d9d1ca68bce025209929f450e52820021005141641df0206220e8101cb6a9420938fb5f248e51d7440e77608028624451b028ac09a421064729ab3e1147c052220f281ca983be0c0f0206307a518a416ea1be5a17d12cc084c237c106245cf2a18b92d72e4de13643c52072b303d481b0380673c30456049d34108727107691357075a0e740efb077701dea0de427dc83a20e5a072541bd978888d382fc02fcc0bf4072203a60deb8828c0eb647cbb052c1e4489ea0591811401e0e8aee42808344d09bc8c9619cd0e6383750eeb077bc1b887330395c836289e2089881c200e508e4b20a33fdf8707905dd833a41a044d102918135409ab05ef0cfe021940e7603bc21c300ee8bf48442bb4648394227dc825c397a226241964569815a80e100ef24725bec08384010010e4c872844fb8392c7d1eb7ae1f60305181646414c604581ca95e22415d422810190225288d348a301a89083c0c8b040721a220a6c1a211a248c8b06470347d3ca5051522620e4b038401ca113ee37ae1f6022b4c828c414c43933057518fe112943512322c2472072a472fa32680ca80cb6068f0dcd06f1616b20800be8f491c81ca981162f1105af3019008a008d3468fa4518083c0c8e0407234480a5c15da82921c9a80a4111d5b5b3b1c5f47a48e4d8646bcdfeed04d913440a4604d5026ac67f00774473b01de10e18403d456d0215c246c900168c941312099239d9825e3a1a825b048a0e188e2e44fb82b69397c397915b405e402fb29cbd7d800774508309a297e7c88577dbb05f4437c237c91be686aa06ab835681aa60dba03720373c1bbc0dfe0370036dc1bf610a644fb81de10e180ada093221550b88c2b6814c405e1684d0e764743227dc15b49cce36bd02ce0c488c2e061597898bc58624a061103c50b7086aa02f501be02fa416f02dc4203978b0238e81183a8a1a3c8c8b0645032be071d0334312410010fcc8fcf07e923f281fac8fc707ed23eed1fbe841207f1a1fd03f0410011a3e8690464701920196e0cab206d2226d69fc1001738a235e080086a246a3af15119160648044d81950196c0c8f5a7f09a681970dfe1d613c998280901f5125615a604df2143012ee0628462fa78083122377d0de08d5706ad038280e00380673c10dfe438021aa81ab406fc03780440de14d027881509131073583928815687b6602ec0629b66301497acc06a86a3a7c083972235d814488de046f870d57a5439a81c1e1c35201f072687330395c1c9c36cc039729f351cb40e6a07250383c80a68c8a4647a322c0c900d1e06a389cf53e042699f4543229191e8c8b0324034781a8e273d54390ad61e7f041e056922c3d0b806e721cbe8ad64ea304f4511f0ad60f89050104f5011405ee6147222e80400446ba26490994842004430f1d4407436290d8c86aa06ad037788abcc2442004322c1a3c16b20cf896f2217d083b101d068657ab8d0e871b01d181f4e075857b633cd856b0f8786c521b191b1c86aa06ad0356c1bbc0df3037f27aa9491040086a9a43282eaabc5f4355030a887bc100111ae85a21f94825dc80868877043b0f240471c5d100c508b6742f3018417c9c2c999f042a187f3a8ad3201c0399e01a43ffc2c3a077e45d70fb7872d8393c1cd700be126c09520819073207ff900ad513a1cd20e6c872c2012a3ffc0e5089ab0e6925e0456d0392c804089f70e51072843840bc3c801e8516028c01468225296740351235290e608c8b064b019500cb4123940cf0e5f472f248e416bcb68857888bd641a3c8d1f4515028b80e608c8b0647032bc196e3fe2454b82a6c0b2c3fc5073121c995b5e3f2904f5039591ca6872a42540287c12e68d8a46c5a1aa81aae0d8f10d9a379809780bda02f50eba90b708c0b6d2f3fd21fe28ff740e5489ea0e4d3fd8137c236291b1c86aa7f310d53435621aa81ab406fc038025f7888ea1c991aa686ac4357227980d540d5a06af039590df8070006f1bb3b86ef2378d0d540d5e06c501ab809748973472fa100111ae9239072f22d796d10af59068f2347d14540a2e03982322c191c0caf065b8fe901ca6bc7d443b821d811c6880e4ccb87268200a25480950040c472b224d813c61caa7f341cda16bc903c2c1d161d1fc425e08928bc6999fd112c8200a36280db425f4425d225cd0aa48aa346f1a20dc0854440609748973449bb2c48200a18910c883f4842490249809280764076b81db80ee40b6b075da26ac13ee04b846c52362d0d8c8d8e43550355c1ab40d5b0369037f81b4406f606f981bf817dc85f65fac22f180c5c8c73031e0311913b6058e02cb02cb80ec28ed343b423a7d13cc2dc47913062443b322f290c6806320623a271c0b1c0596059701d811da68768474fa27a85b88fd0a1cb60e677e8104014551a15494c36a35a4e121b0178ff0e6b1f9d872684fb87509084a39bc88ecfb7513c4051a0515028b813d409e603990392c0e1011311f952163816462bba03d08fadc779cfca03944fb8046bcfc945e1e3f190e610f164793afc7d223a8d5343552b9692c9844890d8c8d5a06bf836b888d4fb010b2c3f125e37844740e54b3ea1cad06245f7ca354d1aac86ac4357286c50d540d5706ad035780df006fc06f781c001bc605f6481681ca91cacb1cd031722f5d0c640c2f51cf111d073121ca911aea6fe05f7217d91cbc8e5f4ca5039590b4426cc57ac86ed0638e0d1e468fa438919160c8e0355032dc2fa00e535e3ea21dc791e238e7d90871c074783bd9135609f71f6a22c8c3618fb4e67da1f2a424c1b011f67216587d763e6e4c84111d1f5d83e6d7d683e581e3d0e4b1f4f81cb07d74070808988faf40e5089f7130b2990888ec16587922f22a1ffef21e0b1c0b2302c83e9084fb89859680c4476080088d742808114051fead21446b2195119548c8b0647032bc196e0cf314438238d6366b5e45ad4a10480ad4297a0a2c05180894a59d00d448d4a4645832580ca8065a1b520fa2d0b1c0b23039601c201cc487284398226adbd7444c5e374257c0e583e86544ea5e0839b2f96513c409f604f98f97d11aebb8a1b610a2456d4e87524324014041256162e06590333c0cd40cef06a38f19d12ee051c425f21430142e06284471a317c11e409be46712338d19160c8e06450348c0cc8ac060e4c8fff1f2d8f9683c84f189e2bcf88039541cc9f26cf94c68c807c447bda15a9d8d41b690db886aa06ad837780dfcb44a1c963c9b1ecbaf9212f0426c9e2bcf9181ccef87a0802846c431222db816de0bf605fb817f01c8c0eb74310a13d877140b2302c80f8800df88dfa47b9a1f310fa08f2343550355c17560d53035c0373c1b9c3e22422b022ac081888ef453f011882c6415f914cea6fe13643c62784d3d98072786d583640072e439322c8c0b200e5b1a0301cc167f407080200a398976f63c29472f21bf11bf486aa06ab81ae00d9c06d206ef037f80e0806c206d10f7cc57749262558a014780a42072a46078f4dd14cc0a9e453f073e9b6bc2b4c1cbebdee1ca3af189ef5414780a4209a705ef120c828b01460225285aa0b12059d00d448d4646a3a1a911a948c8b06470192019260c96065b03348197c0684117ca19a00cb40b2302c801cc10800bdab456d0396c0e10072a47312397d181e37f54d7981bf11bf486aa06ab81b381b440dce06f301bd84262a10445bd02df816f6049602dc22b49101c8a66022109b291ca6897713cc82eec17b4af2279aa34b703840235d5774872a472f239890a3c052113ccadfd50df88dfa43550355c0da40da208ee0e5f85d59b5e8393213d877143d3a428b014602252aa410d860b7102c4816740351235191a8e8d4a4645832380c900c96032a03478511c8674066f8196811ac846a42e501358089808b21e380399c7ad23d7103972f5b12f0410050924049403b02a5843b44f55079aa3d5f1cc5062445fb02fdc17f42988479921889147406fc4ba384ee9e37214780a420730472b21ca968208618049509e690944bfb615a60ada132b2395949668e5b073583989181e37f5430c06bcc0df88dfa43550355c1b9e0de61e9e016e114cc21045365224a8c15c14f829102c6a773e07080733bd2c8236216e163c234104df00271d08ac08ef426c2442d118cdb621ffe073447358da200e5c8bab1e5f0f3541c9e072a43982303c222437f559fd0aee90df88dfa429089e650d540d570372037780d840da206e7092857a0e858002b80f42c3294dffa08028a620f3a85ed02bf4235d1cc4bcef4663a199119948ccb4645832380c900c930351032dc1a6e06a606778195811ac844c150da13996dae08f208cfbcd89e6a070a016bc8d1e468fa1a411a448c8b064701920192c06a2065b819841a6e06a60655819e011ac844c02732db5c6c0a31e1454f2298c72f4a7fc7ad41ca90e608e624d79844486feab3fa08a221bf11bf486aa06ab836e80dc80dcf0370065290aa80a620b88a2a790bc2453242b43c8905d581ca91cb60e4f1d8d2398935e6122d168921bf11bf48dfb43550355c1ab40d5306dd01b901b9e0dfe0370037cc794422ff13cc840b4729c652968c885540b88a17840b708b7a4263058e79313c770fc528b30c5d0726427b0ee280e5c85961e4526c307912398a78fc203a0800bc7d58f3221d81176203a165c1cc21ffe271813848f1fc16bca7024655a19201a163b020ad9369316b5044178d70400446ba5839110c044208b888e383fe066547f5cb658471c16e150f40dde48690be792e42131856d2720863f814580a30cfc61176121a0a78211e1bbc0dfe4bef27804810225dd098c2aec50ed112943512322d2f3c18911aa686ac4355035680df007002eb308a237f70e6a1d758f0992f041a892268e7da08d889f3030c0287c786e86fc46fd237ed0d540d5706ad01ae00d9c06d206ef037f8380e8dce06d7026bc516804ac0277216e1118c060605332ccc9e14a18895168860606ffa1c011aae0d5a06d3036780de009af02dc212b04edc42692f0ecdf22c9c189277388a4b028f02918134e09aa1e0922b4c17cc3c1b459333d5839722b680e583baf03990ef9c1cce0e5e5d738e5f8200aee81150c3baf1e000efc914a6052a03da21e050f0cbb574b17016380b200794454f2eb407adc235d0b940bab078923c2945fead3b0280824ac45f296244324028681964da9a0c48bbe71deaa2edc1f668f064787258b8773e858e02c82983831222fd817ee0bfa02db03ee90f0887884310258b8773e86fc4799216400d5407d046c381b496824ef4824423b9f1e153bd01dcfa9ea82c702c8c0b20070803982392c0802846c43122ac5113fc0f0b43c021e892c5c0f27430c031190df886fe43550356c1aa60d870369037780db82d0444eda49750a7c084b167f8a9e8200a249809280ee743af23af91756162e1dcfa1d850b1c05900b090276d36b6311a773c1cba3804ee02164c1c3567ab072c7719040142da017840c0c282805f7237c91be6a53046ab835681bcc0db702de279d54814399c1cd6ee26164ca59e0e64289d1dc22d80077041cba0e6c8e4f76fb0b260e1ab3cc849587010426225ae0e100e4b76f30ada68ff050208f504015da6a294c0a540a5704098205c76dc0f57558e0ecf03d64ed3d15b43b5503c0aed5d0b1c0b2302c802a791eb48f5b436d236d91b6e86aa06ab835681adc0dce06f985a9d0bec8c0a6181283c0e041c448e4e237cd1ab40d6306db82199494c3d597600397e76703b445d80a2b68768e858e696f283c0729270205b3cecfd150c0e5e4ca50ec6c72fcabac1ed68f6a42b53b1b84f9831194bd4311e75f8292b1d80a2a187664397e1646aafa763a8b2e1500227cc764c856a072f210052ec40a620f3a87789a424ec7c38502abc13ca2322c0ca825c61cad3b1b1a428e5e9d8c0ec6839842aa9d73c2c8c36022d7a3294976202f20727124720730508181be11be49b0102aa01aa81aae06e406e7837780dc03b0542cb3b03934525c441cc485a216b53aff1cbf0ad675fb36cb039722c999a842b4c6d10858e059302c8c0e5c8ada072faeb89b00c1a891a8e8d4a464581920192c06540647aa388593b70f8312236681bfcb3fa557c858e059182c9c2442bacd1d640eb781c9eeb5e4f32a9ea5c1fa322c1a4606a21083a96683972dff91c96123943840396c73bae51e0c3006dc49288c46862f02818758029ea1d623ac785d5872e8727848e5757edffa11ae88da74630dfe0382380682ef38a4846ba189116a6072e472581c201cb60bab1ca3aea0d147609f3072b2b60d5aa80a160471a394d08f0089b1be5aea340d5406b606e301b980dd806f2037c01bf00b4037d1031721c011ab406f01d49816e1185c05ea061fa17d117f60bbb18c70a660303017882cd68aff424f08ae86a5a1a991a9c8c8b06470192019140caa0332019c96adc235d0c48b3fa08800421c39202d0c084d2aee924d406fc46fd237ed0d540d5706ad01ac01ade0d8706c781b380da40daa06e78376c0de80dee06ff01c100d840da206e7037681bcc06f60703836b8135e062e46158e8f474a48d22464b019e00a38850a1c810e8c4471c100511ae846c45a982d6d700c05a105a50394d272e88e342a5011e0163488ef42d0021281226040c463da5b04daa432bd19160676068f0147116b6b80602850b5500b420e5648a4ad0482002235d16940b5b468f21a411a448c8b03240325819140cab033c01471120e04684c882a3183952303c13ec37f559fd04400210e1c9016860aee90df88dfa46fda49a80d540d5706ad01ac01ade0d7a06c38363c0d9c06d206d501b901b9e0ddb037a037b81bfc070406b701b081b440dce06ed037980dec0e0706d70371dc944100111ae8d4646a3a3529191c0648064b032f8191e065a0471a116808d094f1444f01104407418916f6a862e45ed39de8312218a118d6af462d8231aa080088d75cb901ca9736a89f3072b2e70416b68d1e43482348919160648064b03228195e06a20655819e00c50850c028e2140811c6845a0ccb8a8c423442d280b48378b4b48018a11136050203512322c0ca80cc706712d5b8e480b4302134926a037e237e90d540d57036701b481bfc0e0704d78e64816b685a41bc5a18a11136050203512351d19160648032a0331c19c406760647811a15ab6051c4459039590a14bf7a11ae846c4312234791a3e869046912322c191c0648064b032bc19bc06a2065b8338c195606780314231ac0c5c8c0a028402f1c5e9208ef42410238d113605020c582cf8423d41891181e09f61bfaa282c220010870e480b4300df88dfa46fda49a80d540d5706ad035e81b1e06ce036901b901b9e0dfe03820359c1adc0da206e7037681bcc0e0706d70371c728c0b5b468f2322c0d4406284635818b9178e2f49726f38f71ca5046c4312216840b48378b4314211e00d4488ef46458e0fc1ca48a0b1c9923148178e37b54ec6221fd1274b4760802862445a9818b90b400c2b05130b37c18f696ea08190401431222d4c18bc062e46158e31d080288d74236234790d208d225c5e0322c0c900c960729232bc1994067805058b3ec720408e34241023bd37c088ab0495024e8127636d704b3210312dd405b842510b938236211e0141408ef5be581471463aa0fa5eb21bc317f606dedb3ec10050c488b531c48a31780bbc38a403952303c13ec37f559fd04400210e1c9016860aee90df88dfa46fda49a80d540d5706ad01ac01ade0d8706c781b380da40daa06e78376c0de80dee06ff01c100d840da206e7037681bcc06f60703836b80c5c8c2b1c5e02d6d700c38b742d08394d272e847802a50168016349b542ef90d1f4647034dc0d4c0c0652490401446ba2d6d700c05a105a50394d272e88e342a5032bd16348c8b0459021281944065402062928c2344235d1256389b10822322c195e0d230471ae254a7cc21dc1136102056c923359192632ea0d2086480665070105b3ce0fd19160caf066f01a880c508c6b02d202d6d1a3e86904691232380c900c96065b8338c195606781c3c81ca90a02092b0c583817846ba11b10c488c0f04fb0dfd567f411000843872405a182bba437e237e91bf6926a03550355c1ab406b006b78361c1b1e06ce0369036a81b9e0ddb037a037b81bfc07040361036881b9c0dda06f301bd81c0e0dae0317228387048859e0477a12082ddc22824471a14280a182d9245272395908980488030c0db5c58d41001196c0cf2067f8347816b685a41bc5a18a110ee2d9246a32351d1196089a06470192014be210443260323c45f2855844072258815960564108f04014507031a959be0bda02f001031577e05b8453f0394d272e884b20bb08d74645032bc198c0d2303510238d0c50850e0b13a589052cc2d6e0ccb870104a7cbc445eb2971a0c488c5e031722d6d18560bd602890168463dc383c1c9c0e6242c80716816bcaf59068f25d19b524303c13ec311e11ae862445b3a2de816b685a405a5018a111c68c5e0503011e06f928a160729adf2d0d5406b6036d01b980de406f8037e0df440c5c870046ad01bc00b708a660303049f515448b13187f0c2b05eb030fd0be88bfb05dd914782362df00312411b10c4896744269012c81ca6b7bd437e21aa80d700dfe03822ce984df259d117f60963061fa18304eb427dc595897760c4890870e48017d121348bc70e6106fc84fb860745e1e96a45a4d372c44af82eb81cb40e4e072b839981cc62f530735039281c1ede5e2dd68d1f4647033cc0d000a5f0ab10c8b3f253788091081c200e6c8e5e472fa15a83850275b05af2bd305e22d99611ae8b4a02d210f589108235d0e6c8e5e4ca509d6c5eb21bc317888397d16bc8d1e468fa1a4119160c8e0324032bc0d440d520651832dc19e60680069b8326c6ec2b7340471a2d286ec40c3b461d22ff816ce862845bd814386394a3bdbaecdd6d5236b75c462f88dac30f4dd5c200410011874af44462f8bdc91036081f156d040045af26d911a3c8d1f43240322c191c0c9b0329019e81a1c0d17034e019f8196e068002b70dce0460c0c3a57a22317c16ceaf7256ca8206c103ea5de6e6823064f7b0d231810b72e82002226c11a69bfb020f08628e2288d38343015b8820c83f01cae0e5a07270398c1ccc0728470783928244237164ca5370e9b4a2348d1a4c8694464581920192c06546e2b0cc7034f2fcc8ca53713865901929b52448840e6c8e6a1b842a0f1b51c10010858042e0707839281cd4bd6a1c94dc1a1956da921c1e07364735070a04eb61bc305af2bfb028f00d1f4348232380c90066106558235924883696187705d205d505b885d3817c80bdc0bdf05d11c598806a37f90e0086aa06ad036280de09b4e1ffe075a45938fb7874da2c9c737419510cac8cae46458324c192c0d23066581a856c9c30d9455410050a7c0a7e02dc2103118264c4218240b3a15ff0624463d031d858d4397d15ac1cba0d708d7346bb21aa81ab40d5e037c01bc10db410010a2c05180894a58902ce806a246a3a1a91191606480649819800cf80d2614488ac044e22096b44b52a26116ac0498420a09e542a3410010828b64613ec3a8e50c6238e16448b220b20b6e22488da8212d4a9124ff51bf0141e030ed0c3c8bfe05b3a2e1818341bd60c5109370b790b6745c31bf594762307846ba9c09168e065446552322c191c0caf065b8238d089cb64a15a6275b1b022bd6437862fec1b0181cb91c9e0e4e072d82d791a3c8d1f43482348919160c8e032403258195e06a2065b819841a6e06a60655819e06c80b3ef0394226ac175c36650e4d236b18752f524d80823595f9204fa0398211301ca48a0b04990d924223a04ba46c52362d0d540d570367037f86c8a8da208068271909cc84d846098287c0950bce20d5c9caa46af0378cb8dc354c1bbc111d1369a5c6ce51c1cd90c880bab03932bd49360208d65b18a27d80e60844c04d589e65165c36050e512f524d808b6e011ac846a44fb01cc11cc4844c045902cb822240c0f0e480b44924d406fc46fd237ed0dfc86aa06ab835681ab606ce06ff01c101b440dae06c709be00e50b6050729ab39d59c205221a0821391125404d844b32186009449e6a528aa86e6c028a8619f0072694e0872e85d58736833e233e919160648034835e793adab168de121cf860d830ed080088d747ff818a118360b9e453b02dec161e8ad25088a20fc120c0a1b110f095721b50ad64f290c1b0c5105fe515308d7446d01138639088d645ad232a9195685a6431c032380c900c4a069b833bc0a3885020c0509a205250292c0a3c0a4604d58269c13541226107e0383c1cc60e5a072701cd91c960e570393239981c940e6a039901cb00e50b5a8032001cc16b6c1478525b0c8a4647a192919160648064b01a781a8e0694092201879187685fe51cb044e50670ae20595039381cb407364236218910c80354b12980395c0e4c8e660725039a81ca4a79943942d5b428f029144324032c819b60cef034701a401a8e34c6072f2a44114c4117c4b75a1b691b6c86aa06ab81ae01b0e06d206dd0373c1bfc070403700155069d00abe45f3a2cec16740bcb05ad223bd0c5c8ac711828409c72b43229191e864a464581920192c0cc7033b034780d3c0cb206a381a502488061e45fd8d53114c4117c436d236d916ce86aa06ab82de809480dde06ff037980b7089675a74024a82de465297acc215c1cae04014393239981c940e6a072929e650e50a9144324032c819b60cef034701a401a8e34c6072f2a44114c416eb5a640d3a06a561e751a8f2442d1aa686ac44159f178200a1b691b6c86aa06ab836e81ace06e002aa02af90ac08b3b0415887e8200a1891153c9e75029f01031105c082b1a8021aa81b0e0dba06ef037b812b6055402dc25c190dc086e146ab835681be40de705f3a16f117ae8c1306398701da24c11b11b7e06f80b8322b1917ce8554459d82f2c1b768dbe45ad2355c1ab605a10563835a81af606ba08138111811de8e564463048c846ba11b10c488bdb05e3018b918d60628428201471142c0a1a072b2238d0c34047805ad2168451640c7b4477a1c110e0c8e0e446301aa81ab60d5e036d035ac0d7c1e7567c517aa42f097978b75a15a85fb88c8b06450348c2488bf760802840c4b3628c7847f8aff8737a2c9c3a741c29164e1c920802846c5a42a21bc08700e27071b838ec0e440408020501c296810848e02c8029886902071a48be22a790a7c08571a4981c3109ec348f0bbf2d2650bc809a61c3727bc4bbf227d80bc807105a488e1b84d5827dd3de4257c691a8a461a0c08668bbf29de4469005e10711a5e182c5c34351c3d347f22e709aa02f20840cf98c9c95148ccfea684a2725139009cbd13c4052004fb827cc13ec34631a35239ec1d1c0e764737a39dd6814848e04d3045f110aed13a68c888570913084181cae0e63689d340d0803040142f207271420606f846f9237cd0aa806aa06ab835680dc80dcf06ef036580dc00d63091b2b43c2e22881610cd072645918d1102e8407284729a39491ccc0e564b17072a8200a11b168688893044b83a2914c40a9e429f08d20686a8df24bc32355c0c0cc2f2685c86d2686092394531079d5a1649a28246085f645eb31e0854f2d0a50a7c8d222f4885e10dc485e182fb410050a420a4604d58d01867f012394531079d422f8b418043322049a0b4358967fc1aca0802840c44170105868202b140e551af316892303d85dc2a8d0aa48a7e22810e6f45918e8a838522c8c719c354d0d5886ae488901aa81ab40d5e0860b3f683550356c1bbc06fe213506da4b80117a836d25c00916ccfcc1d5c85901f250b23058f0eaf92f309c31364427b96c9c491116442cb95dd42fb92df215863768a3a2393886f846f9a1aa81ab40dde03631e3d8223048c8439288899eea5e0825d290044b9ccf5467b0876403b701dc99e641cb01cd60e6766d309a204d58398c1cb40e4e07330395c4f501ca20e58040143122cda5123e04920493012501d8e0eca076b03b5c1db633a5457106c3966c289e204f50279809ec09ef02e501d810ec28ebb4773a12e10c880d8a46c721aa81ab606d206ff0375c0dfc327e1473ac7604edc1da1671c863e0320014580a340a360894ab7105482333653d203b9d0d448ed343b0217281d768c8b0595813e80ca81ea052c3337a42e50cd7066a40ebb4773a27dc0970864406c5236390d540d5b06ff01bf866f80ed356e90ece831222cac83accd9866ce0ee759ba870a19a04278813d409e6027b01d812c240ebb46078a39d0bac06fe48a884b8873181cc99acc27bce68c6d9836c88a8f4324029c8bd946c390a3410be0e1406ded9a7c9c454f508a3636f7040059a9a293c0a50079a07afa7c68725b350832006ded471c395d9a4c10010a908a8f452d820390a742d9e667a863e03220bd4c1ccc1c280dbd83938666e1c585788271a822831cb9997039381ccc33324a2006dec51c61cda18fc0c7f028c028d985cc51000e6c89ef07271cd1861b8c68c1cb630c7431222d4c12be05d604fb839980e1031f2455501cc11c9c31f157888146814540a2e04f502798217c072a472b2c8e465ba8a22050f8cbcc65f28956197d818b91bfc8dff43550355c1b140dd3037e03698097089735473a311909c209360597a2779118ebcea18160bc665e90624543d0cb8c0c5c8c0b197586208312230bc50f432e303172302c65d2327e437e2cb9c6fd4374d0dd486aa06ab81ae01c0ea3da1bfc8dff43550355c0df00def24bf0b531961a37f91bfe870043550355c1ab40d8a06e981bf01b4c06ac03780448965908618061782cbc0b708c0e188f28e7594003038097089560b71040145a98c9dd0d540d6206c501b280da00dd3037e0c9f851ce8c46460702cbd65528956025c225cd126c3280579d2369d084c0d5b06f531a782002100511ae85b846efa1bc11bc49bb446ab835681ab60da606d981ba01b240dcb056f8397d650004b84425812a010ce854104bd02068082c2ba404e32394913ae3222058da1684638e05ae4e140238d1a3c880e464599978270812d84edc189116a60616030c018b9165e0c0b188f062446a9836c81bbc06f4072fac9810c180616030c018b91cc48c5e02d1029b80b5c8a8f4dbd8347916ce8c8b05bd81a897c9c11b1649805b84607024dc51ce8dfa46fda1bf91aae0d5a06ad835b81b440dae06c701399149c9122447b31e28200a2de812ac1c4d591fa1bf91ab606b206c704489519c884a049b08678200a97dd0c40a6e642c40214c2a04189114740a0e0505814181ca4b20b031721858645a31d759110e5f835c235c91ae686aa06ab835681b1406fc06d301bc063ecb4920800844e046922d791a3c8d1f43482322c191c06480645019f81a0e0cb70553011e910e6080e4211020fc151e911145bd902f86ff237fd0e0086aa06ab835680d6c0d8a036801bf01b4c06ac03780448963c431f602dc23038126e28e74be204b885bd025582cdc89bf519d31ef039823938d87414681cbc87304727014b04eb621b553b6242f98114235d195e10382d0304f60e511d36080328f70803062446ef21bc10d540d5a037c01c0020502fba181683f611ae846c4283023bd090408e34657a196919160c96639506244639ad25978888d6868f03528b75cc70108ac32bd0cb48c8b064b034781a9411290b5d08d7432a232a919160c8e065781a181a2408e3456f27ab82362245812242c6e08a008d6432a232a919160c8e03430344815bc15da1e3e0ebf0d870f1b9373030b9473c3629227a1b1a15c4070818630c31d12be09f70733039381cb6310318b8a146813d409e6039523959181e2f1e4255025580950317f1853a397d5ba40e624595872405996129b5366816e11bf485e1029a0355c8434282c12642df1025d2bce908ac04e643682368d0d540d5a06c78365c12f4ae9262aeb16d07312b71179cc160016561c901665842690df88dfa43550355c0d9c0da217ac8c3492252aa41035121ca919160c0f0505819503d40c4266270adc415208c2d51cc4872a53de22cac210e1c9009350b449599606fc46fd237ed0dfc86aa06ab835681ab606ce06e7837f80e080da206f30381c1b5c0dc706c7311a8e140bce4614c8e6253de22cac210e1c9009350b32c213486fc46fd237ed0dfc86aa06ab835681ab606ce06e7837f80e080da206f30381c1b5c0dc706c70c3250802846c43122303c4da6a8ee0317230ac620a3109422b022ac081888ef421302128169c2c6a09cc84e452008bc2426c414881474b4720802846c451b028c838502f39073122cac210e1c9009350aee95996109a437e237e91bf686fe43550355c1ab40d5b035a0363c1b3406ce06dd037f80e080d6706d101b500dc00e0706d70371c1b1c30d2025e0c2991ca489a30729ab30d59b0acbe568fa20ac11fc21fa16bc8690555e019200e548cab06078282c1264a2720e54aabc16bd27cd0e5105ca02eb01ca11c9c04f60e1e9c7683122373c1bfc172e0c5d0dce0afd0dfa492684e68314259d00d448c8b4e35072842eb027dc1c9c0b5307330b71054820e62439522cac39202d124da82bba873501001602489e205150c23909f80e26073d03b181e6c0f4607a503ce90f3c8ea743c022b5c13d4275b17ac8c23d10bc085a101d2fa11e7f04015837a247c09240926070b01ce01d8e0eca076b03b6c1d968e9f43b3227a813cc04f617f782b5c0ec08ebb53ad8bd64181e05d6025c2c0b41b1c961206ad81bf9473cc0686036072e446bac1a111bc08df5e95072644f50279809ec30594709039c81cf60e7e074703a481cee8e8653ad8be843a24383c1cc60e5b1826a385c1c4e0e2a071d8386d1c5ca75b17d087188394217581cb40e57072f239381ccc072a472b29d6c5eb20c0f1784a12a812ac303c18168e628200a2cac0c301c900310a59242200240102dc237e95c76840c46ab8721c562a421a16bc9b6613b6234790d208c8b032401a180adc3020452d02a2d16fc2d9e0800880e53d9229cc0b7c4446386ab48a1c94072e55748c0511c6c2f6c0eb10e0f072baf6382002235d6010888f0224039b90e8487404469a2b5ce2d4398c0800aff545b102d8c17640bb302ed0313c1c740f6f475921e090f7c8ad717db2217810b41c28101d0e0f072f2395c5fdcafef0dae2f63856baf6387272fea84d309668663a9f0c66541c990800afe34527814a00f548ad737490e52472fa15a84eb62f910e5d061809dd27f9459306540663834d80d3c08d642352bf3124888694541e032580c942885028e21410180ea4d212d6861e426e2168820022d791a3c8d1f43482322c191c064806578328c19e60680069b832ac37d208d657b705fe910ec561238500f8a4dbd01001194c0caf06838bea4101c8a5a043b09ced4efe725e11ae85380567a1599121408e3443b89d005af42d791a3c8d1f53b62322c191c06a2069b81a9816ce8c0602df02dec5248062842d221118e1402d791a3c8d1f434829db119160c8e0324032bc1a0e06a2069b81a9819560cfa023526fa408008b674603029bc16f60a8b452d02039107e292408578ad282d20c728c5608d38200220392ff4041e11a705de148daf44820021d180ed407ae139ea1ed91a3c885e042d165183932396808008e4e0733039a80e5c885e042d0203919148c8f4645819201a3c0d472dd709ef0e6d0d1e43482322c0c900caf0655a4b297a38d3f83d72f42874baf188509120d8665219200d20144016bd0c3a4e3c8c0783a301da81f460fa707d5a9cf50f6c9bf41ef51c8508031c5a5bc704014236218911b1486c64355035680d680d9a0369037781b5c0df302dc217a80be8adb2426822f1c130c062e4527230cc121e09df4427088b978d8b97c5d82bc662c92858e0731af0982002235d111e044803a4039b911a4865453e18cab85970607422242616456d0b1ad62bc383c1cb40e4e0725039981cd407265779a37f90e00964951a481aa81ab40b2b0397236280df806f00731212e15baabb825cbe2eba577422cb8303a1112130b2311d58ae96a4056d2c6b839721c995db80973425c2bb4c126e0e6243952b71038b409ea5bc70d8a46c721aa81ab60dde037f018810c302e2a1cc50401459585cb10c301100037e21bf90d540d5b036701b481b1c04b84417024dc081889af042509de82c70311d0dfc8d5b06c7025cd303a6d7a5d64097346c5236390d540d5b06ef01bf96e9c60745d5e86aa5d1104014236218911aa606b8036701b481bbc06f402dc230bc51ce8dfa437f2355c1ab60d67035e0381c1b1c04b8441701031084c084a05c9a713513bc8bd3051d028f80a2009af4270018b959fa08ef4499016788e0410050c4886c106c5037180df006fc0703012e10c40882e0617818580b70862e46efa1bc11bc48de346ab835681ab60d5e06cd836981bde0d7306c90367c0d5c040c44250b90d126428ee025e0b98016a60adb05eb85f6850f9b558200a1891181e0c0a0303018b90c2c0a220e03a1aa81ac40d8a04b9a12e1303a082e0433a1005084c084a04efa36991b4e8d5706ad8377c1bd416c1207b046c44d78128513b48bc70284014402e5031aa08028624425d236291b168d8e43550355c1ab60d5306f301bf808188620453501858204216f20800adf3442b8217810b4080e464521919191e8c9243252322c191c06480649832581a3c0d1606a38343c0d281129150e015b84b260b5e456b82b58150e2e0046f9a35680d8c0dfb04b9ab7fc2e348606031021830161c88ba1e57112f1eed040144ab012a84d9a05b84206212e914d40d8b46ab837985b603dda5b881c355bc9040146c52362d1b1c86aa06ab8356c1aa60da2037f010310c4084562f892dd21cbf04004e1406d9808d488d656dc21170195e880e46458209c1a3c0a8b458385ae8607824dc250a18820b440a6e02d7234790d208c8b032401a180d140cfa0888a15b84f6a85be151f0516028c01468146c11294b3a01a891a948c8b064b019500cb4046a56c388d68894a1a8919160d1e4d9904a8050f84ce82f09c7784f3022e823545a90188e8c464617030ac5b48114e4853242906c5418911bbc8ddf437821aa81aae0d5a06c501be01bde07000805018b90c64497e08745c720c1c6eda163c9b322488852610eea0ce08008fff020881258badc1001248828b904b5a25a9104c6626080088d7525108c38471c10015a0c96240b3a0b5b9191606540671019d85ab6851c444f044a5101c8d4644a50323812cc9b5a433a013692e44100119ce06a208948a3fd0a388cee4677a32380c900ce306558b56d113c08cb04072252812cc84da13a504004234222dc101c892e04b32273c4dd41001195e865846592322c191c0648032a0331c0ce80c8f169ea84c542088b7f02df024b8101c88b7023421368275411a137f6702e12d4ad034b5b08d7450b025182c5c2d0644b521408140c0cc74645832bc0ccc066c067381a8811c689760314211681324863613ad13fe21350bd30310230382dc46d707b542d790a2c6c2616a6176c15b7045609cd062445a98283859ba862e45ed02f4c0b708adb449b962c8623a3119181c41720802882e0415898b8365236590d540d5706ff037e8853458902ce896b60c30a41a0c94894b064b01a505b3c20bc20648b2831742ce8181489da08d88a26051117c982362189159dc8a3a02890288c0c5c88ef460502f1c906c11b10c488a4e45078142011de98d40c5d062446078b384149cacdd4507172d8236228e8be945ce808ac2bfe08d88624452721418141c6fe60c4885f442f082f180b70862e46170144818f69c1e4b3002d38445c5af8477c354d0d5891000355035681f2486fc038010a68200a25cd0974895304a9112b8200ab2dc0be89a5a02f205f9936de10320c488bda05eb071900c5c9774059d177582d1029b80b5c902a159d0857070781001592c0e5707330398c1cd40e5a072701cb90e4c8b26042d02178101c8c8a4647a322c0c900d1e06a3aa1c856d0395c1ccc0e630735039681c9c072c072fa44005862072843932b15d17b42c6b4b5202f1c188e8c464b21a303c0c180dde49ff01ca90d540e6244f5036282cf689734805012a809440e53472b2285811742c4344eb244a5253019d20802ac4643550377822f4164346fd21bf91aae0d5b06e701bd81b1c04ba4878816e808188bca420d0299c8454100520e4117a09380590d0be88dfa437f2ac891aae0d5b0533018181bcc0d8e02de243c489541bf056e48c0a188f16a405e3831192c86860c06ef24ff80d540e6246c5059ed0b200973425502d7909440e564ef08d1e84af818910e4c84f60a3c232290c8c8c8f4645832380c900cd2068f019d01a760ccf06a38a871225205900233023381cc4ab7509ff045e824d4109a437e237e91bf686aa06ab835680d600d6f06c38363c0d9c06d206d50373c1bb606f406f7037f80e0806c206cb036881b9c0dda06f301bd81c0e0dae06e38af6114560a2f10832134812c604b20729aaf8d17b40bc702f1018b90b708c6b05bd014f820ba84ac03090275872b418910be896c105eb017a80c5c85b8462f059ad1276163a0e55062455dda131812ee2bcf02fa22f580c5c8c5e2ebb062445dd82f6857908bc70317214488b5439494f00072a46078aefd08ac0a670c15a42295b847091384e8a3a050f97c889c80e5395890adcd1cae0e0f0725039981cc60e6a072d039380e64072c1399839790e4c848e15d3a215c4c2ca9165638072e55d126168200a20ace06cae5108d888ea079d2ae590d540dde124721be91ab606c006d7911a86bf036ac88d49c584cce273311b7045e817dc85f64b5aa1bf11bf486aa06ab837f81b9c0dda037b05b0456d6840142362189116a6294742390910118a40bca42d002dcc252a9b542def06f855828df383992b6f86c5037acb3ec16e85e54acd10e50911d03960100508d88624533389ccc46dc0bee42fb25ad50df88dfa46fda1aa81aae0d5a035c035e80d9c06d203720373c1bdc0dfe06b7036880db00dce06ed037981b5c0dc70b60840945628072a558a81031084c16ea0212021280c5c8bd7463384dcc17160a6b0845215f1115605704477a2c69122e0488206f072c138b0999c46dc0bee42fb25ad50df88dfa437f21aa81aae0d5b06ff01b081b1c07285369aac38842a16e10dfc8b8e06ad836384b9c2c9815ae292553ad828d84e22276c16bd1b5d080309b203992afd86a9a1ab90d540d5e037c01bf01bc64a5a1aa686ae4355035780df80de3213506aa06ad037781bf6426a0800a71104b5a881c4b54a80022000e4b155d0ab9d12be04f4072b8383c1c940e660731839a80e5ca106091306d59530c21dd426c2c984f9a8ad6056b8f7687350395c1c1e0e4a0394239981cc60e5a072701cb91ca489ab133389ccc46dc0bee42fb239792d6a8ad7037e237e90dfc86aa06ab8356c1bfc06c206c7040941ca689a31561a215c244c2ac20e4d2ac12e4109ea558110ea2cd90b26152082d7938500d1e547d869083932123813d42a7c07350383c556007284384026ad2f24257c1cae0e6610830aaa41c940e6354c305900236218911cc60708072923989210e2a9413338a51d0bec909a423901bf1488086aa062902f581bfc235c50810401428f01484134e27994b17039590c300c46437e21bf90d540d5b06c383778380e86b2036e0493110961c0c4433214f814ce2a7a10ae261644d1026ac4f32a9ea472b8383c1c94072847330398c1cd40e5a07270140454c294784b3a249750b200a1606ef239891cac86aa030c10f7846baa90d10ae2a454393298594f32a9ea472d039380a02092b0a3c259d119148c8f46492285814340c8b03240324c19c40cb203380238d135c089b1375072e42180726951b8a5a0397414580a3011294b3a01a891a948c8b064b019500cb46fa60e4c8e4e15182a7a91cb41c085191089e101d266711b702fb90bec96b5437e21aa81bfc10250729a11b10c4887080729292392c5c0472072b2910118a48d7215a65bae080088d754b28a5c5150c29f70471a32bd0cb08cb24659a322c191c0648064981950198e0cda0647834980cd0046a54472a5c050f88826119a096684d527168200a294c0a540f17454f2303c0db89251188f0400450d0a7a5113c1c02147fa2818136e115d04b32251c101ca8a3191509aa1ca529e714f0a5e082362189113f609fe078b2303c9284235d53b48c8b032a0347808d4848416b50400446ba32280ccc066c06838348c1a7406a206a90a5d91034082704130104052f088b2024202418116c29b314df8a701179629ac456d0e5e919a0996831222fd817f40b6a0791aa621188ea9614505837e9127e8d570d8529b10b12174582800a620531c8bcb14d58a60d4d142b4c0b5c8e5f468fa5768191c062843400318855b41cc80802a97b428f0396c0e100e4b0395239891cac9649088005cdd0c30040c437f29e6914fc0d5b0425917b84cb213290948097646138141108b4189117ec0f23505824938623c1891176c0f9e4797a2f9d0c300df353db0c4682fb2421c1eb68dba423211aa154e156a0800845444072328d11669eee52ce1cba0800889e04072251c107e09664dad224ad4b1c70d53e6c70d53d448cd0b13c2518142ca57a12ec0b7b13270c0f0623a49384e54100152a48c8b065101950198e0676046b225990a3889b704130454846ba32bc19bc0ce70471a1168289c84d64e010a3b51366259a4cce1270491d040048d6022681136080e44a397b6846ba2d18168e06284471a451d089c05560af10a0a08a3a2ab823d4a4c10ad4397e1a4c0d3f525d1bc30dbd8491030f48b21172e84ee0d589b17375b04014529814a82a8415b858742b5d3c2c14100bbc318e10b6736e1ffe2919030f230ed0bfc290b069181a89472c3ffc1a7e8648068581a414844349824888be61a468c8b42d10fff02470a41d24888d234645834281a3c056c16bd289a45ff040144eda13b910a4256e105c103211de88520919051c4b3a019d919de8c8b0324032bc19566fa6105c24fe08d88a3a0288031a9167c23be1876861e45ff28e585e32899850b28d28350aa3a5192c32ba49448c6a51889b6e0c8805d60c410628460d0b6785cb0b67869faa3790c90091b22c308d7434f234fd191606480657833bc216a41fe106e12861b7ea8c30dc1060e1877051c4b3a033bd240e971a0970922604f1013e80e4c872a541e0b678200a213c084825ca1746a2ea0d540d5706f9037781bfc100d05f5a2fb9171405d40b710ccb464981a8018768c1e42e1288a0c490c6b0c51062446b9235d91aae0d5e070501c0818f618ba12b4277e5142235e11ae8caf032f01218471c32bd19160d1e16b50b4605a390f58471a2d1c5ad4191039b423590898139a45269fe6141c72ae45f2289405b3aa07c24c4100136a2892e42a10d261388a2f98280851c832a0331c12d4a7ce12d70c860320862e8495098b846ba242c5ad4100111ae89070471a226816b4880e431c011702d3432880ca85ed60c4885e105e31789830b0c7b846ba3ffc125605010b170a13511b428635388a348d1a4e8c8b0649833880d302853433802ef918be595211aea2f9517faa0c10c900cc74332259690cd40c8b06470317c09808cde0671823c8df8c331c19a4067604b329e01131c147211aea847138888be545fe8648506508d74691a349919160648033b032c883fc394d2c5c395a1ca68a161cad0d23469321a5119160648064b019501964064a37d30a0708f50cb2083f1624846ba8be5467a06480314232c819de0a1b44f70d53435721aa81abc06f806f1816e1174c05e117dd04004665833ec12d4896b45c38105054742e684590229313fc825a95000280d425309f4516ce9bf219e5040053f3020391914864a46458325819e4069e034a014c01876a14f16cf067c467da322c19260d230350084f85b3c235d198e8cca4665a85c1191606480649886f91a340cef0350031280c3ca30d03180147116b4890b0b4d27df04b5a332d42e08c9305c301a8061dc100108280a8e45c382d9d1a4686924645832380d3c0cf7061da29ed160c84f60800840204231be3938f0400820029efd149e052803d703d7c1ec60a8b433e233e919160648035101a40b75c39381cd49dde4f72235e16569cce191c0caa08d50caf034509eb0471c35686fdc29b80b442c2a4ca2235a08008c8a03450203908b80a73161d08b6491f044e15dd0c4753100c46827b09e4c4f481b7a4f290516028c044a52c4806a246a3a322c0c90067c06932798887c1c4d84d38e539388825a9151e8b8716cf06a22dd70400468f21a411916064806450348c19940cfa1388815214efc096b420a080e93baa9ce44e7a8d1e4df9276c849598918ab3868082002332819f4096a44230a8f8595827cd399c39984ea2397e4eb6271113b605bad4eca86a2452d0322c0cf815221a3c869046458192019140cfa0e0c8b67820025bad0d448d47464581920198e067c064789d604074349936f686482e4304004547a14e8108c096a428d06dec5b3c9d204e7a16eb43512351d19160648033e034993a1434790d208c8b03240348c19f427110df38b67868fa32380d002ace11ae8b330b591c8f0e4a9197846ba2ccc1f4605ac509e271182b70b0a91b70999c0beca712225f05961392237f9469086aa061710f78320049110a3896521a4717660db505961333842992c2086d20d5c900e4dc3046a446b21084104c203a0ca8067c38af0d1e53880690933388db80bec90184b7a16b582e60b6786458192019140cab4e05073642cb039a937bc235d19148c8f4645819200ca80cb24dd50400446b211a9113e44ce0df08df34355035681bbc06c6088ea6d3846ba59d0225286a246a52322c192c0654032d081a11d9e8e9e47692235908d488b6022708e383122302c187c062e45e98b9386a9a1ab10d540d5a037c01c00897c964c21c486aa06ff044bd1be68d5a036304369480212ea08028a63024e0985c2a845858200c15a80b4416b20b78892a42090400446ba99c94d7826af4447823780e900e970894a1a89381439ba11ae8470071d01c801c648e474894a27d80d448e13470fa322c08a0702611aea6a844fd01d881e8e0f4f12ed0f539352a3b9913ee99524d348b5f07d923e591d6489f304fb827d81e5c8ef753478f1f9342227cc13ee09f61324a99550b600f97475b23bed1e4484500e01023594b6896500ca90401437c237cd0d540d5a06a9a67a83ee01d712ce8112943512352919160c96032a01969260c37781b6e05524551a298c0a6405b8453f840c839b298dd4c8407081332a22381c240e72073d83a480e98997a4c281892178c4142223a0e57132a0383c1c940e6a0733059d0225286a246a52322c192c0654032d20688d7d07308b3a265083b601dc02c485eea3154137a225286a246a52322c192c0654032d24b38789a1e600f2c87524228044a522b0235a1aa686ae50d8a1aa81abc06f8037e0378c0bec8c47530f0c46930b213f01c4c0e7a076303d281ea407a14894a59d00d448d4a4645832580ca8065a0d7d0ea78623a31194bf28db746ad037cc0bec8bee45c59aed8407220682064100521b484ba449b010a8206418914c108dde437821aa81ab406f8037e01c000bec8bee4623a31190c6441424be886aa06ff097f91bf686fe46ad0356c1be606dc21b10c474623241f04bf296610bed055252f70aa383122311d4bd8311a0db406fc02a922a8d188e8c4645bb02e3c2dc430381816422e0c488616061790938495a1048571097792f0460744b3486aa06ef25df87ff873488bd24a1872d25db8c0e827dd280c395d2dac27dc1dd689f304fb03a991e4c878a52e1097190ca8865646458324c19ce0d230665896b516ce85be05bf89d382002235908d4889e38170c8a43232192919160c8e064b0331c0ce8069405b3a252c12d485be13a70e664b510fff12d6a2e6d1a568d2f46458324cdfec100112d4896b44a5024b84074100111aea59d4447811201d2e112943512322c0ca808d31cdd252d442b8963839b410051b1406da04b9a15491546842a226f0d53435721aa81abc0de321c50b2e03990100111aea57b421a021ac086c0e12071301c804a60112943512351919160c8e06690336926b411b10c48a559438a01cf81d8c0f520475031582ce8253012b7227dd2b6c95ac0eec94781d4f05f645f7295950d540d5306ef248e8200a36280db40deb025d225cd22f80aa342dd02e38085410111795040152a888db80bec96b5527021028102c940613e609f704fb094f116cc05f805f9017e81d6c8efb479121e6128f08c8a43232322c191c0ce2033a026ed0960274e080091294b3a01a8919160ce2069b094c5092009230b5b0ebf92970726837c25df5264c51e03944100508d8a50244498225c11d604760709039c80e9808e603a7244a52ce80b2e03512352919160c96032a019684a2889f60737a6fa439e4189116a6236e02fb22fb92d6a86fc46fd21aa81aae0dde06ff037381bb4112f0b6082bed18ce16821cd493da2224236e02fb25ad50df886fe43550356c1b640dde036e244a8894a58902ce806a246a32351d0d488d4a4645832380c900c93064b0195019b40d160687034980cd0065a02b701c2126bc1bf10dfc86aa06ad836c81bbc06dc0551a4989223c383d261c18910bec8bee45e582eec0994234103872386917ac0bc702f106c7c31741be11be686aa06ad037781b6e92864962a4b60e6d0400446ba6fa408d488d643c9213e01e6688b7022d07068407427dc13ec17ba039326fa439549139090407321252237790d5406f8037e017d928808b2e039616b58255097392501440840d0454845b046a889c84018597092680beca48e4842a66bc6a9c37cd46dc8d5a06fd831192536109a030603c9d0f44845e05a385868236218910bec8bee4842a1bf11bf48dfb437f21aa81aae0d5a06ad81ae00d9c06d206d5036c80dc80dcf06ed837b81bfc0d6e0361036881b9c06f606bf836b80db8244a522104474223416c1080c0409411dea4624629018f017948b732d7d0401431222d4c0c5c8b5205eba319c0bc00b8b05c70171836a8040c449f8212837c00b1a04d7815c013bc901e11ae88e3423c01cc922342a8d21ca114402e30542920301cd9165c072c48810a6202f09f5482362189146dc05f645f725ad50df88dfa46fda1bf90d540d5706ad0356c0d7006ce06d501b901b9e0dde06f7037f81adc06c206d1037381b5c06dc0477a4060204a16c1031722f5d26e60634063382e2c171c05c60b7702a7915468a670c0e824fc481c0a4e4e2681221205c11b10a200917026c02c68138e05700b438afb8312218b018a423ef51ff07368200a24d8126e4492165c236e0c0e817d917dc8bd30b5aa1bf10dfc86aa06ad837780db805b845b985528200a11b116a617ba039428f0d0a441440459708db80bec8bee45eb02f4c2d6a86fc46fd21bf90d540d5706ad81ae00d9c0dde06ff035b81b440dce06ed01b7011de96c110da016e12030235c02d002dcc0b7404d8057fa1549138e0416115d23ae04bb01cd908d88b2e11b7017d917960bd60b5aa1bf10d5406b806ef037f811de901811ae03bf91dfe89461325046c4312225ec45f2a39f039b22cb82224236e02fb218f02d6aa385037e243d8477c10010c488dfe438021aa81ab406f8037e01bc00bec8bee45e5831cc17ac0bd302dc22dc816cea104431002dfc092c0f1243e4220390884265a46d40736459708d7046dc05f64b5aa1bf11bf48dfb43550355c1ab406ce06ef036880da80dae026c05b04149c8a135169a1048833049c121a271520b7c2d9e17ac05f6437c237cd0d540d5a06ef08bd91bf60b675199a8bc80b7c1bb60f910616062321bf11bf48dfb43550355c1ab40d8703690373c1bbc0704037b037cc460a112f05f724a545e542cb8b24c37f90e0086aa06ad01be00de0105b17dd0400446ba21a8086c25fe0d448d47464581920198e0d26117ca25a90e1c84a416cf06f846f9a1aa81ab40d7a06c381b481b9e0dde06ff01c101bf622f207d122d381654061a04630427528988c7b44cd1c4d86c38373c0e088c16080088d7434f21a8519160c960645032bc195c08e3446b211a9113444ce198e8ccb46458324c1a4606a0061da18385b3c2d38118c513216b48c3b42d08183063dc100112d6896a424b01290128e8b2e191e0cca069322c98312237f845e222e00c5d0b2e2121046c431221ae01b0e0d8f06cd037f80e0808ef425e018b917ac166004cfa12b9122c05c818f70bd610d9a1aa80df005f6480d2377d0de08d5706ad0366c1b2404bc459504004200a24a8092c09ca4407211581074103242ba2d9e17ac133a42d22d9e44cca26f11010100111aea29142030236c452622aa1114a322c19d40d2303510354816cea1c604b522e18129605c10252030ed1a7e86480677889c918e485a41d0f229c46458331c0d3c096a461da1879170c0c6f02ff02d9d0c508d2643240d4786750348c16cea1c604b52252c09480a1e431c0b5a868f285383484396913ac8a0816b4a288061da31b80c5092430b2986a2834f234fd191606480dcd233bc91fc235d1a3c8d22464583258195e0678091f88e3846ba242c0a1c163716b50bc618d521d150e30383d0e0c18a1143c05040a3905b205b301c801d2e05b010b8084ec12d6892b4355220307350100111aea254444782248100e21e5469f21a81191c0c930330834481996096b4d7a0aee82002235d4458880b0403011b843ca869e469f234fd0d408c8b06470192019260cea03430348c0d4406610689033bc0d200ccb04b5a25a935e80b5a45b3a252c094804985117218e0168c051c48a3026dc577418a1143c593e43ea222446458331c0d3c096a461da2e190e7c32280d0c06a2110f01879440a6ee208008d3e469fa1a81191c06480649834480d200ccb05ad225ad12d4a20e0407212990e8c1001104c041402bb215e115bc85fe207d092e10a80b67861da30690e7c1dc02f748cc746652332d19160648064981a880d2006a0061da18790bfc866a08008a4f052903d8c080821e5469f21a81191c0c930330834481996096b424c22ffc575c30ed0c3c85fe05ff887600930096b4663a332919160648035101a410cd419810cc28c8b064701a881a3e866a201a86d2439e93ae0d3d0c3b430f217f816ce8d2346932322c0c900d1e43370ccb50df2324c0bfc06a00c3d096a50b4a2e18dca4331d19968c8b064981a880d400628460d0c3b8381112f856b8b5e880d112f86c783668bb24354d0d5c86aa06af01be01bc6101a17dd217004b5a25a9092c21984645834780d3c1c79061da187916ce85fe0693219201a8e062846370b5a820023ffc1914067e068381a281a340d2306998203916ce8846021081080128e05f805f902fcc18961c7942f402c381a7c8d3f46470192019e60d12034802bad42ec0aa6052f240bc7c74235d16bc8b5a507d215a811b4169a198e8ccb46458324c1a4606a00e3c8b6790a98400820021950198e1bde50a0011a911ac896b45b3a1084104c06944407232583254331d19968c8b064983228195e065635f5096b44b521258094c203a0b842a3a191606480691833281a7e0b67509f096a8e6e8690834f21a8519160c960645032bd08a41a7837bc8b86187717b116b51bf21a3d212e4645819500d3c1c7905b3a34990d288648064b213087ff9843865901928d7d43228195e0d230d7d22d9d195c9c79464b06a1868d2346d19160c8e032a019180cb06bea42088c8b0645032bc1a461afa45b3a195939a05c964226235e089c235a195c6bea195e107e03510354818e418a208d88b53055f2158111fe2cfe1d760e7622c50a1b0c510e5244d3072887ff991d86dd236f90d540d5b037c01c04b0a4288831745ee037ca1dfa0d3c8d3e4645832380d0c0ca3068907244114c2bba08028b530213029f80b30154a080289aa05058838909240927076b81db80ee41f4409891fea0ffc81cc80802a0a5105d214a814ac0e7f07b30204c3e48a0b9021f07f0c418286aa06ff0403439388df246f9a355c1ab40d6e0370037681ac60db710138154110cc88af3f990b5306df81bb00df00abe4e4e2321c59fc392d05bc1b413e84368a415a1c9c4322014900a4c0e6b0ed89ddf831222fd817f41392080286f846f921aa81aae0d5306cb0712020641005102c081704078819913c40a470292028ec13ec1c9c491a81be11be48df343550355c1ab406b806bd036e81bbc06e006ed037981b6e2089421f1e1282362189116a608ef42aa02af941028c53167f0401501181541244c0857042501090091885a1039b2190016b48d1e43482322c0c900c8a0657832ac1c9c0e5a072b8383c1c940e63039826be839348148393886440293039ac201a8dfe438021c050d540d5a06ad81b681b7e06ec037901bc01b7c20230ed88a9e8236218910df08df246f9a1be90d540d5706ad0356c0d7006ce0369036e81bbc0dfe06b7036880dc00dda06f3036dc1bac0daf101822fd817f40c530272280c9087c047e158d0b53059f9d358200a40344032a02302a8221280aa80560421f2017831222d4c0ac0a01a157d062445a9829fc0b708554049d81581157c85bc421f20038527274fce9ac10050c488b53051f022bc401684260215015500aa48abe5001a0028200a1541153c884b1001274d50c488b5306330b3f85a98139909c8893b026c216e113be9c72061b0598831222d4c0bb80bba062d018a837608df246ab836580dc00dda04c522af9087c2cfe15c40e670200a7d4510f6043e039907eed0a540a5607b30205c3f861fda436d273e46dbc1541153c9fcb4355037f8201a1c9c46f9237cd1aae0d5a06d101b801ac67f221264139a1ac406d006df82199157c8932057b02bdc2734149009f41c9c46f9a35681ac60db7043305508fc7a291c0a480a3b0e4e21be11be48df343550355c1ab40d53035c035e81bbc06f406ff037981c0e0db70e55873d01cd606244317216e11c96040142362103111de8401431222f4c14fe05504425010901096048c431d0b93834301a280adc161a1cd604014236218913ee086f846f9237cd0d540d5706ad0354c0d7006ce06dd037f80e080da203700381c1b6e100d0e55818b91c96040c4477a79d5144c1d2842441e7b8200a11b139388bea4293040351bfc87004380a1aa81ab40d5b036501b400db40dbf035601bc01b7c0554055f27d49112608960e672139112760af602dc2171854f474a0f08c11b10c489f47459b03a3c1ebc0faa0e4ca19100a487a7e3e481f30474d1f3e8365236590d540d5706ff037c8e7ac7cd10d540dbf037c015813938900d4380a15511ab636fa1b740dfe080681550bbf410053e021f1e4292072710df08df243550355c1aa60d960e2a840c8200a29581ecc1cd44bbf25bfc6dfc10053e26098b449d010311aa686ac4355035681b7e06de3c250401431221b291b2c8d9743550355c1ab40d5306ff037c81b46040c4e4e211581274100d45fb04e68200a205c3df21ef20f78a748c201a90a53ceb062445fb02fdc0bf80bfa062b87bb50a481c9c48b0177e8355036e82aa47b6439388a3f029307b710d540d8f0f59013913dc41eda13150d9643662355c1abc0db603711eb9836807aec27247b444bd437c91be68d5706ad036880dc00db70f5c84e48200a2d4c17d484cc0f590139111561eb74f5307aed0d540d7a06dd0376c3c2c1e1245a781b8109188d570425036d82a841b681b7e1e75457b8ac6823627ab011de9e754b7986b883682368d0d540d5a06dd01b84f09411b111560af70477a2b192f181ae216540a7e0231079d50b18960f0db5044c11ad07320f3921498147c1c9c4dd681be11be48df343550355c1ab406b80367036e81bfc070406d101b801c0e0db703982100508d8862445310784910f6043e0206223bd3cea84880395272ac0c5c9d35457b82bd8386884e445e997c68200a45f1084c2a7a08029e08078da29883c781c9c4dd681be11be48df3437d21aa81aae0d5a06ad81ae01b1e06e406ef037f81adc06c206cb037380d8c0db706d7829393c7a1e4f443d8792d08188570459516f683122726939c40b3a0c5d046c4312221ec087c08ae0477a28981446062e44bd02ce809888afe430404a0888e914e8200a11b116a60a3f0321040351bfc8dff438021c050e0486aa06ab835681ab60d5e036501b681b7e06f806bd81bb80d5806f006df035d817d49e1145950784910f6043e0206223bd3c2c0550442501090e67c100516a6085302141ccf82aa05608200a45f1153c842602e3010310b70887b024f098b8200a76c40e608a620efaa40351bfc8dff43550355c0db406f806d9845f1153c8bea4213017182f48150a080286244e4e26eb40df08df246f9a1aa81aae0d5a06ff0381c1b6e1cab08be22a790c5c84260e71221ec206422e819164a6608028b53051f8321c201a8dfe46ffa1c010e0286aa06ab835681ab606b6036501b400db40dbf037601be01bec0da60356036780de00d9306df02fa90aa81d8c443d810f8081888af059f82af914c605b843050171817160b8e027222a8d09b0884a13bf0b530e94075e1147e0c870806a37f91bfe87004380a1c090d540d5706ad0356c1abc06b6036501b401b7e0dd3037601be01bec0da60356036780de00d9306df035d80b308bea42aa07621167e843e04c52262d12f4893b20370401423622af90ac28a630299010f80b70860a0206223bd115e0b8b05c70139108c4711a0802846c45a987271375a06f846f9237cd0df486aa06ab835681ab606b0035c01b381b7406e406e7837781bfc0d6e035e036581b4406e006ed0381c1b6e0dd606d782b7c0b308a4e4e9ea2a4815340a630299016e108189d3f0ea28751811de89170b7701228163685c810ad043e090306244457a10f813169ce20271164a8e96022bce9a410053a7417010aa104014e9aa74b03a688416115f0554157d046c431222d4c3a5808ef459fa144018cc5cce0c48843e059f07388317411b10c488a620e91873c8e4e4100508d88a3f0806a37f91bfe87004380a1c090d540d5706ad0356c1abc06d006df81be01b4c06ac06cf01bc01b7c0d7605f521550157c8560459d82bd815ee087b0477a139909c8840c449d813610b70846104ad02e2c4efc115820641aa81ab40dfe06f984034e4e424ec182616f20df08df2437d21aa81aae0d5b035c037f81c0e0daf0e55829390c5c8a260e71210f8477c5dec39b48d57036403658e0dc19201a7e187a10be203a0c4886d606f9029390c7817d20b241cba08028a53052b05608e141c5b86498ccb85a7848c8200a11b111260896023b03a680e78900d44e3237f90d541b420e644036214818ba0802846c43122282c12641caf46ab81b201b2c098b4262221bc13fe097a42f50254c0be8914a09710d8b06f9012e1171c17d2167449021aa686ac4355035680d941b9706c91c9d86c52362d0d540d5706c78365812f413120bc80ada17dd0ada053101790b7dc2ec80bb42aca11ae85a205a50706888342fcc56f42cac9ff4235d11ac846a444d02418471c11b111de888a3907040144178219d2210103208d88d53035c036681bbc08ef4893816e1144605ea09a105f805f90c3a830305bc8e33239981cd41b51225306f846f9237cd0d540d5706ad01b381b440dfb027221881185e136238b89c353851046c4312228e8144605120477a18b91676426e386a1c584db28cab8e2a05b88db302a3d388415221274262e1bbc86f04355035680df0070008068beb836701b4813be84f0427c09af849d021ec4c5c277c26c422d8471c3d880f642d9e080088d642352209c0844203a16be05b00e1b244a50d448c8b033e1c298e1522b5872fc1be11be486aa06ab81b381bbc0da202dc224ec18265f3a36cc1be71cbf1b7a1915046c435c05d8c08028d5306c783668081884bc2cc10d8f06cd012f04cfc25e84c542268471c100115ae6e3e11ae896a46652332d0c900c930677819580a3888f311ad082e130f1be2080308b7101d0c8b032a08d68e011c04836701b48135e276e134c092b2e4b0cc74665a322c19260c8a065781958df4c1408087411ea11de862e461582d3863dc6f642004347937468c8b1a4709ae1375069e4350a322c192c0c8a0657832b811ac97f708d50ad605378a8f84f7827b83a8414c05474212c4adc2b5cdae414181156139a0800865403300331c11ac896a425a22098de2410010d448d4746a52322c0c900c96032a01980198e0c8f032d0235908d4896a425a220982fee09a609311b651a7f0b5e468f21a41191606480351034fc1876861e460d017f8314444d8557c168814ec2c2a1bbc8de3435503578a7b41891176c0bb717d50d53435621ab90d540d5a06af01be00e000de320311b6615170400468f21a41191606480645033e8dc8c3ffc0c6c17a211ae8caf035110b7836806de51826139a18768c8a4645869e85b3a2e58151e8548429d0296840741e4913de3a8e0802862445eb040950c5c8dde46f1a319c0c6406aa06af01b980d5c1b5408190d2346459b6786c501b40097089c644a9812a00b7084d846f12356c6cfc1005105c0416025c2254c095005b8426c1039868f0b5e867d219200d202d7a36c08b2602c9075c83dd22c9c75546d58397420bcc17c15a87b5c66bc36943ffc198e0d2b05cd896a859307268bb704018200a1058105e2bfe2f66351e1bf68d5a06e38adb8200a1c9924728b270d7621cd9105e054c05b982a4c0c88181d0d8f8442d109604240d99017d90df08df3483321aa81ab40a3b06cd037781b6e5c620c488bd60812a18b91bbc8ddf4378218c8178e06aa06ab835680df80d9b06c90311d09780a3b133704f60e4d0dfe438021aa81ab406f803780406c2fb41ab12d5a40360e608e570727039981cb40e6a0393213d836020b5e428b01460146c11294b3a01a891a948c8b064b019500cb46bea1a3c869046458192019140caf06558100111ae88d6423521138113e5fce17fe12621bbc86f04355035680df807002e6f0b720b71040145710689d0df08df246f9a1aa81aae0d5a06a981ad00d700d8f06cd01b901bbc0dfe0382037381bb406f606fd84474204a100d0913065281cbe9a5a0885a2068082c0e63072b83968080088d742362189135508a360515839380e4c8e0f072501ca1134c0e5242f102f1c0b70862e428906ab108e404780445813410b900c7b42d082d6d3338347a08d888ef487625d5c2b8411b10c48872647270383c1ccc0e4a072f239a80e5084f60d48a11e0349a88770477a43b11ca48a2302b821788178e176b0b710400446ba694934d08c8b0327019501a3c043c44bd812f034f6080e4647a192019640d470471a44a409040b5e4d35965d846ba69bc11c6865a464b0352822520b5e459381cd9308018ff0e55048204598597508d48a3b05938424039b4100111ae8c8a06578203911c698d242410110412f6088b0cf9a12f00a14267e080286244425810902e28899e428905d6025e4100132248c8b0645064404074100508d884780477a288c2e28110b440d0105832260c8a0657819980d4409770894868b9164e0b5e468fa1a41191c064806518198419a60cab0665011a911ac97f72fe307364c20042280e5497c3428101788cac41005244c19fe451f8321c201a85ec05f1037f91bfe87004380a1aa81aae0d5a06ad81b680dcc06ec06f5835a81b3606ac06e501bc01b260a9e4b8a0447422168416023625f0d0bc417aa02dc215c0172410ec4268211c8445c606d186e181d0c200651c32941948451b028bc1c9c0e6333e108d7465785fc8b40c395c1cbe87264707839981cb40e4a072f239a80e50872a44d3039490bc40bc70ccea675c32e48c8b03270347808788b5e4cc401640731411e01136043a0cd7016e1203c8b7a02a502d9d08008d23469321a5119160648064b019501a3c0d4b06a38192808d088d645ada20391164059002d081690116e0e62431423959185c0c6344f982c6917f60c4746e7a1aa837e410051bbc98e94355010580d6c22ba0c488c8f432521920192c0d47034a018a116ce8c6b05bd17898cac1992864583228195e080e4471a110411665a061fec0fee47f987f88cb92322c19e40cff068f02d790b200e624cc4123e84a5080e846ba18911034110b45ada2d2811c68cb243240349816ce8b7a02dc2377d0de093fe46ab8356814760d9b038005cb4b8a410010802862446450348c32200b67440722de8103405b84885a37791bbe86f0421301aa81aae0d5a036d0366c0e000a9e431722f680a245c5208028478044d811e9196c8c8b06918641916ce841605bd022b90b7097000d6d0e5f42b50e5e8ca20e5e8be581d4113d43baa08028e57072fa1c991c9c0e0f0733039681cc60e4a073501ca10e54987c0c54220e8221684160c7f8646432408502044d811e9196c8cb7432e2322c191c0648066f01a8819540cee0339044a4c5843ffc32208c8b0663834ac2e4a0b9b12d7092b072921788178e19060c882322c19e40cff247d08d7464b832bc1a4608e345b3a110411660a7702530847823c01408113618e9023d216e1275e32da08008fff0c63a24ac1ca485e205e38634908f0089b0c74816e116f40b674691a322c0ca80cc70695811a11736042112d5046c4312237791bbe86f046f121aa81aae0d5a06ad81b980dd80e0a06b981c001b9610ec4477a18b90ae08a2305a702f588b1c235d0878864e464f2322c191c0caf03510347c11c6912929f30fff0c6198458691a322c695c331d0cc88cca4665a322c191c064806498199819bc06a2064f0334c19c60cef032b025dc2252189242810226c0a38846844dd227384d7432a9191c338e0800880e46452323d0c948c8b0324032580c9c0cc7033b033c819fe0d1e06a381a5022520b5e42c803989247c98902e8b043c4280897e8312224ac16ce8e52421e22de80bc40bc70281016e116b6851c46efa1bc10a140d5706ad038280e00172d22d30401440d024b8113c110b442581090084c18464663a199119948ccb4645832380c900c9306578348c0d440cd303480195822520b5e4234216401cc48b6745bd0613c20400e5242f1016e11bbc8ddf49ff21aa81aae0a3b036d0366c153c8bda09a108d7443b010e81ca488e342f1011680b70981e1cad0fff0b92825ad275a8c8b06958b9b8200a189113ec0c0f0623a1bf10d540d9a06ef037f8204a182f0885a212c08481714482d182c8200a20b8082c60ae0a2418ba16a609f606078311d1bf48d5706d1037381bb404e6484502bfd0a0c168213e64ffa13ee1112223b14400731810011cae0e5f4393239381c1e0e5a0725039790e6c856a059382d7913de0d1e468fa1a4119160c8e032403228195e0ca3067981a00195608d6423525fdc2ff484102b0908d7422a223c891f4100111ae889e044d820391166238e080088d7440721151084208f30479025fcbdb449783e14384d164e391e08d884bc0bec8267d099c888b44878254c12dc047202dc229390bc0284e0c4885120511818b9111605e00bab099e850f8288cbe4c37781bfc4096139684e6427c04d8827a013d8751c23bd09b008ab09c904d846198c7b827609ca823622d4c09780bca44cfa2dc811168aff423905a0820022488bd8427b809ec1d720930259a08a8235a082c10320c900d2616cf13ae1a3d040042480259875d42af90ac08b3b10fd0dfe438021aa81ab406da037817808bcb8403417dc86f846f9237cd0d540d5706ad0354c1b7406e006db978d86ff21c010e0286aa06ad0356c0db40dbf0356036f80aa85c1a0d5436fe17ac05ea0317216e12c261c020df08df34355035681bbc0db702dc214f854f45be82b041aa86a9c212820642f580a2405f4452721be91ab636be0aa8158a0802882f029a010310b7085ea2e29084b0212099b8bb5101b8bab862e8312217840be88bd6244906aa06ef113f825e04ce851188ef836d21aa81bbc0dfe0806913f8314216905adc2efc55b430c8317417d1178e18ba169c452612a616e21aa686ac435721aa81ab40d5e037c01c001bc6100d252f0fff03a823aa9175c1d6a0d541b4a191632be2e4a2d9e0bbc050412ff0efb4b991731877322c9c74f43ead164e1d621ece8b270ea90401441b020dc27341891188e8c464605905e826c04e48b780f078787a5a79128c1e622e46189217ac18ba0c488c4746232181082f41678477c3e4d16461d6212d68b7f12cd0c73063b8b1686a3912984fb812e920f892511b1d08a308f505e202dc22de85b3c2a8d153c97144533101b8200a109010961342080297064531814c814c40a9302dc2103115be0c2e0425058c8200a2a790ac08a7e0415840c853f16fe83550dde8852100d82062155010f61582158c8bee43702355c6f94103114fc2a7a240e1a4221481bf20d541b6a191606a222530efb44958f228236224381226293a22522d7a0802846c431222d4c18a40bd3063b831cc0c7805b84b6b05af82da888ef42d0013610af8846102b8240ac58d42dcc16ee59ae0802846c45a985af811de85a002be22bfd0ae088ae423102c6914fc0428056d8123117dc852202dd09c78312218181814404e08d896b9057fa23ec11ec293a08d8847c02400a4e830089bb83122311d188c90854605031cc0de0862e46ad07008729a268c7294189118ee0c731635046c42bf249d02be41bf10dfc86aa06ad8354c1bbc5a0a0bf00bf202fd03c3d0f308f224783a285813c6050104e9a26ed19ce8c8b19c508d74647a192019640d470471a18a10a04050c2ce9046c4457211c811f608f6214f0d8e229d08d746578197829e2238e179485ba09750d8a037e0599d097490da462321720808c3229191e8c8b0324019d81a8e587a12ac0c2f13b705ba09430b5305f7216f114cc2b6e1bd606f8037e017d1188e8606179511321be7040144cfa213c26741ad01b34088b133f0cc743322322c191c0cde0671826b84ddc1471191619da101c8c8b19150a060a390c474623230280c2c18ba18d418ba1bfc87004355035680df806f025370c474623242410c0c0dfe42dc21aa80b900d8a21b50ce2069b018044df418a12156347a137c8ce24671a322c191c06a20677161e84a302858b13c17d117a605b84303014d02de41404125609664663a3329191606480351033bc225214721ffe1619077d22eac777c3ffc0bac0baf1ee504aa04ab112b88068bee86ad06f083b0a1860769c4eb06fdc1aa86e7c235d19140c970653032bc0cbc066c06838348c1a540d3a0351035482baa8d1f4647032dc19a60680069b81a982bce08e34503811e92bda062842d20286c179e0c724569217085b3c177809808ab64631a137015d4301a08008b4a050d053c52bb4062842820177809808ab6420a0203908444bb6179e0c724569226590b0853e216bc95d10ade216885adc235d16b68b4a02d20238d0c50924302ef056fd19260682055b22b9c15cc047a4631a32ed192c1aa219740d4f091c047a82002235d2b068b5b45a50169011c686284921817782b1c080e44a385691164c085b029c0546d108e8c8e045fa33b809e40a160a39155b4a3c0565d0d0086814341232380c900c93067701a7019740d4f29e90ab64559a1590108e88cb052fa11e90cf486480cb90400424b0130119ac8cd746498325819740d06023d2209c55b4100111ae9543450d0145014540a16050d8238d184c062845ada17782aa40ab64559a1590159415580aada55990804089a040f8118008f48468465ba3238655410011ffe080e4aae02d9d14be85c44679a2e7d191c1a5a129c2d9e2a3685944647068c82002151014b40b674407225382e2410010d02868246832192019260c960331032e81a9e0cd7023d2318d098084dc2a490400446ba53e411c68a0705ada16900c5085de0a880546d191c0cee0346014710b2895234340a1a091a0c86480649832580cc40cba06a78335c08f48c634260226d8104c24be08008ab64559a296815940b674407225384cb4328c196e0cd3034001a9808f484c0455b2318d105404dc114f1502023d232dd0cb88cbb464701920192c0cee034e01aa00a388c6344f50c068467822681136051c4677232380cc20cd3049784c085a50b5b827402e1c613c36280d5c448a23588a070467847a85a5048684af81cb0080088d74a27a26a814940a4b028f01484296a84420443039281ca494ca428c01468225286a246a3a352919160648064b032d8198e0cd2064781968101c88e3424b021d8097c847a44c7810384b341c99287e9457027b04eac2200125d09168426922888b5e437e22f781a3c86aa064581b481bfc07040351045a48dfc39280c4894754320014682252873643512351d1a94872648800322c0c900c96032a03478191e065a0a3c0428c0c48925d0935048b421349144446b211a90df88dfa45f182f78116406aa06ab81ad01af40dfe03820381c290e062e4615831ed0b4216b2080088d742362302818d4859e02d6223bd0b420b4a02462238d088c889a041d080e8200210b0085c203a11ae9457092e82d791a3c8d1f46912322c191c0c960393250fd1ca48caf032f019b00d440cb7069b81a980cf004f6061b84269235806fc4471a1aa8169406d22357062446ef21bc10d540d5a037e01c0020ea50fe1c94512a128c0a1613a5061a0511139c8a1e21ab10d5c8d5a06af01c001bc6100d087f050fd0c801cda0e6c872644f713f08a17a18f80c88100d46ff21c010d540d5a036d01bc00e6c872644f713d0831224fcc0e6c908709ff0426924d4122d037e237e91bf69262439321aa81aae0d5a0358035bc1b0e0d8f036701b481b540dcf06ed81bd01bdc0dfe038201b081b2c0da206e7037681bcc06f60703836b812f41345422104dc918a413730605016e10a7c0c2e083e93938312237790de090724355035680df8070006232311d18564126186e064004f713ef859393ed891081c99279c13c445a5028680b5c8d1e43482348919160648064b019780cd80cf60683834e80d440d52069f819e0090c924a028e211680c508630030f230e9172e1852164e13cc4221022189d5c10052770040c453382a890a6c12ed45a504ead16bc89470216034790d208c8b03240348c19940b6745cb896a841d029f827568aa245a5029980b5c85b8468f22de819160d2316cf0d5a1be70400446ba2c9c16bc8d1e43482322c0c900c8a0653032bc1956080e4471a10b88a5c4524163489df453f095b85938726872501c201cb40e6a27210401423622d4c9bec100508d8862445a98397d0e58097a039324d150884137246290302826e605b8429f030b815448a67020624aa011de8b5205090167816348c6a442902f6882ec16d097d41001080286244317230ac26b88a66030302a8914fc040c440d0203919148c8f4645819201a3c0cb206a384c0822522d6e0802846c42dc214f817a60aa245c9a17d114ce0bca420624aa010a4095a0477a163109b012b9450782bcc0af404e4047b92878200a1891261e8caf432c232c90cb48c8b064701920192c0d1e066d034981a94112905ada16840b480628462f018b91856132402dc214f822928bd3058d22888144c0b93442904648200a16d014cc060605b3a2a8909480bce053f0409c132c840c44ad839590a1409db497ba26bd11540506049f04e68200a189125be040c453382a890a6c053e02dc2181825f4062e4976a235d08d885a105a50238d08f008ef451312f78312231480bc0497e0802862445a9818b90b400c2b057fa31ed08340bda0b7912e6089482d6d1a3c8c8b06838348c970435191a8e8c8e032401a101a4c117415a50401446ba11b10c488b53053f02a8914cc05b8461704aa011de84780471a2d28143412b94291011f025888c520605031a916a40bda058d221485c9c18910c5c8bd305c9a17d10944095a05e52395912f6045a25110401431224ac00c5c8bd305c9a17d110a410441795062445a98314814240b52052722c69118e289e08d88624423102c6909100916048b82d3810ac8a4e431722e380c6817d2188c9286188f0ce713ad0c8e1a8d103b0be910850bed0b53053301818188e86fc46fd21aa81aae06e406e7037680ae005a00af91284090d04a0130f0606061785b8865f232fd191c0c930667019b812ec132208d88a6602f1018180b78857c42bf212781276047e115d046c45a9812202d441be11be686aa06ad037f81bf642420d708d764355035780df80702214d0ada089f923682a922a8d14cc453217ae17d2164e3aae134409a704d5026ac1496051e0290829180e100732039421cb09264356c37f4311d09c88dfa46ab8da288b9a465091dc2f3c18e48996456923068128e29ea172e2d9e11ae8a07028210f586090c6a8503851c852f8ab6839b22c8839844898244e12370e4d057418c70b230e610ada24611232459382c8c7cd43ab916441d720aa48aa34531914c836d21b710d540d5b06ff01bf885342b88912c12383934487c910c18b90c100b3a18d5072645938736861b843f822f4109a48a2245f00df88dfa456982f780d540d570369037f80e080da207318483072fc167863541c991cae0e0f027b0392890341920655c235d1c9c0e660735039681ca68e52472f247bd1694116943512351d1a948c8b032403258196c0cc706478196811c68a0723b308d748dfa1a891a8c8d4746a52322c191c0648064b032d8198e0d1e065f0323c0cb40b5b428b0146023b208e3444311cc8200221dc08f4844c044d823381134072a44072303c128e04e644950966820021219116408b3022d01198101c8e56424b0186013be84a212cd0440090308d74894846551a3c8d1f46912322c191c0c960657819780cd80cb7069b81a980cf011ac0471a22188d5c21dc8cfc28680a3884864282022c808b40628472b22f3c0c3009df4251099685038147108f48a1b044d818a10bbc0c0618c70bb302ed05688894916f8200a11b11126044a044b823981cde8b27059181d391d14917a08be042690df88dfa43550355c1b9e11504533016e1185c053e0b190ada225906dc154706da436e21aa81ab60dfe037f109085e70b67873121640393411e91146203a213486fc4355037f80e080b5b4312216840b480628462f018b9185631ee223a1d4219de14720aa886f843550dba846ba12101696046a4314242ac32a437f81be640621ffe0d2e069f82e7830e4356c6c7437381bb443b221b491270975053e0b71089a220d11301be70c3205e98c7b85050c6382002294856f42ca80aa48401459511388299040c836d236dd0d540d5a06ff037cc897c154921ca0a6708190ab342090a5f86458654822e080e86ad0db784d5872886ad06c685f7240c82fb42ca814c4154a0b70849c08190c7e063f86288200a1268126605b844ab840c8200a4369097484aa049b040c8200a10c810c6103208d8862445a9827ec09fc08e704750247852742cb888043ffc19f40d2e02e70a8f85af816c0314410050818886646a9a1aa86b14234911ac89e608c10ba602e805b88800040c8357240381aa686ac4355035680df80700212106aa037e0c46835506b88471a18a10cb48c961a950401486d210a812ae10911545062445a9908284d584369097485f6424e10db8551a154914fe42461b1406f805f7217d921b484ba42dd02e382dc426ac4b9c317c5dfc2a8d0aa485f645f72171816e616e20d541be20df08df34355035681bbc0dfe06fd907c86a9a1ab10d5c86aa06ad035780df8070006f1907c837e01c001bc6429a0cf88cfa464581920195e0690085a8b5e8471a2d2c3144235d1234091b11c70d070351015990b4818a216bc8aaf481d0d1f864586a28312231cc18ee2c5e144e293a212e18920db486aa1bfd0dde437821aa81ab406fc03801075851302d38246430286354311d188c860620b90c474623230ac185c062e430205b8853305b883122311d188c8c0a0303041143174189118140c6715ff107b0c490de60b790c4746232181882642be90afc8c660b41051c450d08e385338aa288290624837c237cd0d540d5a06ff037ec188e8c464605105e8312237790de086aa06ad01be00df8070002fa2311d188c8c0a20a10624437c237cd0d540d5a06ef037f81bf6412e185618ba185c2e4e185c16e20bc216e218140bc70623a1bf10d540d8f06cd012f04cf43119209e0c730c5d0c47462321810171616e2188e90480319062e8623a311916e40c2a0b710a0f058d231e852741a280d440b0a45a3062885c985b886458d1e82f105b88647068085b909ca844308e383122293909188634063b862e831221784178c404e15ac2b3e168e238e17dc90250bed042a13bf0d1e46458d0785e3062e850b025184cb418910bd40bd602dc21780317414041256130217dc85f642f1017a82dc42e9c174416e20c488bee42fb21788178e05b845e9862e8200a24cc0934400e1abc378e0c4886420643862e8200a12e912e68933024d0254812a605b842062378d1abc1aba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16909 21004 == pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16909 21004 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scIncC 3 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scIncC 3 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 5 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scIncC 6 3 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩, ⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 3 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨(sz.scIncC 10 4 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b50 : f 50 = false) (b61 : f 61 = true) (b72 : f 72 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 99, 100, 123, 144, 152, 193, 206, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b50 b61 b72 b76 b96 b103 b113
