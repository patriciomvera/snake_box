import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866109059) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 79791760605869320014209028) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 120295719821861886777966726) (leaf 9346855575561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46731190509573) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1253401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 48929945329673) (leaf 48932092846101))) (.fork (.fork (leaf 48932092846089) (leaf 84628054252200188107210772)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 34636696870935) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 29139809902597)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005338427527)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 57728185999369) (leaf 89464347826477860678582308)) (.fork (leaf 97318121824421) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (.fork (leaf 33538124898317) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61027123585067)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 64325255864341))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322458773)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65425170161715)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55530505150469)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57730333745161)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 114912455614661)) (.fork (leaf 128107132035271) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518730313922))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 42336231399437) (.fork (leaf 59928551710733) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 114912724033677))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960662733) (leaf 121510062301325)) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967695)))))) (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)) (.fork (leaf 140244250521373594172850320) (.fork (leaf 102158438020456222074355730) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 64327135043605) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134705007206597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)) (.fork (leaf 135804116164807) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 139103053717709)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 122609976598687) (leaf 1843297)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216616)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4227337))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))) (.fork (.fork (.fork (leaf 4325661) (leaf 4210975)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4210987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (leaf 4227385)) (.fork (leaf 4276537) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4309327))) (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4424101) (leaf 4440485))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4440499)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4555191)) (.fork (leaf 4424129) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4538839)) (.fork (leaf 4424157) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4456937) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 9664421904) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 745491) (leaf 1794067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (leaf 1925267))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (leaf 1531995))) (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 13422518344) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (leaf 136353133035596)) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (.fork (leaf 1925235) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38521847846))))) (.fork (.fork (.fork (leaf 38790381618) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39730249820) (leaf 40133034092)))) (.fork (.fork (leaf 40401535092) (leaf 40535769206)) (.fork (leaf 5456447) (.fork (leaf 5538459) (leaf 5620291)))))) (.fork (.fork (.fork (.fork (leaf 46176444995) (leaf 5702319)) (.fork (leaf 5718705) (.fork (leaf 47518786119) (leaf 5800635)))) (.fork (.fork (leaf 48324190793) (leaf 5980881)) (.fork (leaf 6062811) (.fork (leaf 6144741) (leaf 6226671))))) (.fork (.fork (.fork (leaf 51143107153) (leaf 6308601)) (.fork (leaf 6324987) (.fork (leaf 6390531) (leaf 6406917)))) (.fork (.fork (leaf 53156618839) (leaf 6488847)) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b090f44488a6155e0bf906674b0a62da20aaf05fc8333c4c1236f09814c30043d120c890544832841c520e4105a88366c17361f5a9ee4c30042faa16c106ba82a2411f631c9852d87b6a43931e8906f2828a42f520bc906ed82e6c3eb6177b121882d4259930da91c644d3263cb60cfa9264ca7c4113938c98f448225c18c209a105b08cbc4199e16d305e9830cc3da617d30519832cc16e60dab0b758346c12d6083117c4825443ca20a2f19a882df41a7e3f310bbd82e6c1bb60bc905948b404193a0ba50504830a25f130de51244828bc2ff20d5116c488e262d863d898b4687c725b131e8905be834fc7e62177b067d82e6c3cb60ddb065d82f242fb20b2906f48b40479130c6f04d2822c418512489871c8cd4416fa3f09069f482261b5a2cf09f84c7a241baa3f310fbd87e6c561308db0f7d82d4412520e0c9684c5ad41c813509850e830742e92171306b9828cc2e353e099530820025c133c711c784d8266402166a9304c3794153a17e30b6982f4c18661ed30be9828cc2dd60d1b04b58a64466a21ec30b61828bc1bf20aaf19f8c290c12863df18f2e85c0c2e2535f1841882fac146609b294f8c5a242fc60a73070d8f8c42e9136f184008368414c20d809578c83041c8132f184008318413420d809678c5b4c69e31ed31278c36ac193938f186ea824342df61efb05cd87e6c1b360ddb0b6d87dec52e22d710f3b4f5c63da63e1096b8c225c16c20ccf1058834fa52e31e8906f2835b42cea3a711b38c5ea43f520bc89d38c300419120a8906508f38278e30de5046183754121a1efb0fcd87dec150e089711d8879dc104a0a2506b68300c1ae923b186f282d84199e0c25069f496c63de216b504564a6c63d761f9b0b9d486c62f0e09e29f58c36ac3f561ed30419831ac1c360deb19a848ac617620a889e58c32cc13661ed30519831ac1c360beb1e18482c610063f3186ea825b41ae93731860085f6417b21fe9042c8390246631f510bbc85b44155d35318ba4822441b01393199e88379252630c01040882f841c813e31870e85c4a5c630dab0fd587b4c10660c6b070d837ac7863299119a84b0c61b5a0c9c9a18c5f242e9124318bea835d2706316890b7587bac3da60dd3053985dcc59a217490fc8830a267a309b90b4a85ae27ba30be90bec4b74617420d809ae8c7b0c2d86088305418874263a30e430b8948746153a17e305218250c4da31e5d0b89859ac65a317d3068d48b461a860ac29e68c2ed43de92cd18b4487aa4135217489c68c29cc3ce60d730f6985f4c146616eb0b3585c6c66a12b518fe48241266a30a9d0bf187b0c2d86088305418e5463cba08430b894c5462e062d8090a8c2ea4112d3e518f6985b4c10c20d809328c7a9411d20d1504258292c3da617d3063585fcc53220cd89428c7b4c109530518f8e828742e913f918f6982aac1b5627918bd68327277231e6506a185b441a2a084b0f6982b2c185639918bba8363253230a9d0fbe8cb82432308010635825ac3da60a330659830cc106208d106c04f2461bca17d906ec82fe41ab1389184318211251230dd305e54c2461a9a0d749048c898418d53f118f48827d25e230dab1e3087eaa4e230deb041987eaa562317d30bd54cc4610420cd89188c265417c53d1186ba82e6c2ef535118b69830cc3da60a330b75825ac7e813e118b69836025c230c890b5082b6c17360b5a9508c7f8c7a420be306f18228c1ac616929208c5ad42d413811856d8276c17361e5b07238291c434137e184b589f8614660c329df0c316c1a8e3d2099f0c5a742cb625e10f2d82c1c15b925e18ff18366c10b62da105cd8316c1ac6178706a385a4c11460be29970c33f43cb922e185448f38610e20e409670cbd041a860d0b1cb082b0a51c326611870c2b6c13b60b9b0f2d8391c148e3d210fb18378a66c31e89064482a2419e20db105e44958615e20bc89cb0c7b4c2dd529618b4587a2c3da60dd30b75829ac7e81266184f8859b419112a618bd0879841b0122618f69836aa78c31ed30419831ac1bd63f409c30c2bc41911286186e982c2a60c308190ff48fe8615ba2fa1852c839026f430e4b0f61820cc1bd52ba18b9c837a41b9d23a18f8387cf27b430e4116d0c366c10b60b9b062d85e1c1a8e21a19e908378a7d430add04508381c4d4326c106444ea867a420be29550c2a741a160c6b0f2e832f469431ebd063c492863f42096106c04a286153a084b062587b4c1ba60c6b0b998382c3cba0c510441822e27a430de50ff182b4c19a616929c90c5ba4120929219e808341a624316eb0f61484863fd208191e104b8862fb60add1310c316c1a0d3a21860085a7417d217e91e10c390458430add1a10c596c3cb60b069c10c23c42d41282185cd8381a60431ee505e4480863cba3fc18f69831aa5f830b3b05ec4df0617360b3a93e0c5ce43d860e0b19e0c374c3dd523c18f44837941bb609bb05e487b9412f129c18f788322263831ed30b45487063d8616c304418b6026d830e071360c2e6c15b53ac18f2e8290c2d860c790b7587b4c1a1534c185cd8376a49830b190bcc8bd04165d30c186448830611e20bc89fa0cb50415392f41857c8350c18f12741852c82b727683169d0ffe837f415b923418b758350c2d852d418b6187b0c18861f030f2e4a5062f320bd898a0c2e6c1b35214186ad837027c8316890bf1823b43e3926418f4485a741c4a1f570407827bc143e171f064f827f42ffa0add07038341c17360c5b056d85f6c57030c89054482bc42f620bc896c0c310c3cb935818b4485f8c1a260b130ba44c6062d12175f0bf785d225d030de505128257a4d03169d05fe87bf415b93281862685a0c3d853c818bfe827f415b934818f6d8920614b608ba9c40c5a741b36165b05cd8796c16760b070bec85ff415b92b01872082f2410b63d01862d85f6a5a0308010b448247c10be0bdf13004c406100216890b278253c3e9e260186c085d2417a632018be9879ca4403168906e7820bc2e913401840085a242da60a7306c08367c2e91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9d112a887543da60b3305058352c3e560aab0bb585bac3e360d411b9a8350c18860e430661879741bba09dd05ee8cad43e3a3875850e8fed4193a29b50bd64fed62d1217e30ba48594412e60d730419828cc1816171b041c85c4c736b17a50b9c4a6d62d1217e30fe4820a41b9a17930ba685c4c65a20b2a995ac5a242fc632f104d082f4c2fa60d1b0b8987c74143a2d01179ac20a465893735854e82b0c3dba1e5d0b6a85af45baa293519788274c4baa0bd2949acf0d414560dd30b398246c3e3a26358b4485f8c183a0a1d0ba68ef52786b16890bf1836342f1a1775060e828741396174d0419825cc16363bd58ba485c4c3f9209931562832725bab0d2b0595897561ba617d3051587b2c732121d5840082a742da60a730ba582b2c1856092b070d85dd451aa0d8d126ac5af418421734946ac5a24153a17e306218390c19861e5d0b898377413ba1f1d050e85d342e921fa50fe4832742f26089b064d8374c2fa616ab06558373464ab32f10bd6489562fc60831065982acc2d6609b30f698374c2fa60a33053982b2c18560e1b044d823ac17d617751b4a8310c1c86171310ca8c656143a1f1c90cac5a242e921fa519624da566e720a9c934ac5af43cb93a95840089164612a0bc1144a820c41a820d811dfc8a792512b372513024c2566c2a0831046885b4415a20aaf118a87b4c2dd62388918ac2004180216890f44837942da60a7306c085d24128217c91f224d856782a23890b7587b4c2da60a731a624f05610020c01054e8350462ca0e4114f287b4c2dd616c30f618310c3cba0883051782fa42d721ebb0fcd85cec6e4a17d894f2c20042d120a9d0bf185b4c14e60acb06158386c65e20d810bba8b4641842098d0f75827ac1b1a0c1d050e8374c2fa60c430b8985d2411361eab0f2e832743f4a17030bc98248c2f593165840085a243d120de506cd8216c17360c5b056d82cec2fb637250bec82f643ed239a50f6985b4c14e60acb06158cbc41b0217750f3b83084131a0a1d0ba485f246c3139a58b4482a741666088b0b7585b0c3d860d43062182abc3cba0b99044185f7411de0a2f0b28837a43f920829063785d14110937258401834fa4e4b08010b4485f8c18d60a6b0b35879ac12d61ed306e985f4c10660a3306598352c3e560aab0bb585bac3e360a2b0f3987b2c1a36172b061985dd4618a34c519788dbc41a820d81061083634131a0c430721828742e26174d0ba487e943f920c9d196287b0c132617030b6a8ab161b9a17ac9962c2a7419863cc58bc9827742df934c5840085a2411a20ad11a984c316180216890f44837944322083104a0829842da20ad1066782abc2e9217c91ec485b0c16fa26051f22c39042f36085b0fcd8316c1b7617db181088cc2788b0c0106f287c443fea0c0d1bdc8cce417820b811342831ac12d61ed30519832cc2dd60c3304188dbc465e216d10667879dc155e08251e8282df44711268586f282a74680a0b7d14c88333c1a7e0c251302820c419661ed30ba582b2c185617751e8282abc1a860d8d0b5e85cd27a0b0c010bcc82f6416760cbb05cd8796c13760cfb05bc87c843ce926058fa885b44155e179905bc82f64580b37c104dd4d01648b208310fa885b4415a20aaf16fc879dc65e216d31dfcc2f4c3da617d30b758346c5a312df986f28d3e42e2a0a95041285f1446620ccf04dd8298417362d010fad828ec2d7617c91d7482d4269f316890f448ade42dd61ed30b69829cc6de21749066785f2474f12b798f4482a742d862d190f618310c1a361e5d0be98220c17a60a2f1b7883544199e3a798bcc88f0416f20b9b06dd82eec16761f9b062d82f6417b6175b053a8e084179137b986f288ee45d7224591614820c247730de50635825ac3da60a330659830cc106236f10b68888a25d730de5054e8a644199e0bf9055785b441a8608310659826cc3da60a330565830ac17d617751b9cc3634158616bd0f6e8797266730c011e0c89364128216c104a887b0443220a2f1dec879dc70720b7d14c88333c2fb20b3b045d82e6c14b60ddb0f6d8846270730801120c8916410622d290be087b4c1c661ee09decc8f645a522fe9197848f661bca0b7d14c88333c2fb20b3b0b9d822ec19760b9b0fcd8296c3cb609bb0bfd8311c19f60a2d1ecc8325467d124d9860087a241c820d9b0bcd8216c17361f9b062d87d6c15b60a3b059d82fec1b7617db108c879dc53320a2f05a885f241c52092d1ccc8be6416fa29910667834fc2fb209a3068c49166196609b30f69828cc40b30e1b05f58b4625f330c611694826845a021ed30568832cc10613d9985be879d41a7e0b2d06f14e66618c2219094ccc7a241bca0d5105e482ca4553216d11e7488cc2553316890418832cc156609b30f698374c14660a7306358386c2ee60beb0ba48b46416fa2991066785f641bd23c88968cc2a742fc616c30f618310c1c863df0908cc7a241bca3a191b0cc2f242f5238609d0cc7a241bca1fa9071482a2278330de511d889ba43ced241984a08254443220a2f1b788b4a45fd30bd30f6985f4c2dd60d1b19a84cfa64662083106598b7a63da635e98b698cbc24bd31ea1170487c4455d236e90f3b88ec4112d36e986f289ba6144a0d3e9d74c246415712ae99664879dc42a22ce89e74c7b94155d2ce9860087a241bca166d1e34828bc12a20d5112b485ea417920ddb0bed82e6c18b6177b042d8a5a41c8125699c348c5a452d316b512344c5a618021e8907208366c10b60b9b062d82b6c2fb6226992b08322278d30e3919d48225a68d31ff90422491a61baa16749c34c30043d12177b047d82e6c14b60d9b06ed87b6c61820e4099d4c7a241bca21a91094828a42f520b5105e48d3043eb521a984a08daa44d5221c89b54cf7244d530b7d1f948333c6de222a98b6982f4c18661ed30be9828cc2dd60d1b04b58cd427e53080105ac886445a521ed30719832cc3dc217c104184b4a6100216d3070d8360466a217c11af8484a61baa0d6d191487e6c2db61f7b1814859d26453) (ReplayFast.packedGroup 6 0xe230f714ef8e153a2d19056187b743d053de38f9e8b78e3f361f069af1c350c14f20d8d0bde82c842e6921e3917182b6a7dc717e90bec4bb8e1b561f1c9b71c37ac10661fab0f8e4ab8e1a420ca89971cda542d8522e385cd859ea79c70a7106944b38e10da16de9a71c30742e2524e3850e8227271c709430bb2859e261c70c0106ed85f6c17360c5b059d8216c7b052b63854e85c0c5d461ec29eb1c7c0c5cc52d638b75837ac3da60833053987eac42c72cd1064e4f98e72060dda9731c23f43d853663848a8b34464c616c29531c2fc4128932639cb0829ca44c73a03064e4f18e153a0915166882b0c2d861e730f6e85f4c2cd61e5c97d1c5a7474420add0bec8df041c0d33a386d585bac3e3a1f0d05614d68e153a17e305618390c188617130f2e8ba8e13ba17929b51c5f8c3fe60d0b070d87f642e260943063c4b28e128617129a51c2a741b560bab0f698374c18d60bcb0f2e87c0c17e927238bec82f643f323a209991c216c2cb60c5b0f2d8c08a6a47179b0f9687e6c100d292386008345c2d2e0a170f8b82a5c198e0c110bf08390444470d9b1e11c216c2cb60b9b062d8796c2f0e302386a382c1c5f853fc39a78831aa5f87169d0ff18b6847a420b6304b182f8c7b870add16e1c228c2d2535c3840085a24153a3a031bfe8386c12360d1b058d85c6c3da60dd30be9820cc14660b7306e585bac11660b0b05e9859ac18160d73056185d243dba16830f2e87f643d7a36030be08c3f24a87169d0ff187fec1c0e0e47065682b747a4209630bf485a4c2fb208a3045d82f8c68870a5b06234910e1802169d0ff18208c1846092f04f185e1c188e0b9b052d8366c11763d839ee8839025b070b9b062d82cec10b60d070bec8860e1c820c19056e4ba0e1802169d0461834741a2e169705f38245c152e3a210bec8e20416761f3b065d8390417360c5b0f2d8381c1bf60cfb056e83534186a0d749a81c381c15b925039be085f6272070b9b0bc34a40e1bca0bf90bfc8273a7c070d171701c28442dcd360384008234448053a038bf1836ac3f561ed304198386c1bd62af49201c3604698a1f4104fa4c00e153a0c2b063589a543d1937fd840085a24153a17e30f8e83274183a0a1d044685c4c19060ac30b7587bac3da60dd3053982d2c1796089b0ba487bd417ea1fa506ee8230471fb1ed5046685e4a61fb080106c082f4417220c7904fa82f9419820c2899bec2a742efa08fd0f2e831ac2cd61ed30be9836ac2dd60d1b133e8330c67d9267d9c8685f8a74fb0a9d04ef89a745cba2bbd0bbe823f43cba096b0519830cc6f7a08969fdec22741b6a1e8c9bdec200411a2166106c04aef61bca08df12f487eb4112e08d10b6882b44155e0bf90400830042d120de5054e834fc184a331d118a87b4c1c660b730b798282c1116084b06a587cac155616eb118e82b0c3dba343d068d82c6c2e3617d30419828cc17a60c0b06b983604107217491a62825041c8217411cee828bc174a0b389a1ec5f8c507a310c9c1ec5dd43d19283d860085f8c1506099305c987c74193a0a2f1cee8390412820c1116808edb455ba08ee9ceec37941b36179b05cd87e6c2d760dbb0f5c82c542ef12add840085a2452ba1fc9044885b541b0216e905e987f4c2fa608330f3985cac4c6a08c5068a822142cca0c6f11988268c13760b9b18764a57610020c29050482d043dc12e5d840085a24153a17e306d582eac3f561ed306e9820cc2da60a730565830ac18d60e1b0bb9837ac2eea0ac30f6e879742d7a1e8d044b83074143a08d11a6285c4c2e920d81174ec2e4c16820c28934ec3794153a0d43062182abc17f23d8906d587b4c18d61e5d069f823f4184a08df044b8234415a22315198ec5f844c09231d8f508f1127a3b0d8d06da832726a3b0a9d0565830ac18d617750f2e85af41b192e1d86d587eac3da6083306f58a0b2643b17e30f8e828743e1a0bf506e582f2c3f961ed306e9820cc14e60e1b0fb582a6c57db21950b894cfb6153a08fd0f2e831ac3da60dcb064e8a7b6176a31ed8f8e87c343de93eed8b4485f8c14e60e1b0b8987c74143a1f0d0ba487bd410521fcb0bc9820cc153530ed86f285aec2f0e23110f5c4ddb6157a0b5293b6c2f9418513b6d86f282e6419ca0bd91602835e25adb08010b4482a742fc60a730615831ac1c362bad056187bac1ba6177305a582f2c421a17130f8e832742fea0a1d05da837742e921fa5061483334775b0cc10f6a4aeb6153a17e30f6e8320c3cba17130b5e830742f1929ad8bf18c63411be2f2d0418832cc15661eb304d987b4c1ba608330519831ac1c360bcb0fd582fac4a1a3bcd14164bcb62d120de50bf18a5345b9a3bcd17e682b0c3d42248d13ba82fe42ff20a6b0b3582abc145e0dd30be982a0c2d220d390585879cc1a3617130ba487d942cf1282d8565830ac18d617751b4a4bf362dd61ed3063589dd2779b0de506a182abc17f21ea112464b73610021689054e85f8c1b560bab0bd587eac3da60dd30be9820cc2da60a730565830ac18d60e1b044d823ac1bd617751b4a8350418860e430661836042dfa1713061082774131a0a1d0ba4820a42f25294d840085a24153a17e3150682a443d220dab05d585eac3da60dd30be985b4c14e60cf306158386c113608eb06c085d243f820c21050e832a4131a178d05f28354c2dea0c431e6285c4a631b0801054e85df411fa1e5d0635825ac3da60a330659830cc10620d4116e8492362fc609b51a7a8277c541a0831065982acc13661ed306e9828cc18d60e1b05e582fac4a1b3e0d1c86c2b0c521b0c831886c5c4c421b0c1d0f8e4f836153a0c430661879741bba17f49506c5a243d222df506218330c501a240d8f69829cc60a1280d86e587c74401b1689054e828743e1a17490f3985f4c2cd61e5d06ee87bd25beb16890bf187c74183a0a1d0ba4829cc1ae61ed3051985bac2e362af585618cbd619061712917ac346c79eb17d305e98cbc269eb0de5067a89dd412d62725051982094186632f10f3b49dd61002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e73068d830cc59a22a87050b87c5c1bce169715c382b0c3d061e93064e8c4ac3d5a1f9905b18832c17b23d2113c3c2cec17360e4695c3c5f8c3f060e430b8987a4c48661f990bcc89c8c5f463a210b9d8260c3f360a350b5188e82550f37bd18c64ca1e17b22c0504bc4f21e6c0e3efb0b978350c54763b0714c88dc1c142d3f07847e85df43cb937078b688c634600d3b078535859ac1ba617d3058587d2c1456080b0f6587f642eea0a170b688c6345fc5360786578350c54762c07046782bf44ff629909603c2d643e2e16d118c68f92c600f37fb0f698ffee1c36215314164dfee2dd63d4a93fdc29ac2cd60dd30be982c2c3e960a2b040587b2c3fb2177517f185b443e2d3efb9e458abcc48763cfb0f678abee2d2e32fb94c88df846de13cfb907d8213c5322096b0519830cc6de217e6907dc350c5476297b0f6987fcc1a16174b0565830ac18d61fd90bba8a64475e62fe294bdc2004153a0cb306a587cac15560dab067585bac15861edd0f4187a4c3e3a0c9d040e828743d5a3dbb0b68820c41a82373504b58f92c14660c331b784f6ee10020c010b4487a241bce29910535859ac12d60dd30be9828cc16161f4b0515879cc10161ecb061985d243fb217750be48bf8c179209d106c0825044a760b9b0bbd85e1c66460e410b5a8c32a4a770c010ff18366c3ff60e47072085a4c2d6a0df104b185ab254770a9d0ff28b34414e6167311ed825ca48770a9d05ac8b6ac43b60ba90ff28b3442fce0a730b39825cc1a8623db8f698374c106616eb05858302c78c61fd91a504876e6db609af0b6885a5a6db70801060085a243d120a9d198d836ac17561fab0f698374c106616d3053987fcc18d60e1b0bb9837ac3fb2279b06a185b441ba209d1056185d241b021edd0be4825043cba2aa105e4822f42cca1e65040b87d8c17e20a6d16d08fdac1c8217e9042c85f641a8a22e3059d49e6e100216890f4483794153a17e30bf38234415a234c506c085d2465e20b4104a085f24136e0bc90bb685ea470d23f1b045e879743dba0ac3072185c4c3f4a0c289f8dc30047ed617e905ea8e20456372d090f3a4cc6e10020c010b4487a246cd608d1056885b4414da31eb0f6985b4c14e60d810ba4825042f920bc91bf58fdac2fd20bd50bec8e20419760e410f2d85ad441d537eb86008379416c620cb16d0821541c8232f1052c87ad4136e29eb84788b84263d70c010bb5833ac2dd6356b05618310c2dfa16dd1fb582d8c41962da11e908391c17360b3b15a5483ae19f61e749fb5c30042d3a0add17d18381c17360b3b0bbd82f64154230ca9ab5c2a742d3a1fe30f6e85bf43d0608bd0f498d8aa6cd70a9d0bf38350c7f561ed30bb5833ac2dd60ac30f6e8e1ae2dfa1e83045e881ae3d26312a9fd5c386c193a17e30f5687c74183a171311d5c7a4c4596312a96d5cf92c595616eb0f69829cc3fe60d0b0ba582b2c18560e1b166887f642eea215317f185f9a59570a9d141585a5c2fce0d4305618b874505a1edd0f698797419d608bd0f5e87a0c3d26312b0ff28b3443cf228610b394c4ae2d3a1fe3064e87ab46c57382b056e8e8ae2fd217d9059d822ec17360a5b07238311c65e5382b976587f8a50570a9d0bf182ea47a961ed3070d8a0b41a860e430621826bc2e261e5d0f4985b742d3a1fe3053688b2c15ba2ecb87038341c17360c5b0bc38351c65e522cb855a82d8c41963d21072382e6c2ef630cb86ea879d241970c0106f18b684188e0a5b045d8ad2e2fb20bd905f48be827a970b3306598282c1a961f2b0555836ac3e362cb29f25c20042d1217e30635829ac2cd6096b0f698374c2fa60a330599832cc1b56176b0f8d82c2c3e960a2b0f398202c3d960d1b06198b3443fb2177517f185f9c10620d410b288360410520c210f8e83634183a0c43196285c4a79170a9d047e85df43cba0c6b0535859ac12d61ed306e985f4c14660dab067585bac14561e730f65830cc59a2177517058c6347a3a0d430bf34b82e2d121e8906f287f8c6f7a16970bf38350c1ba20ac31fde85d243d06081d0be487a4c17920c9d0f5682eb42dce0af10bd48322415b609db05cd8796c18760e47052382aa47a4216930fa98378a75e716d106f34abce59e608ae9979cf48445e7169304b18378a59e733730535859ac1ba617d3058587d2c1456080b0f6587f642eea3d7317f14cdce2dbe2bb31eb9c5b441a2d2d738b4e8376c2fb630e305cd8316c16760d070bec82f642fd227409d39c328c2d252a7385cd85e645f81227385f18f1ce2d460adc9639c2d8c1bc5347386a185b0c2dd61ed30ff98342c2e960acb061587f642eea2fe295d9c379416fa299105a78309473660ba9068b4e6ce77a625330f6982ccc19660a0b06a587cac15560dab0f8d8b2cc1a2d3cb39f7182b7259670801054e85f8c45a6083106a08dcd41a860e4306218330c2e261e5d0f8e88bd41bba0bdd04ee8e1d24a670a9d0bf18386c505a1f8306a18390c188608af1d19c5c4c3cba32338f4985b74486617990fcc8be8a48670de50ff182f6416760b9b04dd8391c3ef209e50b494ef4e2dd61ed3070d8854c1a2d3dd3854e8ce8c15861ef50621837743cb931d386e98226a43a70cb306e5836ac10621e9116fa8310c1986200c9169c20042d120b3306598352c3e560aab06d585dac3e36083106a0859441052373506218cb1246a727230be882cec17360cda92a9c2e6c14b60e4706238868242a708010b4485f8c2dd61eeb04f5837ac17d61ed306e985f4c10660a330b69829cc15960c2b0b998226c126608eb0fd5826cc2eea08311978835042ca21ee104c4830843e3a0d8d060e8310c57d93693840085a24153a0ba904188350474262113168c87b0c2d860e1b068d88bd418861ed30be98797416661f2b0555836ac165617dd0fee859443f920c9d0ba68ab12422716eb06f587b4c10661fab14f24e84e2d123f41178887a44481a16ea9609c7e942f25341386f68314a48270801054e830a42fea0acd061e8eeb25fc708011af182a724fc7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cff86008b5fc4ace098305ea85fa42fb238810b9d832ec3f361e5b0f7d833ec1a1a1e7504a88b4225aff1f9905b182ad417b21f2d059d885fe17361ffa9f3fc7a243fc61f25045282a94142e32fb0f27891fc4ace1f991943491fe130617e90bec8a6c41571207f854e87b7413ba0ac30bc98c74c3dd52bbf8bf18923c633e0de7068b8a6443efa0cfd0635829ac2cd616970f698374c2fa60b3305b982aac1b560ceb0b7585fac3e3608b30fa5828ac3ce61ecb068d85dd47bbe0e43066185c4c3d26096d0b4487a24632a17490be487e9417921f1d064e85e4c103a0e231c158a0fc12820a51061482b343e4608b10bd64a0fe2d3a253b12cf82e6c2d6a177b0bc3879d413c60bd511efc2d8c15b93ddf840085a243d120de50b4e85f8c15861e8305c987a4c3e3a0c9d040e828743d5a17491c1585f2417921ee5122f8363417a20bc105008967c14a209510bea830a43e62215f05cd8256c2ef60dc10f3a82864156a0adc90afc5a743fc60e470fa385a4c7a42096304698378c2e861f8716cf82b7248bf0801049a85cd417820a010528830a43e62259f04a885f543cea1f7b1ba78b67e3f360a1910a04967e1802253b1e1183902633f26af197d82d3c553e3ffb0f698ea7e6f2e37fa954fc20042d1217e3056882344523e0dab05d587eac3da60dd3041985b4c14e60c6b070d85dcc15d60deb06c085d24698a0ac3174e8ef8a523f08010b4487a2453de1ed30b69829cc15960c2b070d836042e92177504a085f243d9e0bc9063085adc2eda0de50bf185ea470d22def060e8d7bc3d26171296f7cbd3c3d1935ef840e82bc44d42253a94f7c200418020a9d0b4e833ac2dd60ac3058187b743d061e930f8e83274103a1ead1bcb879743d9e08bd1c1582b7417aa246f0f3985f4c17a60d8104a0885bc1736177b0bc3879d466462d0890b7c30043fc60d9b0723839042d263d210b5a8258c3cea0de31a21823ea48df16890f4485d242f920bc90b518d6bc17360e47129d8f48414320be30f9e8b78c3f0d35af860085dec2e0e17870f3a87cf4664616b5050c839024d5f1f8307218310c198632fb040085a243d120de5054e85a742fc60b4f16c7879743d9e16dd04ee8d73c2e260e1b068d85c6c3da617d30519836ac6ff60bd306b982b442d1a08d10ba4822741b0217c90f568250465e20bc90b5b87b941baa17a91c34879d45c9e0add07038a93c17360a65056982dec18a935cf8b4487a4c729e1ed305398d33c17561fab06e9820cc11361eb3166782b44582617489667cb734106134cf8b4e832743d5a374f1c1582b74156a30ca97a7c24d46195374f8b4e87f8c2ef608fb05cd8296c1c0e0e4706238c53c15b9394f86d58f6246ff5314f8b498f4843cc60de29727c30042d3a1eb50b3e8f682549f0c0106f287f8c1c0e0907068382c1c17361f9b062d8796c2ef60dbb06a38596c3cea169307208279415421f7896c7c5f8c18d6166b0f6985f4c16660cb306d585dac3e360d1b0b898f624100216890418835045e6a16509247c30042fc608c3068e82d6473ce38b71bfb859ac2fa60d1b1bcb87e0c1c860cc30b898859c3d2624330fcc85e644ace272304c182cec2e761f3b05cd87e6c18b60d9b057d87bec1bf60e41047a82d3412a20e3504864dfde18020a9d158b85b7c58ee1e5d045e8959c130617e905ea85f641676173b065d82e6c3f361e5b06cd82d6c15f60d5b0f7d87c1c19f608f50f9e8f5dc3da60dab064e87ab43cea16b507208adde12a20dc10416834327aef0801060085a243d1216d305398d47415a208d10ba4836042f92094105e4839042f320df112084b1de10020c010b4487a241bca0a9d0b6e87b744ace0ac30fcc85bac17b21ed3059d85b4c14e60e1b05cd8854c5ac60d9b0568823443d5a174906c085f24128232f105e48390416ee1eb50bd48a7aa716f16890f4483794153a169d0bf18ac5c6f2e3a570f6985b4c14e60acb06158386c2eea3dd70b898307460060b8d0b6e87b7415a22567056185d243f3217c905ec82f24167608bb0f7282e6c14b62d6304dd8391c188e1ead0fbc8f48418fa0de29eebc2a742d3a17e30ff18204c3d2622d70f4e85b746c2e2567053e85d0c17b227870b4948b5e10020c01054e87f8c11861e5d1a8e822f411a2256706c085fa4128217d91c4083904167608bb0bcc82e6c14b6243306c38391c188e1f430ba98f4842d4616e29d2bc2a743fc60dab067585bac15861edd0f41879743d260c9d045e87ab4745625669bcbc5a24153a17e30635829ac2cd6096b0f698374c2fa60a33071982dcc1b56176b067585bac14561e730f65830cc158617750f6e87a0c172616fd0f8e832742d7a0a1d06c685d244e2f08d11a628a572562f17e30fc18390c188636170635859ac3da617d30bb58346c2dfa32330b894d85e2d121e8906f282a742fc61e5d0b6e8959c3f320bd9121982cec3d260b9b0b89826ec1c36171b0fbc87b4c14661ee51bfd835cc17920ad11a184e79e3d120de5054e8345c634e1f8307218310c198621670f2e85a5c2dba25670fcc82f6448660b3b0b9d8299415a60d8305cd87e6c137617470fbc87b94179217ed06518314a4acf169d056e8be8c54e60e0690b3c30042fc60c6b0b3587b4c2fa61f1b068d85c4c3d2624330fcc85e644e462fa31d1082cec2e76098305ea82e6c3f360d9b0f5d87c1c1c821f3d04a88388c1b7216a50bc94c69e2d2e0801054e85f8c424e16eb06f587b4c1066174b0565830ac18d60e1b0fd585dd45ac61ead1e9387a7447561713060e8ac9e171a1e8d049085cd27a4f0a9d0bf187974600608bd060e881ac2e2521278400830042d120a9d0bf182b0c3dba28c70f6987ccc14e60acb06358386c505a17750f2e8c00c117a0c1d050e85c4c2e920bd10f4982e4c62560bc1050082eac4e462fa31d108374c2e760bd51c4085ccc2ee61f9b0720829441ab6095106e087cc4185128c786d585dac19d6386a9fa3c2a7415fa08fd0bbe8797418d6166b04b587b4c2fa60a3306d5833ac2dd6) (ReplayFast.packedGroup 6 0x1f6305cc8339413e20d1506a285a94134a167b0f7b82e6c13460de90638831ec3d095e318f6a827d49c631e910f735d8c6135a2c310f70598c62fc60bf30bf987b4c2fa60e1b04f585b0c3d860e43197a5f0c610021689054e8a5846a225ad11fa085bac3dd609eb0f698374c2fa60a730bb987bcc16960bcb044d85fcc3d5659d10f2e8c6542e921f1d060e92a4419061fa50bc995a441b020a99066c8f82410c217ad120982c8c3f2209e8ace8c5a243e063051054e87c74183a4a913e8887e94b1220a3d0bc95db4660a21688ab68c31acb92246d18f698320c62415ad1840085a24153a210d25488320c3d861f1d0b7587bac13d60deb050e87b4c1ba617d30419829cc3fe60d0b0b8585e2c18560c6b05b58306c1c3617730f798322c16960bcb0ff58226c12660b8b0f558392c2e921fa50bc995a441b027f910bf2909443d3a0c43059a9c9443d321fbd06c29a9449ca209ad120987a4413c14e518f9185eb48ca217b50bfa519462d121f910fe48e482d4a32c31284887c8ae4a30a63047285a643f794251854e879741a460c3d0ffc8218c2fea31ed0f7a87e44111a1fd9040087f0410420a792028c211411c97f91840082a741a2a73910f2e8218c1a461ff9048487b143f82082105225ce46153a1e9d062182cd4932217f50f489a6443f7a0a63046285d143e4609ad04f05a64610420800a4c8c2004119a1f230ba28381414c60c290fde82bd41c420d8cab48c2e442fea08d512095ea4610021ed1157185e32952317e32e4885c4c7e823961070d5f2463da6169aae48c5f8c18d6166b0f6985f4c2dd60d1b3c48cc7442d8558918400833641042709186b083602a12308010b4485f8c183a0a1d0b8985d241b4a08b1068a8e0c418520b9106c085ba4166a1e990482836143f797d118b4487c74143a17490fd285e4c12463e090bd65e446100216890bf182df466fa541114c887df419fa0c6b0b3587b4c2fa60d4b06e587c6c1a367f0107218330c193a17130f8e8ce8c63da200d05fa82304105238fcaa08d7d841c860c4306619bf82b0230c010f44834c41662088904cb580462e260e1b0f6997f86155617acb7f0c2a74e1c20ddd04ee9e6043da60dcb18f656f862d3a0adb0f6d82e6c14b60e07045d82b743f320bd8b6f0c296c3db60c88baf0c2e6417b155e1840082594118a78e0bcf0c5a741676512105cd82d8c6a0551e18b4e8366c2cb62da105cd8796c16760b0705ec99b863cfa0adca370c5e443e717ae18b4e8376c2fb61fdb05cd8316c3cb61787068382d1ccb016ce1840083794168a0dc5052782594f1c30d710622832a41c420998b870c2a743cba16fd063587b4c2ed55f61bdb09db043da61f1d060e828749d8221d2bdb0c7c74193a081d060e828743d5a68a13f809a58490815d618f3a837941a3a16a305f18278c15a60b2d0ff696182d2c35c6128b085a5ae2c355a10b4e545861bca0c253b3082b9c122e09e7044b8a48aecc37a61064785a3c171e6860bd30c5a743fc60897263083374184617670b9b9660482415c6186f285fe417cd4c61b4308299c186e0c8f0fcf9e884185d58618b51830b2d0c30c0106f285a743fc675a104b482da419ee0c0f2e9085f6412c60b3b0b9d822ec17361f9b052d8391c3d760c470b498f48414ca0be30fc982ae2eb430a1728d05568616760cbb05cd8796c1c0e0cfb056e9c6863faa1e74a8d0c2f9c122e0cc737505fa8619465ea18bc382f8add430c010f449e8841662173106eb92a845afe59810f2b52a861bca169d12a182e6c167617870bec85fa415ba382b05699928619460be2a250c2e6c18320b3b0bec5a2862d121683056185bac3da60a73070d85d246ffa1f9116b65dc861c0e382b05cd82b4c2f0e0de2ad90c7f8c1bb61fdb05cd8796c2f0e0b471d3982b8aba430c0106f285a7412d20d6906078323c2d1e0b8f0fc782764184a5121859d8954c117541218b4e87f8c104624430f578278c2f320c47124082f62f44308010b4482a742fc622630f5697f043da616d305398386ced8217130f8e8dff4143a2d6d0ba4820a41722207f06c087974178208bd174157f06153a17e30b7582b0c3dba0c830f2e85c4c117a091b0f8e8374c143a0a2b2cc09b404111a21d30b4b85f9c4ace17e90bec82cec11760b9b052d8391c188e0a170f8b8f48417c608a3189553b06111a35c2bb60c5a2414e60e1b0f8e8dff4143a2d6d0f4885d22e58308010b4482a741b560bab0fd58e80c3da60dd30419830742da60a730615831ac1c36169b0bb9837ac15861edd15d68797411a20ad11a6282af41b02174905a982d044ed94b41840085a24153a17e307218310c1986524106d582eac3f561ed306e9820cc2da60a730679831ac1c360bcb044d837ac3cba17131f0682a44698a1e9115b1836042e92200d05f29c9063f820ca8a920c2a74c8821e5d06ee82774f3021ed306e585bac7ba56441863587b4c7b1221d30f8e5a106119a1ed4a420d9c041c860c43066182c5c153a17e32e80831ac2cd61ed30be98352c1b960dab0f8d8346c2e261f1d18f6832746746200d06ee82fd43f4a0b911c7e5960615ba45819e908b1caf3033eed190e566062d120a9d0bf187c74183a72810f69829cc3fe60d0b070d85d243fb237fd0b8987e9414f2207f0f5e87972e5030a9d0bf18372c2dd63dd30f6e8320c3cba17130f5e8246c16360dd3041982c2c14560c0b368087f64111a0a78bf80c31ac2cd61ed30be985bac1a36267cb380d740418d6166b0f6985f4c1b5616eb068d82b0c162e290d0bf15740653220de6b680cd70c65c54d01867a8f21c17723f471aff85aa43d520da905d487f941c2a2cd10539859cc3ce6097306b987b4c1ba617d30419828cc2dd608b30f45828ac2cd609cb0b8d8a6442eea0d1706f382004153a0a170f8b85b9c2d2e176d1dff8f18c65c61ebd055e82f4414420c4514708205a77ff0a9d0bf187e0c1c860c431d194b7fe53221ece9affc7a243fc63e7f15df82bb42dda1eed04f687d7c3e2e32fb0467838fc14da)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd067e9e78410ae41590b7595e643da60d5704f985a2c183609990431879943f0941598561942a41a860dcb04cc87b4c13e5565986f282a748dd21e930641902643d3a16dd214c9766416fa0ddd04ee833f410ae0c2511119e78490b21ed306e585baca15148598b458306c10c6084506ab95e6415860d430b2b87a84c691579986f287bac1ba60c8b044d85c142f2609570bd287a846e627d998bfc8295abb330c0106f285a74cc621ec314b0833642dd608570f698309410060c1b11118e0ac6e9e0863056e821143d420ab505b18355cd3521e7505cd820d43ff60e410bf885ab285330a9d05ee828f41c7a1ec30f758374c2e661ef305e58226c2fea179306d285e94f4320ae8a04cc2a74b4321ed30ff98342c2d160c6b05b58306c3cba0c43290c82b0c3dd609eb06e985f4c2e661ef305a582f2c3fd6089b049987b542fea1ef50f5085c34111a45e90fde8298c170a0be50bc987c8c8c3256198b70826442dd1461984749e86616c20850ad0cc352c1b9616eb0f6a942a2a4330de50b4e822f418860ac30b7587bac13d61ed306e985f4c3fe60d0b0b4582dac18360b4b05e5824cc2fe61ed50bfa87bd43d42170d0446917a419b21fbd0b708215c2f460a6304c8830941006512105c28799414ae382b14818f2ca8bd30de5054e82df4157a1f7d042285b8410ae0d5704c8830943ec61fd92890829e4c6921656a374c3794153a17e3254885c4c16fa0e1b048d8346c3da60dd30be985bcc11160dcb0b7585fac3d16166b14c88f74c3d4208570b4187c0c184a16e9052b879742e4622230bfc82af42e0a084504ab9b8a41aad7369840082a74193a1ead34c482df4f22208690634829a42cd21e690be385e5c3fee0a0f0f8782a3c131e0d010f8082e7410ba65a9161882eb4e4d216c50b7e85dac3da60e1b36d45c9a63e3a0c1d050e9d1a43da6176b0b7e931a616c21ee6ba34c5a242fc60a730b4585e2c18360e1b0ba48218c2e260c830fd29eea41ba60c4b0f758345415860c0906a190142f7531689064582d2c17961feb044d87b542f2617f515a887c8adb531f6b04758374c2fa674a8b2d4c32dc1bca178f05129eaa2d35308c3068e85dec13f60d4d04ba506a63fc60d9b042d82e6c18b6178706a385a4c7a4264a0bd54c888c81520afd0fa685eb4155616ab0f5587b4c1ba617d3070d9d2a616960bcb04f587b54f15317e30f8e830742e260c832854cc7b4158560a9987082222815316890bf185ddcfa92492904d687c742dfa0c1d050e85dac3ed608eb0f698374c2fa60a73070d82f2c113609eb0ba485c4c19061fa5056185e4c119a31eca494d9324cd92210d3b1482f943e3a0a1d2ca45b8a66e621f6328905d8a62fc60d153de485c4c1c36091b0b8d87b4c1ba60a3306d982dcc111617eb0fd987a2c14360d730b918218c1a0a1ef704d885a243e3a0a1d0bb885d24108a0c2906fb87e443d221f632e30944846e617bc9864187c74143a79c936e487b4c1b960aab19d18f3442f596dc98bd985a2c2f160c1b0bb88e24411c979c986a182b0c2dd61eeb04f587b4c1ba617d3068582f2c3d560a790bd68223479a166c984258312c14960e4b0f698374c2fa60833070d82f2c3d560deb0bd682ed44cfa0cc318f6593262fca08150bf187c74183a0a1d23a485c4c12360dd3058593bc45e820df7057b95d263ec6512131a451d2619064d4906fb87d8ca2426349167082bdac6930de505fc9d782fa930c010ff0837841c814d49a77885d141ba61feb044d87c8c2f2559498b4485f8ccc920df727788374c2ce6091b0ba485c4c19061fa521c483452cc9316890bf187d8ca2427f890b898386c1236171b0f698374c1466084b0585835cc1a2a2f410ba482694174a0af7148187bdc11ee0b9906f487b62ff130c8321c4834542d4a0da50bd287bdc11ee0c7104d1837a413c61e8529c4c7e1c3f360a7aa1c4c312c14960e4b06e985f4c10660bcb0f55837ac2f5a29ed05615a62610020a9d2b68998c494e25a893e18831a414d216690f34834043e020b9d042e971c2b51308010b4485f8c168a17e5040a9142452c235112d688fd043e8a16c50b7587bac13d61ed306e985f4c16d60c1b070d85dcc16960bcb044d87aac421a1713064187c742f260a1d053185d24ad220d810fac82a74ca12092304668797463da0b350fde5942610c217aca284c2004153a0c690534859a43cd217c70bcb87fdc3e1e0a8f04c787c04173a085d0bc79f7c4175a16c5046282b14121e177706fb87bdc134608030fb18278c2f0e0b9b06ed859ecbfe20e43060e85b0c2dd61ed3060d85a6c2cc60b52aff8c7c742d121e8906f2828742e9217c905e482b9417e20d4523b882e643da62341057b5f7c62d1217e3065b9db4413121f1d060e9ebc49de20dd3048d85c4c19061ec30b7587b4c2f66168b060d99bc29de31fb30f458286ccde31771043182912f5e30de506fb827c43ec661710bbb91dc43da60cb304458362c2dd617eb0b6187b0c1a86168d064182bdc19ca0b992938835141c4617230b3d826b41736090f0bc38200c13c5477186f285f8c1a160e1b17a085c4c15ee0c83067282e643d860d450f75859ec3cf60dd305cd87e6c1136178704a385e4c7a4227e2b0b8c33143d421ef706388268c11127671856d8276c17361e5b07238291c7a421ee2a538c29cc8da27eb0a938c5a243d8a1f050fe493cc2b8e316890bf1833642eee46b104098320c3d861f1d0b7587bac1bd60a1d0f698374c106617b305398342c2d16178b060d85dcc19160b4b05e587fac11360e4b0ba487e942f260d150431906c4175a09ad0bb887c8c108a0905047287f241a860a7930d8c223417e941b1a7188904afd6317e30539835cc3da60a330b7585c6cf12146b186f285e3c184a210d0bf185c4c1c36091b0b8d87b4c1ba60a3307198212c1a960dcb0b7587ecc3d161f8b050d835cc2d86328106a1823dc15ee77310f8e53cc610621ee6bb98c5a241bca0a1d0f868218c2e9276312f1882eb4196e17710422837dc11ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85d39b4836ac17561fab0f698374c106617b30539833cc2d160c1b070d82ecc1c160c8b05e587fac11361eb306f587b0c15860b7d057e8350c1c86178f0bbb82bdc2e260bf91cda823dcedca6aa50f7353b9652822722bb72c5a243d120de50f7387a442e920b29050e82b443d422d7305e487ea4d1ca17e5040a832a42f2609710711879b4ce4a0c88b472c79b4834a51a505918388c3dee6725115857d9610020a9d0bf198a94130208690634829a43cd20dc70be38365c2f2e17f70ffb8283c2e1e1f0f054787a3c131e0d010f8082e7410ba090f065b9cda41b560bab0bd587eac10d61ed306e985f4c10660a330bd9829cc19e6168b060d8386c17660c8b05e587fac11360933047587acc1bd6094b0f6182b0c16fa0d43072182bdc2e2672a52fd285bf2ff4b174d04e657e962f1e176d046c85a242fc61ea105709aa943d221fd10ba482874834a51a506c982c8c1a2a1ef70b32825941bee42f90fb1827c42d6a165934d488b8c1a8951a58bc982f94d48941a58f58914e43e461ef70bc98268c18e20be533928222412e20ca8b552c2fd4191a0830b952c3794144a178eb152df9e416fa6245225257296193e1f670f9b9cda2e94b0de504bb82894167d44a5854e9e89418ba0967049b826742f3a53250fa695be41ba609d3399253c9612ca0d14bb92c2f8c7cc60bc8b392c2b6c13b60b9b0f2d8391c148e3aa0b992cdbc4192d53258b7e85dac3ed608eb0f698374c2fa60a7305e585eac13d61f1d0561828743e1a5a7905fa544963d120de516b989c8c179208bb0bd482bc4dbc15625badc8325acc4b1ed5253c85fd2f44b42c51f2087c74193a081d060e87ab4804a4825393c82f2c1ba616ab3a3c550962ef6178705a3879d47a42172d06f15209653220c6b0f699809615567478a012c2a74a78a75c53e3c8312c1c960dd3041982f2c1bd60ac328548310c1bba70e0a9e2c2a741b3a1f9d393c85bf417960dd30fb55d7168b8a0da704eb9e4428b8b08010b4492b1418620a310718824c4149216c705cb85d5c15ae1fd7051b834dc1202170106c487d34e0f16ac598e085baa958b080139b4838043e9a55b8a162c2a742fc60dab05d585eac3f56086b0f698374c2fa60833051985ecc14e60cf304f985c2c2d160c1b070d85ccc1796089b0499837ac12967879393c82b0cf8f24cf906a18390c18860cfd06ee87bd42fea0b75064687c342e262b6305f287e941b4a17a527228200410a24b410b8087b829c8b08010b4482804120209990ba487fe4d48b724506545291614220de6b922c218c2f0a1f70b122c20042d120a9d0bf182d142fca08153d828380412020b0104a093214f50a16dd066a833f413ba0bdd37bc8593c1c4a1725045387d5c101e09ef050f8247c2e3e17ef06db8327c1422176d22c282eac1ba60bcb0bfa9961615220c16a2c2c30041bca22233cf0839048d0a0dcb041587b4c14660d0b0485893048dc20bd90bfc8373a8d0b1f4d20fc5ea16153a4cf932bc83274a8f233a30f69831ac3cba1f4d335c5b21651221eeaa642c2a74133a179d0fa682004adf20dd30b3985dcc179677050f8e907e4143a08c10660830a46b0177058bd585f4c11d608d90b7e5ec1610020a9d0fa695be41ba609d30b398382c16960bcb05358246c11367879393c9481413860b67049b82cdc1b1e1f1f0b2f820fc127e099d0bce8337c12ee0d810f6a835b4178241f90bd585f4c11d646f8a902c200418021689054e85f8cbdf216dd067e8377413ba0bdd0f7a85e4c16ea41f90fd5820cc1bd60ac306a18390c2e260e250b928229c16ae1f570407827bc143e091f0b8f85e24109217ef06db8593c193e0b2f0b9c836041422290304b688804178251e1139183904106a57b8a0fcc3274f57250a8af7cc2a743cba4cf9335c83272adf316ab05d589e428df30b3f0b7e8888c198a1f451498829bc19de42f986008888c82f21fb10720533e6153a0dab0fd587b4c10660c6b06f5945e2d1f317e30b7587bac3da60dd3070d8226c2f261712b7bcdede43dea0bcb06e982eac7c825410bdbcc5f8c16ea33a33c8887b4c17561fab070d8374c1066089b06f585e4caaf331d10561595e6153a0dcb05e587b4c1ba60c6b0f75945e63cba0c430561505e613e260a8bf3cc7b0c13d60deb0be9820cc3d561fab3a3c83272f4f309371ac0569e6126e6a799ac0929e63d220c96b93cc2004153a165504aa87bd2f8f316890bf1824941a4a0d14ba3cc7d342f595479840087bd411820bf4bc3cc20042d1209110b8882fd2e0f34ab9275c8320cab7256b8bfdcc5a741c0e0887056e82ad41af957b984618347416761f3b045d832ec17360c5b052d8796c1bb60dfb0f6d833ec1a9a2970badcd86c4106155b9854e99ae496b20ddd0bd682aac2d561eab0f698374c2fa60e1b05e5827acf1514eb9b00885f8aed731ed32d0c55ae6f5721ec2b35cc310c15867ab984f596ae62fa61eab0bd652ae63e6e5659058c9e4e43d260c832f9c90a6496b20c43056187bac13d60dd30be987bcc16960bcb049987b542fea17592b0c57ce61bca1fe3331c82df44d021ec307038341c3dd60b9b062d8374c2f0e0d4706458f4842d260963229c8255c3f8a09a30f71514e61b4a0904bc9cc2a742fc64a910b8987af41c360d1b0f6985f4c1b9616eb0b35879743dba3dd2b31cc37943d260c833c1c837143f8a0c2506ab8255c10ae0da5064c8241496b20c8b2a1cc33f41ba61eeb0f615e0e61bca0a9d11118e0acddb208bd0f4e8310c3d7a5a19056187b4c3dd609eb0ff98374c2fa6173305a582f2c12661ed50bfa87a84a3b208570b708264414ae17f905ec82ceca242716105cd85cb4165a2542a8ecc7c6416c20839042885e944f816ed9860087a241bca169d25ac85b74a6b27ae11ba782b743d860ab505b187bac1ba60d6b0f50879d42eaa0835049e839041c460d2304f18255c2f0e1f8705cd87e6c2f761ffb129d829ec2d5a1f2d05e485fc42f9a0c6535acc28142d094b59854e88084b4315359854e85b741bba) (ReplayFast.packedGroup 6 0xc010f44837941b7e1fff262682b0c3f067acd05cd8376c127617bb057d8391c3e8e0bc9050287dd47a421ee5045f8378c3f7e0c47063f8296c11f6402d0f8e82a34fb9a1e7f0b3f829fc197e087f055a85ad42f7e0959072082efc12821f3f2d0c822647ae1402d8400830041b560bab0f698374c2da6168b05e5999341b02094105c8839042fea16b50baa879d2fb9b1fe3040e87c3411a60abf0b49825fc19460d7f04df82dfc2ffe177f05ff87dfc1bfe0cff0f7f85bfc15fe09ff047f87afc10a616bebd66c30042d3a177b0bc38278cf49a0ca30b518e0ac15ba0ab50f2c879d4a99b0835072059336130a6f4d1f0487984ed7216d2a466c7a241bca0c950b7282b94b6420bc8afa6c79c43d096f4d8b44836ac17561fab043587b4c1ba60833051985e2c17961eb306f58252c15860d4304728345410527c94aaa6d79341b5617ab0fd587b4c2fa608330b69823ac1bd61ec3399285bf2bc9b0a6d35c685abcef1a644d05675993611320b7104225e9362d3a09e306f18328c2d463d211c158251c15ba1f9b055a93e32989b16eb0f69951362da63e08b226cc6542d1217492c26c79ccd09b17d32426c2f4c7c11704d84b2835c43f0a1e8b06e98274c7c116f8d86b887e129f1b0c8706be5de3616b2080322c68888c19de758d2ba45ae361a860ac30b7587b4c14e60cf30ba5830ac6b020a1d27865d63618020c110bf0839028b1b568d0b7e87b0c2dd61ed30539833cc13e6168b0ba5830ac6b020a1d278695782ad1b176b047587b4c2fa60a730679827cc2d1609eb1ac082b0c143a0d432af05b2362fa617ab064e5d236d21a089caa46c300415b61edb2df082e6c14b61fd506cd822ec11f61e750bec85ad418320e40a786c350c16ca0dd13d4885cd42f197b0d86d385a7c13ae7368a586c366c10b60b9b062d82b6c2fb626613686c7a246ce20de4ba86ca4c42cb65c0d30865143613460daebc86c5a7c13ae6988b486cd38c2fc5490d8ff18291c168e314eb086c3794ec1a169cbf06c32cc3da60c6b14c889162ec1b0d9b0b2d906a45b420b9b0f2d8334c3cc617870583889cac41b29310b2d8888cb81b1e5b058389a02981b61f50bf15d03618560e1b18e887a32881b0de50b4e9efd42f520af1375a832242d460ca3056d8276c70560b9b0f2d82b741c8e0a4722c05efd63d120de50b4e997d42d460ca33d708e0ac17920add0fd485ec416c638110544597d63d120de5375a821543f527724a4fadcbd4fa9171f58ba287a941a2961f586d587eac3da60833070d837acaaf176f5859d822ecf3c20b9b052d85a8c1c8e0c471d505cbd62d3a0d9b042d8596c17360c5b0f2d85e1c1a8e0b071e909bcd41bc641a905f18798c78e570f5bea48596c44461e5b05839bcd2beeb76710f845bdd6beca637506f29d294c2ea0a250bc78257c3ece0c9f0f9b828fc9c296375854e9d5d418ba0a5d04b39a9d412ed7575b0ba9c5d4e4f20bcb06e982eac3dd67d95064e5c5d6ecea0dc7230a585d6196e1e970f63836dc14ee17b7270a5d9d610021689353a82444f0f26d1532bc5a9d6e9aa6135369a95ed416ae5c7532c2991d2b8eb0a9d0f618f58cb5aa177d1010591d6100216eb0f6985b4c1b020ba1060b5c1d63d120de5379a899041a0e17a90fd48316c2fb60bc8abdac5f8cd26a16eb06f587b4c10660e1b0fd58f9043e3a0c9d2e52830743d5a5535061885b1c2eae0ad70feb828dc1a6e17130f499cad49e6a76b5042b87d8419cd6eb5b3928a704fc2976b586f29bcd444467d4906738264414ae17f93e5a5cad61c4609a3347c8369412ad7cb58b4e87f8c9e6a6f35385a82e6c1c8e3d210b498258ca24220cb1e595c2d62d3a0b3b0bc385f6413c617e911ef5bcd67902169ca79ac7f8c1c0e0d0705cd8316c2f0e0d471e909f4542d2573358b4e82b6cce4a0b9b0bfe827f46a056d3585cb8203c111e4e14aa9ada4d41bd608330fd58f9049c2969358f618f58c99f23e4119be584d62fc609c3068982c4c16ce0937059b8363c3e3e165f041f824fc167e1ea13e1a82b3c15fa70350f615f0d62d1263d5050e879b4906a0b91296a85d243d860a730f6996b52906b5035381ad29e4a5a950358400837943d860ac305be96b541a861ed30b5785b4c14e60bf906c08d604178217c90fc893c52c7ab08010f8e836ac3f561ed3041985b4c14e60cf306f587b0c15860b7d06a185abccdaa0d81353c91b5412ca0cef0fb198d243cda5120b36ac2a44192d46d5840087b44e4815ad586e5836aca1520bb5064e54b562d1216eb06f587b4c10660a730fd58c142e9ab0a9d0bf19b454ee2a09c305e187f0c1a260b1305b3824dc166e0d8f0f8f8597c107e093f0bce82cfc16da5795040a82f943d4245550f75837ac17d60dd30419828cc17961fab04d9958943e3945558400837943d860ac305be82bf41a860acf0b5782fe4e4aa0a01046a85fd41b961ed304f985a2c133217852ba4833bae4ab5455050e87c7417561fab06e9820cc17961eb33e4a55156e0aa0dd3055982eac3e3a168d04188325ae0ab08010b448274c2ce60d810ba482f042f920ba5278a55e56f52a1f1d064e828743d425d95046a85fd417960dd30f759f6563f6a1ec2aecac20048b2a0acf057e87b0c7ca216eaa2cac3794dd2a0bcb06e987bac3d860ac305be8350c2d5e0bf92e4a5ba5617ea1f0d056182fac146609b32b125ea5617561fab06e9820cc17961eb306f582b0cf92b6aa5064b57256100216890f8682fd41b96082b0f69828cc2da60a730ff98242c1b021749041c82f042f9208b9278ad44941c5d7715a67c995e47c821f1d05fa87c3415860beb0519826cceb720ce72e8a5f45612c61ee2ae8ad9454e6d16d159eb187d543dd628910bfa5945699f265790f8e82fd43e1a0ac305f5828cc136675b9060b5f85618022223339288b829c2b5615267c9cda2ac2b08fd330acbc44e6d14615840083794153a17e30434831a414d216690f3485f1c1b2e17970bfb87fdc141e170f0f8782a3c3d1e098f068087c04173a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd73253887b4c2fa60a330b7587c6c2cd6171b1ad15a90e14360862a521cfc1c15397243840085a24deea581d388185a043d020c310518838c412620a490724825242d8e0b970bab82b5c3fae0a37069b824042e020d890f9b9860cd5060b7d0f618bc442dd609eb161887b4c2fa6086d070d831ccca0616c505628215c12ae0803379a8268cf61a4f3505d687a4ce919618386f282d14184a08573f8187ab41b5a0bad04eb9640c99f20cfd17885aa0ec9060815048482a74193a0bab267c930345e220dd304ee8226c2f256483a1818cdf413ae7f030f56836b49e0608572c81833f499f17f0386848327456220c72a781c5f8c1b5a65ad3b7a98434b206758d260698eb41026165706a18e80a86071ec31788827ac586217d30436831ccca070d0905d69e434b2071f1d040e83074e0f17103840085a24153a46fd05c485e243f12780304c082e74e6d20bab26068374c3f4a17730ff58226c2f265c032718830a2b8070cb1045887c8a98070de505a287f143dee08b104825e00ecffa7369380182df45e217003854e9cda49c2a4cf926068bc441bba09dd067e87e94def167fd854e85f8c1b3a7e1d393c8b0c43e3a0dcb0be587f2c183a1ed30be9820cc1c36081b047982a6c2e261fa50bc987c8c11620c290f488385a83fb0ddb3d7082e6c3faa177b05fd8281c2f0e5d60a37ec2004153a4b5d297e85974154e451ca97ec5a24153a17e3347e833b42e1e3e41178882eac99f20dd306ee82f2c3de968fd840085a241bca0a9d0bf190ef410d20c690b348371c2f8e17970bfb87fdc141e1f0f05478263c1a020b9d39b4836ac175617ab0fd5821ac981a1ed306e985f4c10660a330409829cc19e6168b049585ccc1c160b4b05e5822ac11360c7306f58252c740617491cda87b0c3f060d43050e823dc16fa0af706fc921f42eee687d06fb85e3c10da222333b65a1f6118a429ca43ec5f8c2d8a0afd05b0821442fea0bf50f6a832341b5a6bbd05f28364c195208093fd25aef62d121793068a85b342e520d08a1dec5a242fc647dd0712824941a4a0b250b9285c9c114e1f570407827bc143e091f0b8f8244c193e66bd0b2785b14983a3fc12a0e59af616b258bd046283454a83a0e4b0f69820cc13e6168b060d837ac15860d4306218218c3f0a178505b882662b17b0de50f3791cf4b27a0c6b0f6985bac15861f8306a1821b4165e222305fc99db28e7b0b7d379a87b0c1c0e0d0706f582e6c18b608330bc38351c1c96086d0fb18f484f8f21ee3056291432b27b6e3d05978350c158616eb0f698342c2cf216d1060b5b8f61bca0bf905cc93f742fde0bad221e82b0c3dd60deb06e9820cc1c160e4b3e3c82b141b5e086d3b7a87b643ed22ba0a21ec2a7418861e5d047e8f58c3eaa2f1104f5822742fa60a8d0665821d29fbb086d3b7a8888ceb1a6348a3eec2004153a17e320ee93854e6d20bab267c8bc44981a0dd306ee8277416fa0cfd040985ccc17966f791d0185fd42f4a4b4106a08214283bb08010b448384412220d11058885c44158e0bc70f9385a9c10ce166706b39d574104e7b5d0fb3821b4e5ea58dca66ec5f8c18560e1b0b898390c183a0b8cac6ede1e4193a0dcb05d687b4c1b4e0d0b0ba5830ac1006758d17f1996b4edea63ad04935ed76153a4cf90f4e8d28a96bb080106f282d148aba0c8105409d574104e0c250fb35d576f0f20bcb2a1c995e28abb0de529ce9ae74a83a1ed30539833cc13e6168b06358306cf4ba4a5d0bfb879bc983a09c50b275e9761bca176f06e2828fa94bb168906f285d24143a736905d587eac1ba60833044d837ac3d860ac306a18390c18864c0d202e837dc1b8a178ea02ec379499f2299115b18318c1b4a479d06129b3828f3b0de516ff82f142cdd6b9d86f2835bc1b8a095ea9ced627412be541d0f6985b4c14e60cf304f985c2c2d16429d1f04828fc193e16890ba48287412ca0d710654837443da25ca5054e821ac99f20a330f4e8252c13324c0d068a82e141b4a1ff8a14ec20042d120a9d0534879a42fee170f0ba4825941ae20b84ac4ec20042d120de5061287f14a63a09810bfb85c3c3dee541d39b487b4c10d64c0d0539828cc1b4a174904a593c92a63b651d2a0e938743da60b7d0b698f8243e9e164f330a594761002451d8f7782c0411027e1d393c87c741b960a1d0f698d002fc3b0bab06e982f2ce4f14e1d854e950743da616d31f0487d3c2c9e0c4f39b493854981a4cf91788836941a460ddd37bc53076f8f229911bd05507610960dab3e3c8f904e6d1581d840085a241bca0a9d0bf18317414ba09c306e182f0c2f861fc3068982c4c12ce0b67049b82cdc1b1e1f1f0b2f820fc127e099d0bce8384c167e68ed05a2830943f8a0dc50567829bc19de72ed382685d2414e616730f3987b4c1ba617d3044587a2c17a6664d06c082ac419d21704b976c2004134a08b105828222c15161ed30be985b4c2d161f733326830a417220d80b476d65b4175a2d630f6182b0c16fa0afd06a182b3c2d5e086d1111995b2cedb0de5067282e64180276f50fb198d243db20ac1072085fc42e420d450fbc825ec18b60bbab2b6c7a84edea65ad31d6565b62d120cdf2aa6826242f9251ad04b6969b416fa08030f6193134159d566d86f287d8c15ca0bf106a2569b61bca610d3b7a996b480da08150b6282314158a0acf0677829bceb1a63ad1b9885abc2ff20d43071782b0c5ac60e091c18501b6935a0acf3ac698eb42d5e0d43056187bac1ba60b4b05e59989410020b910fa085fd2c75b0c0106f285a7417f217d905ec87e642f322182b2d6c37941c0e382b05cd82b4cfd4149ad85ac87a849d5951ad86d6832c4586209cd05d58374c11554ead8fa698434c99a0cef2d5698ab42d5d5aad86a185c643cca0ac3356285e12c55b0c01219682d8c815a0b9b0bbd900b4b15a0941072085ad4d35158ad8400968643da616d30b45999341b0140ad8b4e8230c1a3a0e07072382b747a4216a30fea82f8c108e0c47062d8296c1bf608fb184850cb61002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x440cb2b9c2a741c1e1e5d2cb9cfe4418d56973854e87aa413520ba92339959cc101e0e0f0447879746c122cd0ab39c5a5ccce76c733139519ce153a169f18c08d8243cb94a7386f285a74144a50a2b139c3794144a5fa2be39c5a7c65f60d16b639d81cc1bc94c73a64990a4c9aa609b506ea9cd4cbb6616d707078217c3d424072b039c2894ea19407397409aecaff670a1d056882632df67169d1340879d417c60de30b51859f415b95bb38bd888302d767771304af52ece2fc617130f418386c3da60ceabed9d4b542d855db3b4d99b6ce59a20a730f39835cc3da617d3051985bac8a2569b3860087a24d8660c41069882cc42e620e370bc0823243d42169d0ff1964cc11120adb0b6d87b6c17361f9b052d8336c12760abb04dd87fec1c0e0e470f5d85fec11f616870516838b41bda1693369982534101a0c0d0be882b9c99c61f1d040e822b4195a0ab50fa985d4c19c60959056e9cb8c2e7a0a391c985b4ce2d3a08c30b3a835d410fa2681069e8300ab2670de50b4e83654172a0a95051285f142e1216db0f6d87e6c14b61ebb0bfd82e1c11f60a2d0716837b417460d3d0b9e8260c1aea0c0d06dc5b0ceb1a61ed3071982ccc16e6084b06d585bac3d8616c3058187a84f1a671933be99be4c12360dd32b7c5df4e2d120de50bf185c0c17261f1d068a822a4c7a653d3851285a5ac7a70801060085a24153a0c430f2e859ac12d617d30519879cc186617492bc987da42e820a510570830a417821f31296982a2415b616db05cd87e6c1b360d5b0720825441b8152d38600837943d2a179536868376c2fb60b9b062d85aec10b65f52bc69dc64c13cd58d386358386ce1a548d384f58b462e1a74f53054e9eae43d8631510b6157d4e1c82095106dc53d4e2fc617133da985b0c183a36e2bda9c5f8c12a65ab90bd587c72e6a71eef26099f1e410961ed30b698dbc4182d4d538b4483794153a169d0bf187a84952666930f6193a4c1ac247e30b6982f4c18661ed30be9828cc1b66088b0425833ac1a36096b168c82494164a1f5704078247c2f120a133e3c8327c3d621e830b5482894b8c616dd0bee9698c15ba0b0505b1836bc13467670b7c9c5f8cd3261712bbc9d344c59a15793840085a24153a0b7305f98212c1b560cd92a11834543e3a0bbd06c0822a43cba0b4106a0859ac185217d30f3985d22d32717e304a98bb8ae32736f105e9830cc2fa60a332f49c346c12d62d18a749d7f843da616d3354959a4e2dd61ed30b6991f8cd52736f1068b52a4e2d3e1f61070b54a4e12a61f1cb149c310c2d85429386cf9b24cb1263e40b649c2ea42e2d4c938b4485f8cd12608ed06cf82c74b1274ce30b8b5a24ee8266b130b6b8383c10be169f06f28257c144a750d3b89d1034ae2726813389c341cb8c60c5b0bed9b432d62717e32c898284cba266612b189cb58c3d85431386358386c5a315d1396688b58c9a271e7306b985f4c146645138b3585c6c5a3159138bf19a84ccc2636631668829cc1ae61ed30519836ac2e3676138b898254c163966139a78831ac1c362d63168c5a84e2d1217e304928349498260d1504a5828cc10d60c9ca609c2ea4182d7413854e85f8cf7c675e3064e9578c14260b1d33f187b4c11960ceb0b7587b0c2d861e830fee95f8e151a0874b3f1c5b4c8fc7792304005ef8e10020a9d0b2a879543dde087504658332c3da617d3053985eac42c575e386b09ab8aabc70a9d16688d98c14e61e730f6985f4c17e60d4b046585bac17a6166b2c4887b0c107a1e5d05de836f4824609d5043a5ab8e10023e5106d55cb8e1bca169d0ff19e38c11f20df90681830e299c754e306d55d38ed91a0ccaaa71c7b4c2da636f0a271c25341ae978e3849d826ec12b21f78a471c3004ea1a5fa313408381c160e0b9b0f2d82b6c2cb622e0abb1c2a744da217e2a3b1c5f4c2cd57b63868885c4499b96b6386448cd842de20e40a9b1c5f8c149609eb068a82e4c3d856d638f698386a9ac708e90f5283412aac70de5042a82254da1a0ddb05ed85f6c17361f9b062d85e1c3cf6087b0fb1825143dc609a306025998e1bca0ce53b515e98e12ca1f84ad31c30043d120a890644821c42f620af10f788ac02b8c70c010f448381c1a0e0b0705cd8316c3cb60adb0bed8596c15120c89057887bc4ff4771a305e457e8e18021e890b4e98434be460a890644821c42f620e4104789328ae747169d056d8276c17361e5b07038391c148e3d2106f18a8442ec60adcbcd1c2a2419121ef130d19c68e1b620e40a8d1c7a8c15b961a3860087a2415e21ef105e494a8c1c8176a384f887d8cbc460c89056d82e6c2f76167b060282512a5470ddb0fed9eb8417361e5b061a9509299470bc906ed85f6c3fb60b9b062d8796c2f0e0d0705a39428e7a420be30b518328cd6455f238b4e82b6c13b6672505cd8796c2d460ca307039ac8e921a0adca591c5a742f620a89056d8276ce66a0b9b0f2d85a8c19460e07056e9bcd49219792384309c242b24717db062d8216c1a0e7d49379a8b5ca824708010ba083362bc470c7104d1827c43ec65f74ab11c31c4134672f5399a9f52415116a23868a8a1442da5722399788325aa4471ed30b7585b0c1a8676f532d698eb42d5d74238b5083902a847331104005908ee4861ea904d482ea4182a7dc30f6185bac3da60a7337e18259cf4f16fc3840099f0c19020a813fa159f0ed7860d970bfb85c3c59a16bc384009fd0c19ae1eef05808220468017dc3860b82004153a17e332618260418d2166906e38365c2e1e1e8f068082e7459a20a7306b987b4c14660b3305058352c1b960dab0b7587c6c2e3617390561821441c8617130bc982fd42fea1f0d058e82ed4d08164c384009030c154e0cd705808220468021ed306e59c9e281870c973fa1c305c2e2e53430f6187bac1ba60bcb3c3c9c50af6874f35134056d0e15120c890fd89cd0e3de20e40a9a1dc50c10021689068885c44153a787906e587f2ccaf21ed304198277499ba0a9b0bc95c50e19ce16890ba4829cc3ce6) (ReplayFast.packedGroup 6 0x93f066f82cfc159e0a6f0677829b410061f63111194484eb1a37310fca85a54bf9617870fc382e6c3f360ddb0b3d8381c14f60bc92b368216418b20ad9072082b743d465f4cb02dc5f8ce7364b9b06d582eac3f561ed306e9820cc1c36089b06f58ad8c2e254b9b848483272e7370a9d36cd8797412d60a3306198cbc2db37080106f282a7418d20a690b3485f1c2f2e0a0f0f8782a3c131e178f0bbb837dc3dee090f390d829b410061f63111194484eb1a37310bfc823dc2d220b3907058374c17560c9cb64dc2004153a51eb0434831a414d216690f3485f1c2f2e1ff7050787c3c151e1e8f04c782e7410ba0b610bbb9806ce4362d630bb0837942fc6090f064e836ac175617ab0f698374c2fa61ea1070d8382c191608eb0b899922c3f4a08f70bfc85bf43d860993068287bdc2f1e0bc50401829b4e5ea50aabd0dc32742f5617d3047585bf2e4370de50f5682eb4121e178f06128200ccb5a76f5397a9d634c75a0af706a19b7ac3da60d0b0b68829e2c0370de505299d7ac3d5a0bad048785e3c184a080320d4996b4edea758d31d682bdc2eca63eb84a1831e41a161ed336f5c5dac2dd671eabaf5c5d84cbd555eb860e82272cbd70c9d16b185eac2fa608eb07219c7ae2dfa16c2a8f5d03acb9d660eb3fb582a7413860b67059b8363c3e3e165f041f824fc133a179d05b09f3aaa5d72b27040058bae2d220ba5045c5f3aed9d60aceae75cb7a41b556ceb86f2983ac19be0b3f0b7e8200c184a096d30869d63465e252230b69583ae175a0c9ca075cb7a42ed57f6b854e8cbc416c20c610b698274c17a61fd30619882243da60dd30be9820cc14660cb30b798282c1116084b06a58372c1b560ceb0b7585fac3e361e8b0fc58202c1a361f0b04b58b46497560ac30f6e879743daa1ebd055e929acf152786aa535c5f8c116209a5068a931ac13260a830b748221298d717e30b8985c8c1aca080505825e1ae3ff21ee92fd585a44174a648b0418834542f720838afd5c5f8c49e21e8306048204c3f4a0845068a823942da23a9ea5d5c2a74197a70e137c987e9456c57dab8617976ae79fe0caeb6d5c32cc13661ed30519831ac40b145ab842b8888ceb1959ab91119d634526216b6b8d5c7b74158551ab94918379ac3573e030b5b506ae2ef608fb05cd8296c1c8e0c47348555aae1c9a0d16b355c278c2d5a7aab90bf85e1ab5570b0d32115aaae69e20a72a555c3794184a72f4a955cff0c948562ab86cf85d7c7c82209125215b2ae9486096b0519830cc550d64ab9f5883272895732fb054b5e2aeda1a554aac55c25343e6a0974a455c3794fc56169ca855c30041bca169d3d9597f2c7a420ad307238e0ac17360b3b32c55ecae1802169d0bc39fe2c188d732b8512820943d9d632b844b82ea49f957d2b86f285a7410aa179536868376c2fb60b9b062d82cec2f0e0d070bec82f641bc6660b05f15f8ae9456085536868376c2fb61fdb05cd8316c3cb6178706839b92a94577b4b1e909252cba96169d056d85e1caa960be30bed87f6c3d460aa3062d8796c1a0e6b22a415c216c77c2494aa815cf484e595602bb58599c2a80570be31f319b432bf970be32b0592b2a9f97169d0ff18280c1c060903068182a4c1aba0b5d2e658333aa7970c010b4e9f12ccd961e4f2ce582e6c1b360e0725658311c14b64f8aace5c3004167617870bec82f8c95961fe9064282c1c11121e5b0f788596c1c8166cbb6869eb841bb61ea305cd97a829597444b0b4e5cb2e3fc60de305f18258c15461692ae65ca6b43ea23a7ca665c5a743fc64e4b3b2587ebc175e58cbae318888c8e960adb04ed99c9417361e5b07238291c7a420de304b182d8c7b85474bbcd183002f6970e4706a382d1c17360c5b0f2d82b6c10b61fdb2aa55752e17360ddb07039e62caa970c010f448322415121fb105d88abc29297169d06cd8596c17361e5b0bc382c1cdc97630b05f15392e10de764b86f285a74d0961f953e259de2c1b36165b05cd8796c2f0e0b0722255f12e2d3a0adb04ed82e6c3cb60e0705239112e1bc60be305b19468ad0970c010b4e95e2cef160adb0f6d9fe2e17360a5b070393e2e1176658abbc5d6d0c1801578b8b4e8366c2cb60b9b0f2d82b6c16761787058382a242fb20819064282b7416c609e2bac5cf80c948a0b4eb2c5c5f6460c20bd8bcc5c276c3cb6730ab4c5c2a742fc60a83044185c4ce1c216bd3d4587a6c13360dd3041985b2c1c56383cbd45c2a74197a376cb545c2a743dba0bdd0b9c54a2e169e08cf0f678333c2d9e0d4f2845999cae91708710bd88e1a2c9170ba50b4882ce2f1170b9b052d8366c11763730b845c2a0c7369508b8b5b85db43d9d408b8f6385db43ecd5f0b8f4b85db43e6d4f0b8b818248c2f25570b8636821dace1716df0b3682ddaf6170b6d04b6821dad6171e6d0536821dae617169d339298c2e15461ea335915f42e2fc60e1b1b5185d942e25750b85fd85fec17361f9b072387e1cd2173d212485c378c17c616a32e055842e1b561fab0f69820cc18d60e1b06f58b462ac170aa31c155982e2e7a66e0a305cdbc4f41716d305e99a82e18661ed30be9828cc2dd65e92a105c7eac49917c0b86ea9138ab817169d32d688f7a9817166116e85d02e2e266d6312785902e16b271f2a205c203c1c1e0b0f044797fcc5322166b0be9917cc3ce62cd0aff9c2a742fc66df316688d98c14e61e7306b987b4c2fa60a330b75859ac2e361ec33ef9c7c0c19063950b6f9c2c34cc294df38b7587b4ccfc555f38f619b2141be945f394c8831ac3da60dab24f9c2c34e6d171f3854e833d418da4c7305be82bf419fa1f7d38799cbcc1c1e1e5d3d79c25ac14660c331b788279ae5e742f30b6b8cbec15cd42f3ae798257c55f55cf3a6799b434c1e54cf386ed85f6c3fb60b9b062d8796c2f0e0d0705a3929cae1e7085f197d8225ac1e77b73060087a241bca0c41069882cc4116e0a252f9187c22f6e7697332b99f1ccace64d7304af8b7fc99c60c6b0f6982aac4f214d7386f282894c41a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e22a5b3c2a742fc60c5d052e8270c17861fc3068982c4c16ce0937059b8363c3e3e165f041f824fc2f3a7ca7393387a8494ce1ead059f9999c12ee74a523335999e16c20c96a333d5c4c19be1f61064b5a99eb76648e2a533cb3c4e6497267bfd39d19c12ee1ea1363382db4167d6c67859f9ba9cc4e57467ac338f8242da61ed306d58938ab0cf16891f0482d8411c20bd30be9879cce34d7fa786f287ab4c74e0b45059f9d2941b8a0bad06779c134e74e584d1ac05ce9e2f926bbb2f5358e9e2d121ea128d3825dc175a3e0905b085b4c17a61ed30be9836ac3ce6319538d3d7a9c2e9151a786f287f8c167e4ea72fd157a9e2f925146b753d33ccda194ea7842a9b4341bb61fdb05cd8796c2f0e0b472553c2f8c1bc6096316e19eb82854f17c935dd5f29e1bca0acf2613825dc104a50a73ea48596c3cb60b07059f9bcd43cda2222a853dcc9c3d5a5b2733939b4342fb60c5b06839bcd4167d6727bd9382cfa8e4f5c631da05ec9eb8c66f34ad93d2c9cc4e60b3ea593df4ac167d7327bd139589c8c4e0b3ea193c2b6c50427526ae93d718c4446474b3a93c5a7415b61edb04ed99c9417360a5b0f2d8391c11760a471e9085f6417b2660b06f15389e180230610b4e5589e167e1e6d31395189e3cda7d2abd13d489c167d5a2785e483224151208f11e705489e10060cdf064b8b3c4d84d5c27b5b183002d84f4c0b04005309ecd8e0b450bf282314158a0b3f0677829bc12121ea133e385a24da8e17490f3985f4c17a67222bbe3c29b4905650aab3e3c5a241bca1f63064b85d8465e209a1066f85b4c13a60803053687b4c1ba6482b2890832cc1b5616eb06f982c2ca1566349044e87b0c1b3217f90b5787ca410f20e2f069c820c2cd8f0de53ea382cfc184a0c97236d87ab4175a0cdf04019dbd4cb5a72f53ac698eb42d5e32f104d0830242da609d305e987b4c1ba617d306598212c1be60b0b0f45879cc101635813d3182d9419a20d99068a820c410f209390fec50d1e49420800bea3c5a2413126d478be49aeec192d7547868b87b9c2d2e08033a3d5e51e2d8a0cd8aca3c315c100608b6a4a3c239c10060c26a8a3dde1c168a0c973d239591abc8f0de50bc7830942eed7647b9b485d3aac8f0de506f39191e184a1696bd23d51ec10020de5054e831a414d21e69042e85e3c3f8a0dc50f7b837dc134a4c0304458322c3da60dd30b458306c18960bab068a8359410c60c9d060482112ef0f71fb04628325cb70d47878bf482fa47f415b87a0fd9801c3dce4207044b8245c9b0e0de705738279c52454d87850b87c5c13ce0a9705738379c198e169730438888ccb5a76f531d685f9c3cca0d43254387b4c10960d1504d282e943fce5c61285552a1e2fc61ff3070d9d21c1bd608330725834543f4a310cba43c2a742fc616c3056187b7455421fd90b4182a0c69c6698ab043c2004153a17e306d582eac3f56086b0f698374c10660a330f9985c2c2d160c6b070d85a6c3de60c8b0ff58226c1bd6094b168c9181c2e261fa515b1834543cba4cf90f328310c157a1ebd06418b87417a20a0105b8929ac68d14607854e85f8c10260d65060e93034f5161edd38705081e58620dab05d585eac3da60dd30be9824ac115609330ba697bead00f7afb3f7d5201e444665ad20d59001ac00f1ee72a3d5001e18021e893e05879d483fa1fd5041a82f24b8160e41048e837c4cd560ca33fdd54feedbf61fe2b1fdc5a743fc6082306118278adbf7177b047d82e6c14b60e4706238f4841bc60be304b18e9cae3f741fb050b87c5ce5f541fb8fd68b38afdf70ccf2d7d57bee10020dad06589fc0c3d9a1f410fe085b82f5f70ae7149156bee3eee0d4f062b946aae5f742fb0b4b54bee19b262fbb64685fca85f76a7b064b953eab9f70bd9062c82164430574fbbb9083792a9f708973c7d593ee2f0e788b06235e3eecb5a09e72d3d8245c444676f5066382b9cdef57f7b8b5187f541c596f7b94918205ceef70de50b4e87d8c919a437b04f18378c2d461f95056e8316417b1437b860087a241bca169d0bc387e1c17361f9b06ed85eec2cf60a7b05e482fc4acda0945042c83164180a0e41056e8268cf6561e71070c85a543d095a7b8f739d1ead4f71e8906f285a743fc6082306118288c2ece1737331d82bbae8f70de72a3dcf8242da60bd3061987b4c2fa60a330b758346c12d6407b94c88b462ff77169d0b519702c15ba0ab52486879d43cb60bcd060387cb2d7776c9b05a285f94102a16c5046282b148fb61761239d93aec937641bb0b678793c3d9e0a6d335d526ee3fde0adf0b6f821b4cd7541bb840185cfc153e1fad335d53aee3ebe0e3f04018233acd770de52a5d8343c3d3e08df0b6f82dbc3f5e0b4f0fb19bcd41c0e09a305cd93cec9e6954bb86f295cec199e0d4f0fbb8313c149e1ecf134087d8c1c0e4b5b05cd8268c9e770ad30bc387b8aae7708030bc796d6a8e770c010f4487f8c8a761f25045283294194e08d7060782fbc3fde0a9f0f2782ebcf1b6096ea29dc7a241bca169d0ff1948ec10460c2305118224c2ece1737056f85cfc15de0a6d331dc278c2f0e0b9b06ed859ec17920ae51531548ee1212423ab11dc374c2ee5423b840082a743d426fdb0534859a43e1e0a8f05ce821742f1e177706fb8243c14da1f63289098d24c7d60af6b7edd73acabd54fdb8b4e87d7411ba1e6735ad51f6e18020de50b4e9076c12d20d690bb48303c191e168f05c787ddc3f1e09f705fb8268c10da1f630bb08343c1006775b3f6d85a543db141db8bb09eb6afdb70b3b045d82e6c14b60e4706238f4842dc546dbae7583272f5b70c010f4487f8cceb61f25045283294194e08d705f787fbc153e1e4f05d7825bc100678db853687d8c134609e33bad85e1c3fd20b9b06cd859ec1c82085907225dd6e150a538904f159d6e153a755b042e96d6eb9d64b9ab5adc38dcc6554b5b86678233c1a9e0c4f0f678268cf6855d5b854e82b0c197a1ec2baadc30043d120de50b4e9816c13860b67059b8597c107e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa97044b989cc2d2d564fba4582a22cc9f2d1914c894a2c2d6d5a4fa3b18a642d49f1689305b8c142e49f16890bf185d2412ca0d1506d285c4c98ee2ee2ba27c5a8c6e9d544f86d582eac3da60dd30ff98382c107244b6b827c30042d3a0d7504ba820d43faa08b5065a8f082ef1f0c010bbd823ec17360a5b06cd87b6c19120a8904508f382c71f0a9d0bf1836ac3f561ed30419831ac1c367d0b06f585c4c3d7a094338d587972e31f0bad29555463e1b8a0c2505275063e2fc60c132b87971842fce0e170f8b85a5cf5f60d170bd282a0cc16e533732d69723cde1e777707255723e18020ac5046287f9c102e5fcb3f0b8268c3ec6437b0fc3859c43f360a7b0f4282b64be1f1fe9358b5bc3e2d127d3728bb8e342ae1f0801054e9883c173e0b010440836743f3a1f2f0be78257c2d3e17a5054194cdccb5a76f53ac69283c3da60cf305048302412127a0f1a0085f242d220c293bbd85dcc1ade0dd30f328312c1a297a0f866882d94d41f0a1d06545283e2ed616eb0b7e87b0ac41f1689305b9f03ea01e740f0ba45b03e65e2090935115d03e143a5ceb0f8e5903e153a6ff7062e826742f3a0c97300792d9aa01f3cf50f395803e6bd21ed30bb585d842df96ff7b0fb9efdcb8c217e7070b8b58c6ba17bf7b5fb85f3c8db56bf7b6fb8e34465e217612c7b85b4c15061ed318905b7de3e5e55f7054198c4aabef0c9d0bf1836ac3f561ed304198386c1bd65db70b89587de153a46f706ce87e741c2e17613d0d5dbde18020d9b05ad9d08a8def52ab355585f8cceee17e5307b963dcb8c217e7064e836ac3da60e1b0b4d85c4c12864c773d45911dab1ef17e32e758227498ee22f50b89583de8db65c610bf382a0c193a1fab3bbbc20cc1bd622d0b3bbd1b6cb8c217e7233b82a0c2f4a4377064e89c44bab54377b8708327417561fab04358374c10660a330705837ac12966a8b056187ee41a295177853987b4c1416084b0b758345415865d5b0fdc9aa2ce1c146778bf19d02c153a09430bb2951dc88ee0abd263b8227416a67c9106d5531de2d120e1d2f9b551de948637e121a3511dee1c20883056185bac1bd61ed30419982dc84154077840082a7418d216690f3485f1c131e0d010f8082e7410ba54b731db90edae76f09f90f7354ede19ea7102b1dbd92dc2df943b7a55b992dc9b6d5db7857c8250c2d854db78bf18243cb56e0e430b8987a4c896e08f70bc79791c14da22233ac699adcef8e0e230f7b82b141b4a0d04b35bc5e3cbc8e0a6d3e5a56ade2d8609f90b7052ade1bca17e3067c82fe42ff216c30f6182bdc11ee0a831651552dee16e64b78bb087b9a896f16f938455e2de10020a9d0b2a8795410e970b78bc78200c121d60b78b4482624e74d7f3785f68314abe6f73a70ba45bcde1802097506ba85ad4a99967378fea8fe828e6f168305615ecde2fb62d73062d8341c76817337b3899bcd2a66f096d308658cde17b24e270bec5f4de2e920b65068a5b4defa565d26a69bc2e6c1c0e6f34aa9bc3004961a613713305e4de1a821650ac9bc2a741b3e3e41104887972a26f0a830561584de13e21edb052d822ec17b217d9042c83164cbae0e40a31bc30cc8fc57a3785d49f1e4a9c6084aa51bd8a4c3cb972379da08d084eb1962378b4e9315cf9ae17ef05269fb5c16320859062c82e64165e0af93eeb98f5c1b6e0da924ab8327c167608bb05cd8296c1c0e0c47056e85b74c72e1ed304259f1e4158a51d706d758f5eda1a75d7064f5f75e1802169d07238b60c1a8d75d79e9082db4e3ad65d7860085a74183209c1056e8db04161171d799f09365aa3af3d210f5187d8c2dc57ed785ec82cec11760b9b052d8366c3db652d7060b85d841b6e5c2705b68327aa5af6d0d060b85d841b6d7cd7ae2b836dc1b52084d24ab82cec11760b9b052d8391c188e0c9f1e90825b454220be328908328c83cd6f57860085a7416320859062c82e641c820add059785b7418320c3531cb87b4c109616eb3e3c82b14193e0daf0f5187cf416061ec32ead9c38292af17d931a482f64eb2e1f69059782c6410b20c5906d782be474420ac53e3c8373c10960c4b0f698374cc72e0e0b044185ce2b8af6d0d282b5b15e13f20c16a62bc30042d3a0ddb0bed82e6c18b60b3b042d8341cb9f617d8a82bc5a74bb2e0d9b042d8596c17360c5b0f2d82cec2f0e0d47058382f6418b20add064f85db454216397854e831ac55423ac0aecbc327c2eda4d97b9d19709aeb2f169d0bec82f646e620819062c8b082d32f6c27060b5265e118a174506db8327c1b5e0a112f4bc5db491556e9786f282a7417f217f905978373c148608830f2e5aa5ee1ce758d1b98993ec1676512105cd8358c2ec643e730735d25ef6160b76aa4bc35b42dbd64978b3695c2a892f0de504f887d8c195a1ffb04038301c17361f9b0f2d82b6c2f361fbb06bd8a4c4180a4767044a83222b62f0cf536f95ac5e1a8a17f107205cc5e15b616db05cd87e6c2f760a7b35ac5b45e3ec647670b3d879ec17361f9b0bc38241c4d020de2a48bc7e6c2f357117a3b38878c4cc16117854e8cfc42fc57e178b3d879ec17361f9b0bc39579aac2f6d63168c5985e18860d350f465e85e1c3a1f1cad0bc3794144a620ca50bd4fec3ce972178b4e9718c4d02222323a582b6c3db609db339282e6c14b61e5b0723823ec148e3d210f3a8378c167a23dea00bc300456021e88aff3c20d414e21e750496828b419460d2d3fdd5ef9e3da617d306358386c91a573e7867b87d34c816440aa1f3c5a743fc60e07072382b741b461692aaf3c241c128e268128155e79e15561eab0f6985f4c18d60e1b04f58cd4283cf169d0ff18381c1c8e0add047185a4aadcf1fe31e908d04c2d257ae7854e87a0c3cba3fc106755cb9e2e921f1d0b448a7c411525362ae73dc39c526248ab13408381c1a0e0b9b062d82b6c2fb66d0d2e135c39e2cb65c0d24155839e1c0e0e4713408ea82becf16db0fcd85fea9ecf0de5042a9b4347cc61ee2a3b3c7d8c13e20944adb3c27c4aac6) (ReplayFast.packedGroup 6 0xa9d0fee9585c119644beb0dfc5f8c18d6166b0f6985f4c1b560d1b3b0955afe100216890bf1834442e220e430b898386c12361ed306e98232c1b560a2b2a5f9af7caec554bf854e87f74897f0875054682c72b17f165304de95d8a917f0a9d0f2e827541b7a0874a05fc20042d120a310718834243d2d773f840085d041a820b38a39fd35bc7682292136865acfe1802169d052a8355416aa16a7056b8283c18be1e5f329f827e4122d653fb89f8357a8a7f0b9b052d8376c3db6493fb6869cb7ae27f0de50512879b4987e16a936868245c1bb60e4d05cd85decb47e723ebd1fc200c3ce95a3f85be879d4d9561e9eb91fd08fc3d3e623fbd059b09a847f1e7504019e82c95bd6c3f91549b09a987f084d201f82df4c07e4a170f4f9290c12d60a3306198aa1c122d603f85d48245a807f6adf36d99f77cc2167a0b39ef827ac5ac617d30f5590f7c2f596bdf8621834d41b1973df8f8e9477c3d3e43dfb6138245afbbf610b064e87c74135a1e9f3d059477ca5aa17c928779ebbc3cea0803256f5477e2d865aef21899b6ac2d1a09170f6992b7c166608032e67879d42f9250eeb56fc33d4bfe54adf9b788353ae5bf2b810f4454b7e12ae1ea52ef750b7ef6165496be6fc320cbebd5cdfb6d59637ad9bf1e833d7392ecc15d608433c775137e3d866e970b615637e10021689048883444106150df8b4485f8c2e4a62370b2757d7e161a6f74b7afcb34414e61e7306b987b4c2fa60a330b75859ac2e36785eb9afc30044242169cb1afc2db4b6cd435f852695aaafabf17e304749867ce3ea083906b2912dc2e25455f85269d7baf2bf0c010b4e8290412d20b690bb482e5c101e0e0f04478363c171e0de5352f85aa43d2a1795342f8279ad4bf5c5f05a285b143e8a0ab705fb96e7c13cd5c5f84f382ea41c9a646f055b8dbc4455273e6bc2fc3134fd3e3662b42fc3934c8de0ab71b789b4342da622a906ed87b4c19ee0b9b0b7585aec3d860b03055c56e7e1bca0e4d0f5087d846de20d0f0b6982f4c18661ed30be9828cc2dd60d1b04b585b0c3d866117388b833942ded519f8426991bac33f1e650b8c89942fd3f54cf0f6157a7e5322096b13f08f822ed3f649f05f155a7e1bca169d0fca83654b53f0de305f182d8c78e5729fae0587f54b0c20b2d250b5f27ee81a17e2ae4fc2d84129d6c9f850e82632993f17f905fc9bfdaa93f0b61070b5927e1946744ea24fc5a743fc6434f390b82b6c13b66725055a82e6c3cb60add07238291c114622f2ab8fd54dcaade5a630b5a82ad415b61edb2a4682e6c14b6093b045d8356417b16d1f84329cc5a9a3f711f042a9b4341bb61fdb05cd8796c2f0e0b473db75c47e2d3a58cb0ff15847e1bca0afd04af8253c184a621ea70fd187c10da65ad1111936ba8c3f086d3b7a5e87e3d5a0bad0bdb9487c95567d48a90fc2db4983d621f8f509b07c2f6e1761070b5b07e3cda4c1fbe95989cae83f0c010b4e9d49cce9e0a8906448376c17b67ae10f7882e6c3f36095d072082cec1a7677ef84e08f242afdf0c1d072183594e3ea084b0f6985d2c15960c2b0b4d85dd4f51652eaaef7c23a412096defabf1822729bdf690d1b715d7bef41647e2aaf7c30049b5e08bb052d87b6cbddd69ef86008381c160e0b9b0f2d82b6c2cb65eef85448322410e27342bb77c5a2411521f1cb377d73bc176d46ef85d2830a2f5df09e72e7756bbe3d8608830f6185b0c15060e43062195d8af9df79e713c8573be198e0ae72677c7c5cb1dd74ef86008366c3ff625b107205e3be678216c2ac77c285ceedd68efad8b8307a91df0e333df3824caa1df1e890bbd823ec17360a5b06ed87b6c44d1776f848b8345c112e0a972db75edbe954e1fe2adb7c3794a7a677130b4b5cdbe18020adb0f6d82e6c14b60d9b047d8ac6a9adf0de5041291c9aaadf766f36869718cb4c60adb0b6d87b6c17361f9b052d8366c1c7608bb047d936bcc4dd766f86ed85f6c5ae60b9b062d828ec1676177b042d8341cc4df17d905ec879d49c4e1fd5041a83462e8df16973e959b93ac8df7f2f0f5682eb4f35e0b5922d79e8bc152e089704f387c5c1a2e0a170b4b83794184a0803048b9a01c198e222305739dbd4cb5a63ad0bf38350cfb655daf8703832ec9b5f0c010b4e82f648f0e17d8a2d7de82c65e179afa8578379ce15e51af38d7dd0bc2d1151af85869842cec8e0cf519788268418c216d3188087b4c15a27aaf8599832ccb99d6aaf8b6982f4c3da617d30425879cc1a36724eae57c5b4c17a60c330f6985f4c146616eb068d825acd15f1ec32a6785b0ae15f22a91978542bea89a484d35058f822fe5f62fb325593cbade5f494705d353cbe8db60be704f382b9cb65e0a0f366756cbee65e17c7366752cbe8db60cc6b997c20041bca0a9d3317836542ff2562f3667831a414d21ff70f8782a3c131e1777066c9e51c3ec21f450662832dc121e178f06fb9873c3ded562f8f739b33acc5f4fcf2d179b33af45f7547305b568be10020a9d0634829a43fee1f0f0547832dcf28e17772617d50bc1939742f84c490a9aa85f0dab05d585eac3f561ed306e985f4c10660e1b07058322c126608eb06f5901da9f9f0801054e9b33c18d20a690ffb87c3c151e098f20e790f3ceb9d63cfac919373a879f1ea10bc79648cda1a4dcf8f3699d3aeb9f1777066c9973e198a1f450f7b837dc2f1e1ee70fb08243cc39f176d2e735073e1bca0b450412833642eed4ecf854497d9c145956cfb6869648c17cd46cf860085a741b360e0704438390415ba3b410f5a829641af95ccfa66782002d99f610b064e5333ef26e0830ba67d233c193954cf854e9f7cc2fc544cf856d934dc864d58cfbea787b0ad19f16d11a395233e153a17e306d587eac3da6083306358386c1bd61ec33ef985b0ace9f7b2721938322415120c010f4482bc43de222233fd150d3e4446474abea7d845c2d855d4f847d8c724ac9d4d4f8b548b34414e61e7306b987b4c2fa60a330b75859ac2e367e4f05be8b462fc9f2d1925219993adc9f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed306ad8370419661f110418672861bca571f2ab79b4342f521fa90b5a8376c89424016f250f62842d3a571f2ab79b434156a2e20ec50c37942d3a17950fca9718c893e0add06ef82ad41baa5d4f0f3a682862eda5496e050c5f8cadf20dd3048d85c4c183a1f1d054e836ac981a1ed3066187b7415961775180169c863eca7a8ae390c7d3576418721a64f83793f6430a6d0b4b6ec863d421fad449085bac13d61ed30be985b4c1c361eab16b18c9541bca16e70b4b937bd47821f950f8a85a5417f217f920c7634862ef60cfb05cd8796c1b365daef290c20042d120ac306a18f6241072773f317587b842e920c21364f6248702420b770b4b9c6bd2842168918caa988382439621237b604861bca8fc1741087e543e2a169505fc85fe5344271af32079063d0c4196218b44b18854c43500f0ba47188616ca6c0ec310e5085f4431f1d0b448d4242fc59a21854e831dc136e0dd57a109e8fc126a0d430b6882b0c5c3a282d16ea87b743da60cb306a587cac15560831056a8a4d3e84308fb052d8311ced3d94218b44836ac3f561ed30419829cc3d66174905688b33bd043533770106a0862ef608fb05cd8296c1c8e0c471e909da7bc0430c010b4e9187ccb5a9fc105ec820d4ce6d9fc1860085a748c3e65ad76e063f0618020de50b4ea8f0417f20b170bf394cdc1baa0d4332d69285c156a16b52b4f82b0c15ba0e410fc382c0c2d460c191ef168f061802169d111182c5c8c3e65ad06eabb7062fb20bd9250b82ad415422182dae0c36a417522e030b73980ace8ddc5c185be8200ce46ea9c105bb87cdc1b52646ed4e0c7fc4c92e473ec4e0c5a242fc60e250492834942e4a08a705ab85fdc101e1eef048f82c7c2e3e084d6ea0b6b0416fa96c104018327b2d8317ef64a08327c3d5a0bad06db927d4e0e9dac1fe6085fbc193e92c10f5682eb444460db73ea49487b2583c9412521825ac14660c3334cb7f3061bca09b567a085e543f2a1f1505fc85fe4182e0b2f06e782ea5da820d1524cb879bc193e0c0105368888c3ec673a33ac6944841bc674fb21a785e1c3f0e0db705cd87e6c158a167b0f83836bcdeae5f0f06ec73d06193e0a6d11119d634a1be1e6f24cb9b4dc1b6e0da9068a8212c18961ed306e98382c8c3e65ad270f85f6417b263ad06e787da416320b2f0b9c8220cc72ddd4186f283094193ded4184258312c1c961ed306e9820cc18d60e0b06f59137cd5162aa0c2a0c5a24193a1ea904d482ea4118e0ce70ba4725062d12db8105a2828541c2a814106a482d24b9be08c6c0a0e7104186216c705cb85d5c15ae1fd7051b834dd2c821e970bb08339b2c83ba410fa2833143e6e0d5731af8255b748308570f5087cdca43e0b6d379a9cbd41c0e0d0705cd8316c15b617db36869588cb84e09570ba28355b388316890bf1a8105888208ed06768f904b26e0dab0f69830accc2dc441b66782a74182e6c270b69830cc3da60a330b75825ac946df041860085a741aaa1ed704f7a20034083cf810b75837ac3da608330b6987eac7c826997366773e06153a1ec30b6187f7577026ccf34cb85b4c3da608cb06d59b7bb7703b3811f2076e062d1217e351c0823b43f4e17d7058eace061b561ed30b699b09c2e2da3818b4482a742fc6ba810712824941a4a1727045382d5c3eae080f04f78287c123e171f064fbc6042df24c13068a8212c1c961ed30419831ac1bd621c0f8c0c37941b9e6c576b40836dc144a1e6d67408593d0d02ee8126f98fd03dd03081f0fa69c7cb9d030de50bfc9648cda1a8080eb40c36a41a2a084b0f6985b4c868d868184b5828cc8c6dba81cf80833e42df21ef904fc82455b9018a8185738331c122e1f170b4b8225c152e0be70f3695b3ce1ea63ceee40c231c3d42d8815f808285c1bce0ae706638245c3e2e169704f38225c152e0be72b6798f3bb10316e7040085a25be020a3107189fc0be1031e6d387a6c206167608bb05cd8296c1bb61edb396f6020693ea63ceff80cc504abddbf01b99583793be032cf121a367c061002168906f282a742fc6c8014e008384412220d11058885c44158e0bc70f938219c2cce0d67070087d9d6202b901560085b0c2dd60deb0f69820cc1a160c6b070d87eac3cba17130f298e38c3f46089d049382c9c3d4216a906d4837143d8e1e6d33316e406153a17e30409971fc2d8609bd0f2ea280414d5b10186f282a742fc61e9d5e00ae804102617030f6187bac1bd60dd304198226c3f5666ff27859b33c2d520da90f638289416da557f3ebf6e8062fc6f2010b618594c2e26091b4500c374cd485f2018bf185bac1bd61ed304198386c3f5617130f2982c7378031f030faa957cb38038c013bdf9b33b58030a9d2c5f85f8b18036ccf054e85f8c59a236630f39835cc2ca609bd0be9828cc5ac6166b0b8d8f7c43d85c8018fa6a000310030c010b4e82d54134e1f9f062f8797cca7e1fb6c000c20042d1217e3223f8204ca6fe0c310518838c4126216c705cb85d5c3fae0a37069b824042e021f372d3f903fc3d8616eb0f75827ac1bd61ed306e985f4c1066168b063582dac19161feb049987eacd9fe46ff337fc3054193946ff86f283274d1f20da90ff28348c3d2e1f8504ab82894c6be0d56b67fc2a743cba0c9d06d482ea4182a68f90f918241418860ce10bac834d43f7940ff8b818320cef7e0c9d06d582eac3f561ed306e9820cc18d60b4b06f5922fc2d85537fb66782ea4118e5d12bebfc5c0c3d860deb041987eac1639557f86f282a74f4fe17030f6187bacd1f20dd307118348c147a0e0b0693912dc18e20a270f5082a24c6be6d1ebd3fd29fcb4ff08cb3df38332a94ff5c7f0b6190c4c3da60d4b04ea95f8ab8ff0a9d0b7587b4c18560c6b35ef8797288ff57bf0b75837ac3da60833053987eac9f7e0c9d040085a24f6c62cd0a7dfc3274ef7f0ba9067355efe3d8616c32b5f9b33c175273bf06739bd7ae77f61bf21df9fac459a143bf840082404eb7e69bf2b0b836aaeb7f6cdf19a88386c3da60d4b0465922fad37f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edf06eaa0545b2a2c4d1042a85e5538c217d90fb49cd7c10de44970f5287dbcafde17451dc88fe4539a317e30ff98386c1072171338459513c1c160c9d06e985aac2f59c4d1860083794185e17f93d9ba34849a021e750fa887c8446a6b750d868c37943cea08b5065ab2784744208554e3085f637ea34cef308596c5cf9de1edf06179a33d7f425daadba8c32bc7c960d431b8379d4693e6e9e12d8b71d4617521f16c3a8c38fd1ca1fb5184fc87c5b76a3cb5105cd9d3bc106a81510f3a72d461bca169d056d82cec2ef61e750fea820d55aa20add52a8b444417b20c710bca82a235aa30c01048382c1c3f361e5b04038596ce68608acd2a8c30042d3a0a590f3e8d48c1c81d9518b4e9a7bc9d9e0add04389d3bce6de0b9b133082cec17f6e9110b9e830b302a3177b0fbd82e6c3f3674ef0bfd821c41459ce51872687c5b1ca3b451051fbe9436ca3a6510b8b759461b52484d158885c734ca30ba907269338c3e39fa51864f85e3c12be0b3f0f9b87d9c3d9e1ef90426a494364a316b106c891bbb24a32afb230585a5b44a3dc510f698372c1b563f117d10771462fc60e1b1a719f27b58a30de50be29552b18a31ef904fc8379b68a30b59045bb914328a30e4d236d79147a0a209f90b4b7114610021689068482d0411620d810ba485f04d41dc851853985a2cd0f9f051fcc885b7b60a3718f64a074147a72209b5059fafe4340a30b0d06a670146155a1e5b06037fe46d67e1fb6dfc8c37942f1e095f064f87cdc147e1f6706af834fc2e7e951105a282094178a09c505bb859bc2dde0da928cf82df4ac8e0e4d38d79aabc65e1d391859f87d9c147ee5916ec885e3dfb2316df0526b1643bb23095f06f285e3c2dbe0d5f069f85cfdb3220bad041282ddbcb2309ef44e069646e9c678b6e2c8c257d3a2216defcc8c2eb416edb9918f50b664716220ba90726a02442dbe09d77a4882df4a43e087738d7837942fc6086d230f996b4444663ad045788bd5b9221f950f8a85a542ff2872160909063cad3e1fcf0f52b98442e2617870fc387ebc14a60b9b0fcd8268c1c8e1747414882b0c5bd216eac148c2c0c2d0656e705af772469c3e63370fe787ebc8db61ea54b107d246c8deb891043b75246da1a7d2b0bed89884de69c491ae319bcd44446741edc48c30043d12e1a1397a9487cde6a0e07068382e6c18b60adb0bed9b43496465a26c048f4c453a221ead7b88b3c443d2e73375ab073c46d956623ec788dccdca43df7118f9b82dddce226cab361f79c461bca0d2f0bfcb6c4416fa623edd88d72bcd84ddb1196b99b434e5be5c637f8082b6b1623931104268345da6230bad4e8864c4686be16970b738345d3a221ead399b9d1bbba2316832d556744792824a430635859ac3da617d306d5879cd0a81951184da82135dc21a511bbf7839038a23169d045a832d415baf1111e888381bd2230c011e4883904922e0d3af888c3005fc22169ce888c379414760b3b05ec837642ff20d18ff08c5f5417aa3c20ef08c7ab452459e11fd908a48bdc23c5c15ae0b558419eab6e10f56b67843d42c610f308c5f8c45ea2ca2e308ec0455022fa11a99baa0841bca169d0ff18230c1a3ae02132d695a7cde6e1f950b4a85fe42f0e1f87042382e6c3f360c5b07238261c2e8e0dfb06a687cd4900e7a3f0fea820d4b8160add0bc191b3c1686169306519fcdb50231f372faf982dc161a47dcd808c5a0c3e060c836af08379411860d1d3870822f5d7c21f37069785fe51a42bbe1059d87cece2c20b9b062d87cd41b360dfb06a69bcdb77c34ee504d798e3c93e5ebe186f285a74a66ea821701085fe452060a5731c7996b4e6d20add0f9a9c6837bc3169d059d822ec17360a5b07038311c15ba16a3307375787cbc21e972d8b797861bca646f0f9b8295ca66e17f97010767863fe20a1154f07a786968272c0d4f0c7d35fdc1c9e1860085a7543c217d905ec85fa47d423a20d0f0c2cece2c20b9b50307fb86161a5f5f0b41b3b84e6d2aee1ad5c85eab9dc30de571d09f664ae3db6e1ba67bbd85f1c27cdf0bf1832741b561fab0f69820cc1c360deb0b89b868525c18ae187238311c2d260ca3307364b861bcacce105089487dc7425a632b8fafa842ff209af4270834bb99c30de505bb966ac4446e02105fc85fe4136e1eb74270c250c8e6df8e1864e836ac3da60a7306358386c2d361689054e85f8dbec21713263b982dc2e92a7210f2e87b749819df61864182c34a76def61840085a2414620e31048085c05b4c28d610f9b829b4193a0de5054e82eac2f560dd30be987bcc1c1609330639834242dc20815046282b141aae0957354b85fe414ae168304c8832e417ba1ee8c6b0c7a5c1adac660dab0d487c3d2dd561f53082f5db4c2ba610600837942d3a1f3706ea94cdd3f8253fb250b8fcc48c3e750b32d682fe42d6a0ab52b4f8390415ba17870fc3830642d460b9b0fcd8376412761f0706ac87cf4eef6080d2ff3719863e6e7d2b6cd08379374c3096d0f9b769863e6e0a6d22d57a9874342646f05869e82cd99e1ead0f50a7e857f42e061063b87add1a420dd56e30ed1843ce99c61859d822ec17360a5b07038311cdf65b461860085ad4156a3a2117d185f6413060b3b0b9d82e6c3f360d9b057d8356c3df61f070720823d456ee1f3cf030f8e84ae3da06186cd8381c9b5e34811d386fe86b8c268cf148167e86100216891c68ae684b5de16eb0f7582fac3da60dd3051987fcc18d60e0b04d9b4e8419221741041885b4415a20839324585d23a7432d291a628844bc7430c0106f285a742f2a6d0d06ed82f6c2fb64c573b3782e6c3f360c5b059d834ec10b60d0731d682f641542097d06ac6e68699de16e6ecd0db4dcb8c61f95224f6a6862ef60cfb05cd8796c1b360e07065d98eb3c34342df3a4b686878e420a115050bda84e8ddbea1856d87b6c17360a5b06cd8381c117663acfb50c3794153ae4a10b6e9c384197a9ca10bca87e5417f25c63224f826bc3faa5a630b6885b6ce6de351d0fcd821c41832) (ReplayFast.packedGroup 6 0xbe8905a7b31c410ee0a25366782df4d616f7b0df44c37959be20b450fe2828941b8a8208c744c7a851ca1f6899fe18a6436d130b594144baa251ca2095f4e88bf645dc220a112b23a514416edea8986f2830952512080352449d63414da2222c944ee6442d3ea289d2c882df4c23d828986f2833e42df209f9050a85a5c184ac48952448385c1a2edb8138c7a2a042dcda48984dab24c389130e175c4494aadb701b889868b9c8dd3c219889840082a74130208690634829a43cd217c706cb85e5c3fee0a0f0f8782a3c131e0b9d39dbbbc2792121ead768485ddc3d420de543a8bf424196e0dad05d685b14121ef67166f882df43f8a0dc5305b87bdc1beec8510f698222c2fd60a090b82914e42e45fd0986f282895141298f104877b4261bca0b597284a1d44184a860905d6a3c44196de509cc84832dc175a178f2f238243ce5ea758ccc84c3794104af0810bc772427f4121777608485e3c1bca0c257840930bc196dc10986f2a1d44184a4c2f065bbd8242f2a1e6d2e319bcd4a43df6098f36b52449b9e1e6d2e31b1244de6a4c56c304f24c4121dfa0985ac87be4109a4c69065bbc824168a65cec504c7d843dcdf209a97d9ca9415fa178f048785db4b42ecdf0c104ed02414ee16b73a52836dc3d2e17b70f6387be4109aae70da04c5a242fc6d8094404823b43f4e17d706cfb59443e9dd8098b9382d5c3dde164f0f7cab1c310131689054e85f8d97e20c5d05e187f0c12ce09370567833bc14de1ef9042692d9c16fa60b72c2685d241ae2096537c685a2c3d16098b0f698374c2fa6087304e982bcd88a1cbf18400b8fc4150208270f7c821354ee1e3f1c628b77c41c9a5c9f236db3dc410adddf186739591c1c2e084d6638737c78a62a2f104a785ddc104e08570b2782b3c14da85f1dcf8836a5e5e1b9f18426a314418021689054e85a7515e20cf57978991bc16fa60b732d6aa084a66e0dd506f3879d5284209350b5a82ad56ba20e41056e87b4c128216dd0599832cc2dd670e1065eb6f44b99e1f1d046887ca462018af1d978bcbc79f6216b6d978d91bc16fa08c3068eb73c345e31ef94c78a0bc614da8f713333825dbb9e3a821299b996b4de6e750b5028827ec1bf60b9b062d8391c108e3d2130739becc1bc61fcd394f663c6109aca714538bfdc41b520ba94878abec41b6d90f1f0d0b03c59f621ec6e078c385c19ce4d4effb8ee5c50ae2d77105368339d9f62cf7185b087a5b1ee383710f447ddc61b569531246775dc6100287710540a9dc6118e7e0d2c6f61dc610020a9d4eb8859543caa09550be7a8dc4133e0e170fa6b8dc416c217b6f1b8c7fc4c815a371867aaf5c41c2d8371fbd8a99c44d01bd71ad558320d44a19d71f2b895134909a646f0f6985f4c16fa0dab0f399a93bcae3ce710b7385db4f5dd85718b9382d5ce6a5b9718b6287d14198abd317598bccc5a2e20db74738836bba2e3fe7105be9182c3fce16e730e78205bfce39e717298b79c665f66ccecf38c7ab51f62ae718b73b39c665f6460ac738c5db54d61f6718b448336416c20bf3593885fcb4ce30e07068382e6c18b60adb0bed9b43415126a670644729c784e28a71a634abec4196db2718f6985f4cf45e0a730bd59cb9b84e3d7316fd8836a518e2172705ab87bbd58e38d313e3c731c6bd3e646ec638ed1c416c20ce6da38c20042d12b8710540824441a223cb104188231b70e316892a4f8b8c50962544d323787b4c16fa1f7d067e8212cc16e17497fd89dbbc1a29ffb18bd29e85caec5dfb1dc58b5ec42f6eafb18bb6b3ec6ae268fb1a68f83793ef634cf3368697e8baf6384b17a58b96c577621e972f85a9ac56d61bbb1d1d89ac2d97621ec753588349b97638eb105be8a64412d60a3306198dbc5ca61a3b18f52823a5eb626b0b4758b16c45322096b0519830cc6de216e6fad8c20042d120911058882ce3cb630a0b6a588382b8b630de56558a3ac416fa29910635859ac3cd61ed30be9820cc1416084b04058346c3e167d5f0402977bc9ac61f31071199c9415120855201563ac6455236f15cd06dac6100216890518824c4a5bda6b1a4559c39c4d020e07068382e6c18b60adb0bed9e2ab956308010b4485aa4182a2cd10518824c4bbde095725159c39c4d020e07068382e6c18b60adb0bedbb4c3e963088b0645b52c63da60dd306358386c3dd63c30c258c79ccb49e38d0dc58c5a242fc609250b9285c9c16ae1eef0bc49304cf8f2084b06258392c3da60dd30419831ac1c160deb14c89dcfc2d8632813d1b8310c5141d7318b6287d14198abd317998bacc5c6621e6f06db9873c1b5deb31a04587b1c164e5ce706937ccc63d2e095706ab97c2cb9cde331846c88aa46de216e70bb6ae6837a6317b70bd79873c1added318f4b8255cbe16ac50c698da1341495f53186ba825d417aac510ca98cff045321e5318b7397a5c3fcdc5318b4485f8c11da1fa70beb85c3c1b3eb6510fa7724c61bca0b5906128200d0862fc3106f2af0c42f2a1f950b4a82fe414da53375410ab0c41baa3f310f3a830042d3a65ad055a85ad4df660add072085e1c3f0e16a3060c82e6c3f360dd9049d820ec3e0e0d590f9e9ddec141a080d1e717f0c614dafa10de18c29b5d041dc318f63829dc1b6ea430d618c7f8c167608bb2890af78417360a5b0f31a2b83486317b7065ba544308631e890ff187db415da16ed0f76827b410ce1fd70f878287c173e083f0564829b503a2167706d482134161ad9d17be8833d43e2e8fd184fca9b43efa31edf42e887c5ce35e0dd56268bef4537a20caefde8c350ca5aadbd1a89ba188337a30a9d0bf182ee553421e75049aad7443da60b33050585bad0c420813054185e94bab670e105ee832e419223fb5050e8bb8b6ba31689053982b2c185617490bba9fecb0ba30cf9057c85be4fb55d9d1b237833e415f216f90657830bc9dca173b0fcd85fec5afe25670fea9618303a31ff163a8bed443e9ace515fa887c5d76a216b5055a824d43e6a86d1067aa9b47d3c24b412fb061b461bca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdee9052a85974154e1ea7066b85b5c173e0a5f4144b42a3c3d317270fab827bc143e0c1704fca2703bdd308015774832053a21aee9cc44a74439dd309f90673a0123edd30de5457482eb5e0a21ec706bb87edc196e17b706db8265c2cee16e70612827e573218ae98b4e87f8c3eba08dd05018380c12060d03064982a4c2cce1e67051b838dc151e091f042f82f7c127e0d5d05ae8213509d209f9044b613a7765298e904dab65a4112d98e9846fb23a551d31ea143a8723a721d2646f05be8225c65f6d8a8c874c37943cee0a250bb68225c3d42ce7106678200db1527a0b3085aada5aed21f4d79b475da62fc60c6b0b3587b4c2fa616eb068d85b0c3d860c83294985c4b56d3c3694fd0afe844e49f369eeb487b4c1c36c3693a679eae4d15dc36984efa7e844bd2bfa142b4775a6155616eb0b61be5a41a3617d30b35ae5a413be0d434fd0897a4520685699e228ea53f2d35973168c6e5a62f5a74ceecb4f3c4411bd9969f934af9a418621fd768b4b1ea42ec2bc68e8b4c379416b20b610fb087a5c13ae0a2566f86f9a794d20b5905b087d846de216d30f698212dccd21f57059bb39c3ccd3fa69041f8337ce94a82f0fd34f69a4143ece70ed34f39c42fde7c7905a2b37c394d3c7a90bb0bd1a3e4d30c010b4e8355416aa0ad70f6b827bc3f3e165f7d146f1a62d12f4690618839243fae0937465487a5be8d31e8906f29b09c2da60bd3061987b4c2fa60a330b758346c12d6bfa90f6487d5c166e0c572521b2504184a58cf19a887ab45206ffa9a267960437f53f7a92521abea4143e2d18d7d4e3ea42c9e2d18c7d4e27059e21f7a9841f92d9c159e09773a5282df4a43dc7a9f5d4bcea4166e165f066fa9224159deba9861882b5c13aea489042b7cea61802169d7ed48355416aa1ed704f787e7df451fda9860087a241bcac1a9069882cc42e621ec906eb8315cb28e0c2572d4c37942d3a096d32d69d42cfef60add2e05ac6a4156a0ad305569eaac9215b1a98b4e82b74b8160ab56028924338353fea9050fb32a3fd530de557548309592621f5f44546baa61bca08cf05a7b37c4168a1fc5585482894189e16b738d78cbc4c8de0b7d355766aa62d1217d7041b85e7c17be1fdf0fc4831247c820dab0f6985b4c14e66c271b788c60592621f4ef654c2eb59281aca984c7bc2a39953e5910b27632a61bca08570412a22a3a9530de5061287e3bc9530de506128239b89530de505d79332c10aa53caec54eb0a49fb598a985d79332c10aa179529e5622a72a22b990f854c2e75de11b0a9a8c783793a153a0a90426aeca5eb11a0a986f287ab51e5217b705d68257c2d3e0c25397a9d63549118f2986f28209412bea7290b4f828454911a729bd0f9bcd5e102fb29ea489718b76530da905d48385d86520ce71668829cc3ce61ed30be985bac2cd629913bc970ca619ce2cd10539879cc3da617d30b75859ac142e1f175f14a24a4eb16a5290663a1d434a530de5051282a5c15ce0cc77494764a611beb99105a77a4a6112e4d4f5244b78a312530de504e38265c1aee1e770b5b821dcc356dc310612a1d437c534a433bc9778a773224d4ecf14c30042d3a0a5506aa82d54134e0ad70f6b82fbc3f3e0c5f0f2f980fdf4538c290f56ba8a59ce20916f514c353dc4521ff1048bb3c4524521e9ee914db2ad762192298508bfe43c4530de50fdb991bce31e0b7d0f4f8357c184a1ea1250b6b0a619eae9e124f9630a708520917236d87edd73929d1159e4828443d3d8429848b91b6de081b8298b4e87f8c10460c2345c46a0a618021e890420827243cce176705d39bcbc965e09c70bb68331cd99eafc9067a82c351fa1afc98bd385a743e9a0dd5230f996b4942e0ab516b182b742dba70e12eadaaf241c4e0a8360506af261bca17f91f7162f26d99ef68959e4e7444184e16cf06a78333c18ae08cf64c47f7263d121fe306e487c94114a0ca505528329c11ae0bef068f8227c3e921f136ce4ae7243c9df9c9fbb8927cb7393f6893667767261bca0b590612a74443fde080348e482845c3920bb6c8e4e8725c39346db050b68726176e176d366787d35bd91bec984a6bd4c3bd930de56fa4833d5e592cac90f9aa6b2410aa17955d24b4d242fb208350fea9c13c16760b9b446466b26d3dea64945649e8fb95938fd1050b62b27c592169cf964c5a75799269ef5ea4b8b263faa0add045e9c3843e065f5ede64c3794118608550bca94f2da6920a1747e887cd4e09e7a3f041a87f5511920b9b0fad828ec2d761e870ba88346417061eb8c464c30042d3a0d9b07038390415ba1ef1052c82d8cedee1f8d3fdc77d261bca0a17060f8375562921f695ea4821542f2a53cb368b82ebc12de174569a4962ac3ceab461049a82f3c3d4a57ef1dc88d3c539a1d3498b4e85dec11f60b9b052d8381c188e5a9edea4da7bdca927a3f047d833ecef1e0a5b0f2d8311c1976569f05ec795261802169d0b5a82ad415ba0c190b5183904e6de0d9b064482e6c2e5a21b0d8a4c5a75749269ef5324879d45ac60ab5056e85b742d4670e12ead82c0c3e7a17070f8382e6c3f360d9b0b6d8e9c34c930cfb3bc78796c19760dd8dd24c379410aa17950bec832ec69929c60c524c2a7de4938249047385cfc116e0d3f071f8357dd3118249847385cfc116e0d3f071f8357d6d11ac498fdba5e2398930c0106f285a7412d20d690fe387e5c181e0c8f0f50a81253a220d0f04f391b6c156e08250b36b412416fa6ccee824c37641676453f045d681263eeede7104f36012613f209e76fc46fe261baeb788efc4c285c122e0cc7057387c5c112e0a977ac46de2611be0adf4dc465e261aee09970f3b859dd6d1187898b678333c18ae08cf74c466e263ebef588f5c4c5f7c9d768431046762e261bca173f051287a851b1216cf4e8882b7c2eda080304f193d9c148e1e5b04ed9698b9b130afd64a06362689566ccefac4eda25d312094f514485a7c12bebe895cc49527c2f6db98986f2828942eda620cf4c4e744518a2c98986f2a3a243d42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9b984fc85c5d8571d9b9f8dca86e42e2e0ba9072687a8505b1f1b9870baf2e43ec21ea1411c85a7b43738ae97f5cbaae486bdfeb98b44a5ae41a9208c705d487a850472d03906d38209d99729d10cb5ce1ae4182efab9415c8379b0d730ba9515c7eae776529ab90f50b40e335738ae9755cc5db4b42e8238e55cc7db410ce0b9f0f8bb0ae417520e4d515cc7a85c7b1c2b9848aa14e305738ae944e0a22a379738ae905538335c3dde0d9f465c732e63d5aa3d8c65cf42a4129df4b98526a506369730e4d0f50a2f632973a8e9545ca12e41c9ace70c25ce2ba4122e0a970573a63c57312f0b8d45cc3794144ad0b9785cc5b9c109a8698e85ce2ba41c9a9e29734c87a841aeebe68ff9cc30042d3a086904b4835a4178e1fc705cb87e5c101e0e0f0647aece43eee1f8f3caf9ebcc5321bb3985acb94e5a9520de504f38393598921ea10f56b74e42f2a8339055bbea643f1d83398fc78200d61020dd8ee9cc5b64167608bb05cd8296c1bb61edb0fc7b9a64927e0ab6f29cc343c149acf1104f3614e619f216f90f7c827e413ce0ae7060bbc4e4109adb18f89cf84e4154e094f0426b7c63c2730cc70463b18e518a20917054b8339dec72435f068bba064ac8e8a80fb1ce2ba4136a7237531caec653471a639a323837938c730de543a8b68e4184a0de6ed1cc2a5dd4719a398426a0123d47309174574b08e43fae08cf42eca92241a2e1ead0526a01238473dc39411ce2ba4136aa48966f8770e718a2435f068ba17643d5adee8c61cf3f651072a43905d382b7c3ebed928d21cc29353a221ead6c1cb3c44198dd839c3a8aa0e59e220a96d41cec765c7b20de6c41cc7fbd0fb20a4d6988740e63df2c03906d387d84118dc039fbec85b1c2eae0d3704eb87cdc149ae3d9067373f663d3e0a4d4f147df678fb208e105d387fbd0ea2084d734c71f67b7b287d98ff78293529b20a9eedecd0d7de7b20ba7056f8345d17b3e3d943a87cf671fd21fb522af74f661b8e17f74c4478f6715d29968d1ecc7a2515d20b5942ec830c42d920ac70bcb87d5c2dae083743a8b1765cd328cd9067ca65a415cdc5d9872682b9b0bb3b1d9071287c9c2eae1ff706f78387c153e084d734ca536363b38ae943a8a9225b5b26f3521afa2ba5ddb21f6d0bafbeca5ebd1eed9db6c8345d28328ae90f8ba3c436db38ae904fcb87a5b632d2d945748219c1b4efb294a0c76b6715d2dcd904fc8393505b2e1e96d8ca4b65a5b3df194cb464b6715d2086706d3bdec5283182d98fd385c3c1b3e9aa8ee6cc345c149a9419457487c5ce8dd8cd98f44a2ba43d92ffa9062b653663d120de50ff1837243e4a08a505528329c11ae0bef044f87d2419921f1305db828954e321ead6aac82df56cb21ea177ac8200d2cb21feef7acc793d1eb21f61050b63d661bca8ae90ff799bbc4d0236f107038241c2da60bd3061988aa417361f9b0f6985f4c14660bcf0b5d836ec196616eb068d825ac3d8616c32c6782c0c3f06172f06fc87ae42ef21f110fa8820c3aab30de54574ab96419eab659772c87fbc3d42dd1105e7be7243c9e17f946908285cd1de8ae947e89c13d61a21fd5041a831d515d2f2c91281a2323dcb3d229050b6b966183ea6590ff7b59656cb309f9050b75967ccb29659b11f8285bccb36cab050b69966136ab6990f2782844142e09f97ee4bde6540b2c459602c87a943e9a17ad577082aac2d561eab04d5a18843da60dd30be9820cc15060a730ff982b2c18560e0b04f5834cc2eeae520e22cc20041bca0a9d457482f3c2ff28d212c91afb249a021f513d5787b4c2e9624d55ae8681663e9aff98e02cc379515d298a8ffccc3754161a610b3e77a2ba4179ebfa14690b7183ef3360250f6985b4c14e61ff3068585d2c15960c2b06358386c2eead59945cc9eae486258b99d1cc85a4466a22d290f75988ed64a1a39986f2a2ba4179e17f962548269486262459247787bac6d260dd30bb989c5bab331f4d06008379515d20dd50586b8664179e1fd90bfca3484b2461e75268087c843ea2235317f185cbbc333169105d285eb42d561eab04d58374c2fa608330bb985acc1a66271704186da663df21ea1673899bbbcd331ff17d4c87be50d33549f66387ea6715d28899494c829543d4e16d70707837bc173e0a5f6b8c8253b2533e8994b8c87ab5a9321f770b678309c18ae08cf06a782d3de9321ea1638c7d26715d21ea142f8752661bca0c25544c8279d15d29899048b9ebec10060d16cc4cc2b9dc131e899850baa26613f271af484c6226728320bad700c837bd4e319099be0785a23c1338ae9048b8345c152e0cc704f3a9223be338ae9052a87a9c2dae0e0f06f782e7c14bed719d054a64632e339b194024b31234e3380497ee471c6715d28c5179d49591b76338ae96f0876c661b8e9888cd8ce74641c220ac70b538219c1ace0da74574a0c64104e1ea15244a1d4306330b590fb3a2ba43d42be88ce8cec46416b21ef94f14a646517921e970b62902fc10e60c730f6985f4c18d60e1b04f5901eb32338ae90f538335c2dae0b9f052fbd62362338ae96f0c829543d4e0cd70b6b82e7c14beb68904a7778679dd29e295a0ca58642d8e0c277924b92a43d42a828cb0cc379515d2f419750c830c43fae0d377708830943e6dea1986f2ab12504920c250401a8864186e0c3f0f50bae2344338ae95e0cbaa248db60a96de0cc30043d128ae9069882cc42e62173772d47d06610ae8788da0cc2e9c13aebf88ca0cc26d5d031e41986d4824543d8e1fb7065b836dc14ee0ab75d947a067ebd2e3e9400cb80651bd216b704a785ddd60a1e01984348203c1c1e9d10c00cc7be51fd2086905e382e5c101e0e0f663882adb1fd38ae963f4829543d4e16d705cf8297d4511c7e9840082a7515d2cd890634829a43cd20dc70be38365c2f2e17f70507a4fa63e1eaca8f1f4c2eb43d8e1e97065b85edc1b6e0ab746f485adc3df20afd22af637a616b2e5e8faf4c5c3c1b3e62ab7654829dbcbd3e1e97cf482eb4138ef6e8fcf4c2a7515d2) (ReplayFast.packedGroup 4 0x84d5d9470be7d9f2088f06c7b0ae5fe720ba904f37b3e618021e8976bc87e0410820e1104e485b1c2f8e08a70f538319c16ce1767615c8331c17520e4d0f50b83e4174ee8194ebc87d857e01e0f984daa8de4138e08e706f2828942edace710613aa0a4928eb77973a885e9b6ef30cf50b4ea2ba43e9a0dd55410ab0c4cb5a17ad3d1f82aac126a0ab50f6982b742da60a735ae8aaf25c3320e26d1bcc7fc416c29b19061387ab5a93208e6cebcf40e51871ed79d2bc85a9c141e09ef0bcf8597d85729e2907268245b4af30a9d0bf1a2ba542f20c5d052e8270c1a26096770bc8325c17520e4d0f50a65a50ea1e17984fc8325b42f3f8797cdc82135c832f4b9433c82004153a8ae904c0831a414d21e6906e38365c2f2e17f70b87a4fa30cf31ea143a8a29e4154e0cd70f778367dcd3217b6c53ce1d4528f2e2794e3ca0b642e2de279c5748359c118e1ec706d3a922416c20826ce3cf31e42e3ee3d9060b731e768f2d0b9069ba1ae368f316e70673b9a6328f30c31056387d5c106ee69904cb7e1e760f20ac70bcb85b5c106e1737615c82b9c1752b4b8d83cea3a41bca169d0ff1828956b72082306118224c1ace0d3704c785c7c14be1fdf0baeb0ae4152e0ba90726ae0a43d421ead27b3aaee416b21f614a5cb6f6357730c010b67a30e4100663fb0bc38311c148e0b9b052d8796c1b360ddb049d822ec13b60c892e1382a243de2a510dadcfe6e50b72170f0f7382ea41c9ad3d8c2dcf2ae5b371))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa6f9054fb0be41c4a1f270bab87fdc181e0def070f87c7d29b1d9f98f4487f8d15d2c2f906e4838943e4a08a5065282a943e4e0ca70bab8235c3fee0c0f06f782fbc1c3e1f1f044f87d243e26d6f8db7cc285d85f1d6f9d1ec87ab5b3928a48d37cf0be41c4a1f270bab87fdc1bde0e1f0f8fb31c355f3c2f9071287c9c3fee0c0f05f78387c3e3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfdf975fc836a4176e0a25054f7afe61bcac2f959fc8793c184a0a9ed9fcc379585f283f9051282edc109aa6f8c1fcc2a7d85f1fdf9e17caabe56df20e4d0f50b67e43c9e) (ReplayFast.packedGroup 0 0xc2f95b2c8379585f2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scStep1C 6 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scStep1C 8 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 8 1 (by decide)), (sz.scPropC 9 0 (by decide))⟩, ⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 11 2 (by decide)), (sz.scPropC 12 2 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 16 2 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b4 : f 4 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 65, 79, 86, 92, 97, 106, 113, 120, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 4 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h65, h79, h86, h92, h97, h106, h113, h120, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107
