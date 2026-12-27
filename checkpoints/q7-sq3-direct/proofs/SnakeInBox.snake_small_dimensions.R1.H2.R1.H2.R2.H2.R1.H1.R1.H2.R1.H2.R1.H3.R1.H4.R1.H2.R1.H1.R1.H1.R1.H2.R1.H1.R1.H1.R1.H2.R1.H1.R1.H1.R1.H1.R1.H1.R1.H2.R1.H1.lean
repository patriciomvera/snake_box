import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81604190059559036492267526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751)))))) (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119307280507029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698143899)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (leaf 127548389367904913555996806)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633258007)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 47834057990151) (leaf 56630687883271)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 119311039013061) (leaf 128107668906181))) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 122609573945543)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192783)))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 51132995624981))) (.fork (leaf 46734814781461) (.fork (leaf 64327672045637) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65427317907539)) (.fork (leaf 52232641470487) (.fork (leaf 65426781003799) (leaf 65427317907527)))) (.fork (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653084887) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601379020)))) (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332689952801)) (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)))) (.fork (.fork (leaf 147498100659037338227769512) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489)))) (.fork (.fork (leaf 62129856913457) (leaf 62129856716849)) (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 62129722499121))))) (.fork (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816699)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4243773))) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4596271) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4571561)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456913) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4407767) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4588009)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4407803) (leaf 4555259)) (.fork (leaf 4407807) (.fork (leaf 4424193) (leaf 4489729))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 1925155) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))))) (.fork (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x15fd90a900f4603eb03ee81f7e58e642b48f8bd09488cf769b615fd90a9807a407d701f80b1cc8519028d028dc0ad20acf07bda1ed1a7f00b8605c3817100b8a0fb743ed21f61119c0459046f21c391c3c8e1f4380838180e0807482c12a1ca41c8e12e3944557f642a401d940f000f4603eb03ee81f7e58ab453b92a68afec854803b281e001e8c07d607dd03efca88c85962c6381ed1151e054403caa3e797c5eca9c05c3817120dec31b8afec854807a301f581f740fbf255b962c5170e05c62125108ec7f1257f642a401d940f000f4603eb03ee81f7f2bfeafec854807a301f581f740fbf703f57f647a301f581f7e57fe2a2321658b14485c6b13757f642a403d180fac0fba07df96269f17d4fbabfb55fd9170c0b8702e203edd0fb4d88a03da35fd90a90076503c003d180fac0fba07dfcb63a9b615fd91d9c078203d203eb80fc004f802900221cb0e686302c3e09cb43cac2a18afec854803b281e001e8c07d607dd03efe52ed4db0afec854807a301e900fac0fae07dd03efc0fc05817424d1612525c6863903a421c04150c3f7d0388839780ea204a4467bb5fd90a90054c054d81d940f00078207a301f581f740fbf03f0012c01a0c0b9720de9087419ad510a080284a4467bb4db0afec854802a6015380eca0ece03c001e081e8c07a403eb03eb81f740fbf03f00848008b23388050b22379137609ba023203e392d588411453f81c010e023ea34278906f47cf4100509488cf76bfb22a680a9c0ece03c101e901f5c0700072b8104513bca53ea6d857f6476701e080f480fae03f001e551336580a438081d2025c6851a09488cf7432882ff8afec854c054d034181a0e0e660757034d82ba55fd90a90076503c003d180fac0fba07dfca9aabf6213380eb8077807a381e981eb407b02b3912a6aa63410050948d75d440f811140892044a044b812c80eb20eba03b301da40ee0077403ba8257cace4046a2be4a2168af9e8886044383ad91d7c84c902a09548298943b5d0b8a530818e19509908843afa9534544b42cb15eb1150c543b5fbe957d4170c0b8702e215ef118dd5eb61d7c8520046f21c391c3e8701038201d201c8e536c252f906f40ec48ec760e6b7238fa554d4867ba2ff8a6d80eb644cd95e158f808b8605c38171008dc876e476d21c391c3c8e1f4380838180e08073e03a401cf01d1c0739097195e340b6085b16bc52347c0bca17d2181ed36c059b358a8607b4db0167c85b1458fcb42a9b615dac1d7c852005478d2810e1c8e1e470fa40950e020e06038201cf80e90073c0723814058f808c0f69b602e18170e05c403b735d9076d431b80a84576645a71308e3e043b690b88e07eaec00c27458f818b82e04303d160e06200b6355380607233d9ae38860d0307032ec0cbc0cbe067f033fc1dcc0f1e03c801ff8ae425749426501718a5bb4d56ae7084c902b4079511e6e86b546b721a701a7c069e28e522168ae5a280f444301fc50b8ac162ae5207fa6b3781fd90b882a2d68e535cb5ae5c24b861f504f8ae4f0f375407a221818de1fc6170e5725545b054128f30f77918f01fc5a4380c6e1eef0519028d028dc0ad20acfa89556b72b8aa28dc0ad256726ac19599c7ef55b51170e05c402e281718adc857012b6c15c24ae108f162b828f3683c0d6e2ab82211c81ddc84c9adfb56df2b7ea1326b6ec1d601dbe0edb6b37076ca8e522168ade8878c07e703cd9add00a862a9107baab7721e100f2c8fc643f222a1ab26d5948add4d522077756ddab73a80ac110f5b6e0f708f6f477bd66e83bc81eb2b4a41f701f6cd66e0fb30f0e6b37878883ccb59b83cc43f7c1fb6d66e0fdd0bcf078b83fbdacdc3f9ea85c55832b6095b1d1dbc078a03f303f7921b4879a690e01b99a6261ee6128e8cf66a1da15240a9407d45c3d0400460721034133c099f075b83bbc0ef207a207abd32e824d15ab10eb0077903c081e101e2e56722b42a1714aa501e1aa394d6a5428c81468146e05690567d3f8820023039ad22840d04cf0267c1d6e0eef03d103d5c0f58060c2b4a14909131e04c802b4555485c3817100b8d59c6ad088ecf03ea01f981f9c568645c3817100b8c07e46b378fc6a9845431a9843e2f8235155a0110c044223c60ff487fa83f6f28b383db9aca40c6e2b39a2e1c0b8807ee6b268fdba984354e82b4d48e83d421ea90b680b4e2b26a15a0accc8f5703f303feab29548703dcd59890f4407d403ef5652860735969183c0ecf078303f58a61805420f6b56552b2935111a43c05421e7551ca42a102a19407c1508150c51ca5fb789eb2952d55b4a394885a2ae321658110e088611fca1c011c0e8701038201c380e500e5e038c839383d1456222b1b01e680eb40796ac430947467b358ad0bd005e9076f01e281eae07e607fd147383dcc1001ac4c5621420503b9ab12c3b3eaf6d4db0ac42d6070ebd07a2ab1704004607233d9ac18860e065d819781e3c0f77479ba19e118dc06f446f7237bd0d380d3f0350834dc0d8206b4543b536c2afe957e80f242885463713708983009fa426a028fc08b227e82ac5215552f2c1001102e4d78704555f3079d135e07f1225fd434f279566b7c1001181cd5ee44cf0267e90dd5116a6a41001181c8aee02bc030781e0c07d40202810200f6a8796463709f741f1ed5dd4543d5cb8252228fc4a42855502331574d12cc869c04b381ad6ae541ac41afc06f4024f227e968368478026a1e9d93f08f9f84a3a12b9a39e89176c0d53b42ae021f501fac07e142e2d27084a3a1291ab3ca7e94221100280e008e075fea0ff48aade478c2ac181c040e083f8926bc108ec4054870e038c8127912769e8a2ad08259912ce04ae54420fa1d12fd087e128e897a2ac104aeaacca3b980fe28f774637b6039fea0ff48aade478c2ac98fdbc7b7431b863862a8a6a6a03cbd1336557e2abb4b5fa8f68794a9b60110047f2887b038021c040e1cdbaa0b8b50be0948896704b32119aa90c1b451b4c869c069f034dc0dd006c00f1c5541837221b990d380d3e069b81ba00d8155061e9c85c5a889098f026401324aace879a6a9453b4aab121f500fbc07946a94478caaaa2303919ec8cbb032f03b981e3c1099435aa1a700de851ca4677a31b9407c251da394885a2aa2a221808843fd21fea012b90d6a869c06bf0c9d0a61085c580d5079203ad01dd80f2d2a6a10b427d6427e227e90e00d511038083dfd0e1cd0960aea0768078381e940faa0fcf03f6154b1099205690797354a2a2455238a890d52707972221a8e542a18a394885a044381ed918dd5352147e9486170e05c42a22935951a7c06a806b7035d80d9c06d006d301b980de00de6037d550d820023039139c09cf9fc351dd1b33013f113f4d4fa2a8134764a9fa856a6a7db477a8eac251d095c891705f79401db56423d8a3b27b6aa3b41002181c8cf66a780fa7509cc04e9033e01938183e86190cb504005b5a0ab0d1afc8d7f436021b050d380d3b069f034fc1a6e06c206cb81be00d8a0da606b38dc0c6dc2d1db048b015a9126e88f702928103909d014ca0800cd6566bc1370898300d3e024f224ed09f889fa437d020bc084a4d6c081d04014607a133809a409a603ae03aec0ef0077a07a381e981eb654b1079db523d0b2c0c6e02a1011a8956e4c2368d504f82a47a1658a9468a770547815181e4c87a05f1532a707efa0b8702e24a5f82522869c0a4009ff43912391d0e02070407178387c3d143e2a45c302e1c0b88047047ab21ea508cc358b12cd3f6f1e9f04014607a14640a340a370567951b9099c04d204d30269c0eb80ebb03bc01de81e8e07a607ad83ced1e7cbd2a2a3a03d3d0b8a54264547bd948443827fd0ae447c045c381711ec5551a50ecc07d407b3b48723c6551951d740f3a690f543caa3023b3c0ed207b56985543e8200a1291a6d8544a440f8112408940775075f21d81a89a544e44438f8bd170c08de438724cc50d25512476bc15c87a1a3f6f1daf53f8a39505c57c5f07e242e2d2a39fb787d8a8ee9e38875b81e8a92a43e3914b6852e44df090f83d301f5aa18c3ade92a41001a8648816022283b59a8688a37a8675315290e075e9f17a1da41e0d4c3a0b2d509a0992056903ad03cb80f24079403cd03c9a9845501ca836541d2a0281ed41e740ef603af03d9e39bc13380f4cfdbe146e5413426701d700ef00f4703d313f80793550450fa949c208008c0e694022678133e0eb7075d03bbc0ef207a2a65f0f5703f353b0aa01a1f523c641001a7fe840a040b3f6fa92a0fdbd0aea0769078303f38a4b34c32a748859602e294fb8a7d284ce07a381e981eb407b07c5f054807a301f581f740fbf7c5f53a9443d021fc088453d529f0a1fb00ffd4f42a7b4857503b403c1c0f4a07d507e7d283a9e822f3c0f5807dc07e73e2f875d01d980ed2077003ba3e2fa9e521de40f020784078b81e41f17c1005082287004703a1c040e08070e038c87a28a7660c0e467b34ee50c1a065e065f03b9a9d7cff487fa8479123c614952937c3fe9fec43d5c0fcc0ffa140d3cf6878f03cdd1f0eb630518f09fa03fd41ed41e7407b907bb83d9df17cc3e8a71207b603da83ce81e7607b403dc83db90f628ebe077b81ee81ece23f943802381d0e020704038701c643d143e2f45c3817100f70a7e81edf04014443880c810f4087f10158869c1dac0fde03ec03b5c1f5e0fdf03c283d38082287004703a1c040e08070e038c87a28a5028b8702e2081f40fdca5211fb70c0f467ba1848184c0c7a063d818f818fc0684034281dc40ee4078d03c701eb81f7607e907fb83ffc3d6c535642b4be2fa9845312a9a8a3d5c0fcc0ffa90e1094769a6a12b01dccf5c2181c8cf6699da18340c1c0cff03ba03c780f600fbf1516a31b81eeed1ca6005211101e6e8a86644d0400460734cb5081a04ce04cf0267c1d740eef03bc81e881e8c07a503d6530da992a3bfc0f0207d403ee14c987faa3d9e18dcaa2a0800894769892103008e408e603ac81de00f000f07078b01e341e3e3e2e03bb34c5109f0dfb2a54e3bda1a7cd0767c5e876903d301f581f9d49fe0c19490aa6145308a4ff05c5290e07e1820022638131e04c80264815a0a5f28769078301f58080a040803cb3472910b4435a09488cf7695834b711534054e03c0079510d6a8d6e435c21a701a7c06a1037881ba81bee0a3f0f1c07e886f26207b5a3303edd0fb4864907bda2339574c216a8e5410050948d2b40f2a21ad51adc86b8434e034f80d420d7e037881a780dd40df70f1c07e8840f6865c5a330192418fe3423442d095f4a39484490225022581dae876043b7228e835ce870e470f21c041c0c0e570394a01583ac81dd9a39488867f894a9a423901d640f000f1603c683c7c1dec877645478fdb9fe143ad8510b472a0aea076a078383eb87c5e898e0264815a03ca88f2e435aa35b90d70869c069f01a841afc06f10375037dca51807b6422151ca8f1c0de4c196e865c5a3307e880c923423442d3d6b83db31cdd01943f7e93fc31bde7b41001181cd26f1f17a2bb815de0c1703daa28dc0a840c6e225d07de10dc8d1cb894b526719ed04f8292c94415a4d23cf6625843ce93d7ad70200fcd700668686d8436d21a701a7c06f80373037980c0a8606432e232dd1a4e804a0a340acf2882af8bd110f1e4608008c0e420681338133c099f075d03bbc0ef20f4603d281eb00c185242451b83ce9a394885aa473521b28e5221684ff6b12205430ccfd550444ba80710cf6428d02b3c4ff6b23d04438c4885606ab01599fa3d390d2252240302a18197ab28688037c2fef50d3832757c3106e4437321a701a7c06b5036d320582e283d39110f472a09f00a3728f7a2e1c0b8a07aa47a73472910b4088611fca1e490e048e0742a0838180e083274438f01c641afc86c04360a7a280d380d3e069f81ad40dcc0d67049da1224128e84a442470245c0f4284ae44b38a20012cc8c0742330157950c4150818dd47960ec80eff03ea01f781ece8a3728f221e698d616ad954109f68368a36990d380d3e0374078e26b2c1505b4d4375d6c6afa460ab4db86082c229a128e8cf644b782a9e6bcc251d19ecd0120603a1a5409822aea1b8cd79aa1de8c074f1a9e38834e4f978252233dda20a8bcf05eb817b01dbe0f1603c601eb00fb80fce03f401ff00ffc0ffe02589459d0b2c519803dd3466495345193454794678a2ae853e02a001f490f98be2f45c302e1c0b8807f843fa21480133613b728b0811c5594088ae6aff051904cd84edc35da4d180fe94a9aa32b0a3706370150a887c13e0a2fc0f36454312a70a2ae8519028d015981f0cc7c045c302e1c0b88065803fc21fd1924208ce022c81f3111bc854633cd0a8f28b7145c0a2ae8519028d0f8bd1f0cb1d205c302e1c0b8820d11a9d3e6f82a0145983e6418c00b3c0b3b1c5a217100fe8899b6b113f6f1fbf3e2f42e201fd10a40099ba271040143912391d0e02070403800387c08e0847142322992a8a0218c018dc10fd431b01ee90dd086ea47efa1a701a7c06e406b701be83ca8363442e201fd10a40272e079b2f8690b892976953436eb211d8fe248494381f45c38171689b426e8204a6bb6080089474607233d96efa4d6f2570b20fd0cf80cdb05f701bd10dea8c07544101a701a7650120257235dc1b5c0dc60374037f81b3606ec02b5298d055c04fbf434b21039183e8b9a02e60329895720c3744db0554827c12a686dd6423b1fc4909286ca837ec45c38171a57fc251d19eccab32854a17a00bd205ea034003b780f140f5703f303fe8129e04aa03dcaff61146e0c6e02a101658a1d884c926b2a78ac603d43106eda132f5e7b2301d0de886f545c382b380d380d3b06af81b201b5c0dc606af036580dc450d3433802efd0bbc8490260fa13a42c741001181c8522286423378183ed0aa43328f658080408ff174f040045dfa1779084c12460dd086e9434e034ec0d5c06d5037081b900de806b006d78371c8ba08b4e0aba810010cf2867a460322e1c19bc0cce0332942a9080405824f87049150e50947467b33f7d0a92054a054b01d901dfe078103d101f500faa0fbb03ef03ef81ecec78c451b831b80a84059617c901e51a116508e03eca1711e7b540dc0b92508a1f6d05c65e89099b2830a15c415ae056e02a282a385374103143e721f190e1c8e1e4380838181cae072928360f50d0de88dee434e034fc1a6e0d9703608d96909cc0f7a422cd036820021ba10dd28dd7434e034ec0d420d7e036501b300d409102a0b086e8434e01bd00cf2867a466701f19a06af4b2265e86f446f721a701a7e0d3706cb81b04a09285240c5e223f848780a3f184707ce820021f19a06a07ce5b2d219c009cc04e80533a3de9081c8489028f06b9d082431ae038721c0661842e1de7b42339b7e433dd147e2ada022c92ae9a042ccb94387238790e2084810380838180e0c5010471d81d500e3807340697b7198200a28fc08b24aba68022c6b81c3c8e1f4240838180e08070a038b012810929401a128eb77119ed0cf74387238790e020e0603aa01c700d0c8be63c6505ee180f041142c21e31825221164147e3698156d12ae97cb829ba1b7410c7812cc870e470f211980e020e06071d81c280e784fef456b37088607a96cd5276a4cf02c202498987425424613a94915320b54145bd824fde9eca5a060fcd8e5a9ec303919eccfb84306832ec0cbc0cbe077303c780c120c1607bba31b80a840cef437a21bd50d380d3b035a836b81b8c06d60371079506c06aa2d42cb02e1c0b884fbc45f782efd0bbc891e0b1d0400484ca9f1d17fe932608008c0e6795215d40aec0aee02bc030781d9e0f0603c201fa41fae040502040305c0f6a8a370637015089f3007e142e28cd0d0db086da434e034f80d6a06f80373079512b94165a7ca433d90df020d56be74f8207e3217104caa4f841fe8233d9131e04c80f2a281ed200ab3f2034e0fef50de8a6ca8a24a1cf3ca94f7844c7813203ca89005435c21a700d4206f406fbc83fa7b9a331c0bdc067a5a3f05d28252233d99e5c0681437c21be51bee869c069d81a841a8e0d7e037081b900de80dc7035c019e50cf4866c0331033381f1e9f7845c302e1c0b8c07e4433803e7d150e4f4245ff88319174c8967023c023d80f2c843804cd827e909f884d402728dce90e020e2f13d5293784a3a301d177c8bde0244812b96bca0796421c0266c998e04fc4272829d90e6287324380838181c6e071863510cdb05f709df14f1c19e608008c0e678d22678133e0f3a451b831b80a8437a246bf21b050d380d3f037c037ba41fc1001128ecdcf420481118111c088f03ac01da00ee20ee7040301018094c04a803af2ff49146e0c6e02a10165879ec8c0e45c302e1c0b8805c6076da1db19d8284c902b202b380c0206021fbe810e09b844dc6276e93b296efa483f437a21bd51bdc869c069d834fc0dd00dfe06af01b580dc406c11570027e9183ecdd7030d01361b8dc3039198e067a437a21bd51bdc869c069d834fc1abe06e806fd01b047ae204fc460fa13a40c5206286e350c0e467b302710d0286f8434e035f80de8376b09f9423b21250fdf498784d7805cb8303919ecce25424d13ab50de28de6434e034f80dd006f8037b0f95d6b4cac0e181c8c0f467b337186efa4e2f241fa1bd10dea8dee434e034ec1a7e06c606d701ba01bb40dde06ff035e80dac06e20376037e80d824e650340a17b8198e3f390603a1164147e29ba18d70f9704286ce7702c10307d0bac8c46047d0309d0ec284dc030e018780aaa09f6450f2273c554488ce1d7f0c0e4607a18200c2806401eb8a309d0cb48562058f819390a228b3e457b81749186e85da027c893b86072303d19ec867c10698336c17dc0ebf4603a1478119c29ba18d70f9704286ce46271aa11640c100614046f21638184e870e42f0a2c7c18b40701024482cf90b08cf8e181c8c0f67188307d188c2ae043250309d0ac40b070507a96f50b1205de431522e6c09f2127a181c8c1f606a0192832d426b80c84142617fc05d805e723a1d0e8887010382038bc1c3e1e8a9575075a421c0266c9b844dc61bbe920fd0de886f546f721a701a760d3f06af835ec0d8c0d9e0374035781af406e20360827e909f884d402729378c9bac0ebf428f023386b2aa9ba1b7401c391c3c87104380838180e0c0e5703aa01ca40e684df204edadbcd15ac0ad7056d81165a32c3039188c0cde0627013a40c52065a476321244157605e1428c22fb80ca0050555550c0e467b223fd0a4c04d5026c015a9183e90b910ec219690cf903527c8a303a181c89cf10698307d8138861a061b3e3882002251d9b5e88e60473811d41dec8c6e02a14db786e32371d0d380d3b9b170c0e46f3234f80d8006f604fd213f10cf48679430d018a1279c33d94f24377d0340b20fd0bdc0cc7125e86f5a54d1346509340a86254e136799b268ef7451b831b89acabf8926bc034f81bcc06fa26b631769fb783db918dc0a3726b2afe249af00d3e06f301be89ad8d8120b2c4d641bf6308ec7f1205c426bc129766c441bd00dd206f97ec70947467b335f4095cb77d048b82fbc12748c0745cd817b9a3ecddf419ec8bde20e58a5dc603c1ac51acc86b4434e034f80d4206e8037c0379a6b3434dd0d3806f1069ba1a810d3806a1037a0375dfb1c37bdfb1c1a797c5c14640a340a370563815980f6287b607bb01ef09ab286587c5f0947467b22e5c74a6c9211ca102e18170e05c4065781ec90f708f6f42aa823387cb829ba18d701164554408de43872387d0e020704072b81cc40e884d2b07b3330e50de886f5434e034ec0d6a06c806cb81be01bf405211f1c81a057dc841d5119e84ae8200a303d17fc0abb054393474944ca14342c202c1c179c84114613a339d572c303d95680c27427129b3a68b217108960f3da9824846a268723bdd146e0c6e02a10d952612530a50b2c4ca8453b82b3c0a7c054002a10dfb167e607b603de03c9d1ede8f6643d922e18170e099b02f201ee1998e0459266f0f5b80f62a9ba18d7040c5119c070e470f21c410e020e0603830385c1c5e0e3b03aa01c280e3807341b8ca15c00948ccb944af4c5e82522287c9972895e024081558147e4aba63e82c6b86dd0070e470f214100e020e060b7621cf81d1e072902708789d16b6dd520ad80adb0818a1c391c3c87104380838180e0c0e2f071d81d500e3807346e3304a4451f92ae955b4369818d70dba00e1c8e1f44b321c040e080466070b838ec0ea80716989d4c8f487ea18c40dd086e9437521a701a760d3e1bff21b440dc806f406d78371c1adc06fa05c38196095c2c2e245f70336c180e8b9a0cf14c8c1bf622e1e643433d9158e05661f17a32bc0cab257e128e8c0e467b2dfb18476424a1fc48ddf495c2c83f433e02fb819b606f4437aa301d0d380d3b05ef01aa41aee0dae06e301ba01bbc0dfe06cd81bb0095c855c02b52ab800d2cc2e2460fa326817343f33255c8fcc82aa4100598b2041142c80125261ec303d0b0804801aa091f41083c8c2745f30138413ce2ab0467104a444b3210050abc0926149dafead09408bfa02ac0323c0a1a8a1e42822107008229f8504f3042c836232d20362d30cc607c19e90cf286650663819b819be9436163e0b3f462b05c28200a1045107c046402c81307d09cacf8e7ede0f6e451b831b80a8437ec611d909287f120b8795ff0400437a237b90d380d3f069b81b04daa435f90d82869c069f81ba00df0fdd27c5e84014607a2e18170e05c502e312d900f6c0f7603de03bdc1edc8f2747b7a1ee113364bb7440f01610115c4bbd25f3215c415ae356454dd040c520f68b1f0613a1c391c3c861e030e01c041c0c1e7b4385016f816f4041e449f0120149dc1291181ecb41424492f290c604bcd428c814686ac8a9ba0818b2cd44a1287b1458f8309d0e1cb4474467018700e0209870f3da2ded28b508ec84943f89978f37b542d121201aae4ab890b12377d241fb2b850de88bee066d81a701b8c178614ee054003d932cc1120c0b1f6ae70401658cb2eb114ee053e02a003d990f64b578424a0120514f4100509488b9725c312e250a32051a25af0f970635c1031556a87ba10f6284591311210450e1c8e1e4467016400924070107030c6d455440b3e44b321cf81d1e3754471f8d0fc09740b5a143d423b21250fe265b7410050948857102b7024f896bc3e5c18d7040c555aa04114387238790b200492038083818167c8966439f03a3c6ea8871c022c317ea5b5a18c0147ef8a60802cb650208a1640092a0a3f96590a3f635d0a370637015088476424a1fc4caff8200a303d19ee903158d70d6850e1c841142a281c04164c0464024a81d081d0c0ea619f1a2e5855928bc6462f01a6033ac1a701a7606e8037c01bc80deafd8e0c3869da0948cadc6581a128909000701038b238bc0e080966470f81198237493fd08cc04640eb68d11d284c40f5120c09c70d3b37b58200a303d17fc35fa58d7040c50822870e4232012483a8287010623031580e7c0e8f2052017096af32b8608028c0f6570010450b2004642581a1c041c2e07482584215c46bf4be5c1fc582cf91876309e09448e2e438301ce8958616860e1c07140818a15c425141001128eb77d241fa1bd11bdc869c069f834dc0d520d7706bd837181bbc0dfe036092b8517dc0cdb0603a2f78095c855c034b2ab804c680c9a02072fccc13b692ba953e33da0e00b1ae4380815c4e0ac1005181e84a1438a21c550e2c8e2e4380838180e080706038001d200e140e1f039d040c5428685712561a2c7c0b200c274208a22b9aa6c1005181e8b3e461d81610184e8411462d01190ea4428fdb4ec19088628de360b880a370637347292e60c0f8200a129109f04a384208011c808ec08ee047781d600ef2078103c203c5c0f1c079003c892a807ede1e1a0b2d2a7a854e1a06147c0b97952f051c02e333da82b4015a47f12795295124a8a0787a171079ec90fd437421ba90d380d3e0372035b83ca8f8d6169d29de14ee0a8f02a3015101ddc877e477f213248f80bec9047d017181274bf0c5f72214c40aa2428631794a58252e01df90a804a6a428d015a41df4be2f422c81724170e353a0f133f7d1fc487950879c8b8702e301e2594be0eee44cd8d2d1b4ed06f4843ac1cb83cf09ba02aa8296943aa140a0c6012e35e5c21d210e92874a45c302e1c0b8c0701070301c100f12870e039401cc81c9c04590d76a2379131c0ada04cd82338410a8eee477d213f8150c051a0537906f477f51ad90a32051a051b014700ad20ac702b302b3c91988b8605c3817100b8a065806578195491c5287217fc0b3f42d122c785e74303d137608b702802287913be96fa181ec9ab07a703f781dac0faf03f801fc80f0a07e107bfa3f6d0fdca07d03f8811647e34324e18d70aa8811bc870e470f2387d0e020e0603820385c1c5e0726072b81cf80ea8070a038901c700e6c073c03a901c580e88074e0f451275593c00f2f64f29279915ae056e2474ad2e513fc0c9f4b4549e24349041204dd81619ffdc10057f501046080284a445478c7b97ee42a7b0208a44647f2a09665fc8335285ff126e81e5e8a8f18f7326f00bcc377d04a3212894fa82ae3641fa11e0091207c9433801bd1199c069c1c1b2365c09a805354272969f867bae141ad0c303d19eec9af249081f25137405551e91a28790d1c0c3e19ad054602a201f2591ea1f42181e8cf764a7126100f8807c043e0b23107ed2b737022c8f9707e34324e18d706bb56dd00ae6056b815b8151e21434387238791c3e85040380838180e08075403ab01ca40e880a164286ac7c509bc0c8f1aa38c27a4aa02e5c92ca48c324620fda56e6e356b056b815180a884977247f07998607a2ff8119c1ae743872387d0e020704038001d201c8e07442474a2f3808ac107b42d0a1615265433d919740f5f07df03f5c1ff6377d241fa1bd10dea869c069d837f81bf43e391f5c0f58c340d253d1fdc8ff664a422a3e159d230e4a44303d19ee8c7a063d818f83ed21fd69270079843cca1e7008b23e5c1f8d0c938635c08ce058f123107be8a9b1046f22b5e4874303d19eec915465d019800cc20ee7078f83d7c1f7c0fd707fd83fb91fec84590467023791c3c8e06072f924644fce0f9b447d033387d9218bc433d224e97d4285317e19054602a203e6d91ea3e9e9188356b1fb4adcdc15ae054602a2490b838722cfd0e0323c2921288ce91fd047043872387d0e020704038001d201c8e48fe458f123c059fc1fe80fa28f96476d81e201fde07e407db01ea87d9208fa1f86262f10a6224ea0802c8e9440f016100b0a204350d9b54b8200a303d0822b4b944ef0327c2b0a140208028c0f467ba15e415ec0f7e43f2a3f1d0fc488ce022c9091d11bc870e470f21c041c0c0e2f039e07a280b628d1f7b0346eb2463215d40f4a07d507e7be2fa3e5a165a44ec15c9e7bc2a3c1336483858e9122dd25c6ae4342cf03a5d09fc0e0f0812bd17939388c250e448e464380838180e000e17072b81c286a808b3a059b922a1137643ea0802841144ef0231c08589656446da868028c48492028aa19e82002303990e48576057702bbc0af00c1e076783c180fa807e603f483f5c080a040803df30fa487d0487803cb31d2456028662066703e3d0a8c09ba02aa8f3dc7a463d161adfa1f910dc8b23b034e35f385478266c7a2c07e45c158e1c641fd21bd1eae45cc21b5040044a3b21a490ca881704ab3e2f82002251d081404ac7c5f48212430a3d7c1f7cf8be9068485e43d73e2f82002303919ecbe2f44cf813440f3c879245478266c734e3d1603d421ea98de421c0437221b950d380d3b035a81be01bfc0dfa02fb120ec907e86540657114bc7c721a0619ec8679433d2336dc34418c05c869b5270e5159209db88c2527928742128e8cf6454b02a5c0f440fbb025483de90f288a8f04cd8f4f0734e2e430280a1f652b2485e5169d3cb884a3a33d990128a9603d103eec1f7c0f7a5d29a18c018ce10fd5018a1ba117b6069c03eca1af00d9405c91f3c215180f8c8cce6135040044a3b1f748f8087ae07af81010101e079e5e7b8e69c0f50c6f21e8b01ea94380a12c037221b950dcc869c069d834f80d5206b506db836fc1b8c0dde037c01b781bf406a506b301b68678a843902fc017e4667e849e5919012b90b6ac75e0a8847c0420021010101e07a154c711f490d380d47021ca7d7835a8365d1d84129108b21aed4387293a470f4ff487fa83fd823cea2a3c0a8c054423c891e308f6a0f4e1e7b243f5406286e8437529f390d380d3e0372035b80df4a0de08008c0e467b2fdbd0c6c099e04cf813440f248f3f43d0aa85d0cc83fbc0340a1be10df28df7434e034ec0d4206ca036601ae19ddd1e448f308fbb07df11cda3c6d1e508f248f5f1fb787f283d70fdbc3f851caa3c6c1f500fc2b12323913343a3c521e887ede3ebe8f0e07921fb78f2f8200230398e8e899e026883d390f3c86361322058a81e7e89ba02aa91d240cf4866206638f48c8ec696ad437221b950dccb23b034e034ec1a7c06a906db836fc1b8c0dde037c037e80d4a06da678b07a8422c91d453d148e2f438ca1c690e020704038301c880e500e5e07038396c1c9e27e75fa50a479aca8236d0f5488ba0fab21b916476069c41d906f4530506f69fb78f3d90c6010fd5018a846c424006e8437521a701a7c06e406b70f8d4681c20c47cdf284579ed049a23952251d19ec8a96054b81e880fa8094e0254833ec0cfcf65e08008c0e638c215d815dc07e1589182cb90db086da46db21a701a7c0d3f06ef01be01bdc3d4c0cf3099b237f11c441e9c0f7f5c5a218c18f741001181cbf6f431b0267809a207a843cf258a808b20f3f44dd05a7d13be17425eaf264d5161c178b452346f2237ca18c00c6c31ee1eff040046072e2d12d5a899e02688c855c42c1bd10dec869c069f01b980c0cb33e0c0b0c0e467b218340c1c0cba065d81978197e0cfe067f83b981e3c07ec07ff818241f0e8678437a21bd50dec8def434e034ec1a7c06a1069b81ad41b2e0d7a06cb01b980d68309a0303218151f34854604dd11af40fe2b1b7079ba266c2d3e84e50277244684a3af3dc734e10250d7381fd9464e1fea181c8cf660bba16588ca2860d0307032e81976065e065f033f819fe0ee6078f01fb01ffe0c162338119c909340a8f1bdc8a8b50c60052004cd91a1c0ff485c8137601fd92d5a8bdb0372a1b991a760d3e037101bd8174e8678423c014f80a800fa65bd48f9a82522e0ac0cf0853e02a003e991f34acbd13cc07d7d0bec06e4526821a7009120d5f06e3012814448048110c70491879ba1325504c2e18170e05c403fd21fd9536205201f89afc68635c3e5c14dd0c98014ee057205478850d1f349288479ba387d0cf08704037aa1d101a7631f1437102c78167e88fa54a1040044a3b17688bb8462a2316118c9102c04ac077382018080c462845c302e1c0b8805c6076da1db1536205201f89ac98014ee22a943b0a13247d923f7d021c823e824f410017faa45b9420603c7c8bc6fdba1d6e0eef8b7307680783c5b982002251d8bc8844604470223c089004ac077382018080c45f9424d02a3c7c5e898e02b2015a08476052005cb8f3d90c6010fd437421ba50d380d3b06dd836380dc0212022ff83b6d7e221ae713e423afd17b60a26432921dc8fd283afd8bf485e408a5a7c88ac9230983ad21324150c3e30611d8fdf40c620c67087eac5c40dd48439069f014807c5c86fa1ad2023e840e28edb593007619feabe37853b82a3c0a8c0776477da13247d92f4c60ee2078d8b730947467b217a00bd20f5703f303f3c1fee0ffb22e703f9d0b8917368b900c06437221a700dd010fd79ed0b8605c383fbd0a4029b119300fc4d1f2e8a8f03cd21324180e86e6469f03339f2bc1001181cbfd522aca2638131e04c80264813280ac805680f2a21ad50d6c8d6e435c21a701a760d3e0350835380d5c0dbb037081bc40d540d8e06ff81ba81bee459142e2018088afe857602bc010140ba48ba6466708ffa2bb9161d8b1833f322beb40582ba81fa41fae079662bc8fc6a2bfa15d40fd20fd703f221e591f8c85c884fd33f31fc4a1e941ebe079243d422a3c0a40e69e08008c0e62b0115946f2c899f026801e940f5c0f5f040781e490f5484600547814800a223d160f3d04004607215d815de040565510cf6525028749190c06520340af861217c1001181cc3af2287b1459133e04d003d281eb81ebe040404079145d8a9405c80f550cf642da0928143908c86037221b991b9c869c069f034fc147c06b5036301be01bfc06a506f381a050c9805f819d8032dd0f3c863022978ced03c94251d09488a8f18e908c25464807224380838ec0e620e8f0878a179019b60696455b015700f4284ae42770259c12cc892602329cf882e487a8a2861144c89650f3a0b901f92425844b1156f3fb8a250216d089fa04004607284b08a00857602bc112b8196e864c067b2e1c487d01a06680a346a5a072031820023039081a099e04cf813400f4a07ae07af81828899a079245479135889b8a1c85fdc2fee87f9286e4431801a70147c31d2109001b18464833b003cf28c250e448701038035938fafa1b9546448d3b037701414322c33d90cf83fb803d429d110c602a821ffca159625d484b03eacb82b1c3881b910dca86e6434e034ec1a7c06a906db836fc1b8c0dde06fd01a940db405f6678b0cf6530081819413e06e6432e234f81a1edffe68e4c4ae087ea78d5f1ac1001181c857502bb02bb815de05780202810221f4c373967d60d3f1fe58379c65bc1001181ca64421f325ab517b606e44372a1b991b9c8dcf434e034ec1a7c0d3f035081aa40d6a06c606cb836b81b6e0dbf06e301ba01bbc06f806a781b141b2c0d9b036f01b881bf406a5036d01bd81ab606d4222b22a1888d2423b42ba815d815dc0aef02bc0101408100c1721f490fa0196eb3eb7f970400460721034133c04d103d281eb81ebe33bb19e2a169088aea6555ebb218c008980a3e1e7bc43294bb8cf682002303919ecc3f802d210fe5133c099f0268013440f4a07ae07af81010101e060c03d521e490874058e05479106c0a40099b2218910d80d02bffa43180c9fc0f3c8c9a676126555ebb218c00898212008e30565029f015000f428f3f621523219f1cc129119ec8681620fa18c0597a43fe193f825990f3c897a7ed133eb03cf226e8204a6b9e128e84a4467b2de8408d8a881444f828f863a404ae5192025e80980045e04bd825fc12cca871433e110110c600cb7434885e1a1ff015a90a64055443d0a14918b4414f80a8007a1479fa1205bd4c43f5a3941001128e8c0e42bb02bbc0af0040510f521749174c85aa432203338096837a008a306306be505ee0663a4b6820023039879433f321e72267809a207a507af81ea10f54c283429002a1864c00f3f4667023e80a5286ca46cb21a701a7606e53ecb0947467b2e2d17c4c43f608008c0e42ba815d815dc0aef02bc030780fd20fd70202810201f8c87e454d8814806be432601f89a3e3d14ee0a8f0667019e90f2c86f5447d24d2820021005181c8c0f45c302e1c0b8805c621be215d40aec057803f483f5c1f8c87e454d8814807cb8326019270c6b87e343f1347c7a850d14ee0572054784a210f2c870e470fa1c040e080e1703a20c7c5163c0b3f42c202c1c199c08fa0208a309d0ba884640279010b1849e1b8a080289474607acfcc84f64283029010b9514ee0ac602b2814f80a8042f842bc815e815ec0f2e47e3a1f950f90899b1f2e02cfd0c60431321a2a17b8198e434e1f1ca886c0df88dfa432d21a701a760649035a81b94180e85f505f782df9095c8967863d04a4463f8155408b209ba0d76a2879557e895e4bbf0400467b21a050df086f9437d237d90d380d3b069f034fc0d7206e40378836380d3c0d87218ba259c17bc0c0742fa90c7816fc8b7f4324822e8119c065a47bf2289d144c8a064283019080970a50d447d82758207412910e7c8e7e4380838180e1c07184bb120c60603a2f6a123c16050e0c251d17dc0cdb217d01a591bfc8dff434e034ec0dc806f1035b0301d0cb48bda05ef031fc095c8b5f473ba39e90e0207060717838e98d4419241934f5ae7ea4879c47f723fd91f4e8f9b58d70266c2510870e470f2387d0e020e0603820385c1c5e070a038b3e7da11d909287f130b7e08008bee066da7c784a3a33d98562867c216aa329c21fa86e9469d837fe0ec4cde50de886f5434e034ec0d520d7706e301ba01bbc0dfe06cd81bb083aa09474607212b93e7c055c02b52ab80183e8665215d219b80d2c8c9a7e673eb81f592fcc80d2c858102aa232990e0c266c0bc8d68619ecc2a70340a1be10df4869c069f01bd00dd43eb8644b040044a3a30390bdc0cc70603ac5c9094a0aa702b530a180cf486f4437aa1a701a760d3706cf01ba01bb406ba036b01b881bf40d175eb883298183ea638466f023ec081c858d43890656087ea90c5f1cc1e941ebe079243d421ea953620a8f02903f13820021005181c8c0f424d02a188498899e026881e941ebe07a843d52a6c40a403f135f2e0c9807e34324e18d7015c81e7ea143494421c391c3e8701038201d1063e28b1e059fa1610160e0cce047d01045184e85294232013c81b2cb3e3469d812240d6424ea7efa423b847f06d146d3308e06d3c1005181e8579057b03f1d08b235884f9785b0a0e59079c843cc22d846306e44373237390d380d3e069f81ba00df006f606f3bf63867b2fd3183f88d267d3f0947467b21570098204be0340a1be10df4869c069f01ac40dc83e57449d21740603ce50a106c1001199c3ec9047d09f750cf4893a437a21bd50840069c069d810e50d900d960413b169867b2fd2d128e8c0e467b307e483f8869c037a019e90cf28665034903368180e8c1f45ef1f4784a3a1ad483aa12ba181c85fa20f421a701aee06e806ff0ab80183e8665033d2fa1d1bdec1d1035081ad0122e24ea0de90382128e8ca703188319c21faa50d437421ba50dd4869c069d834f80dc80dff06b710754095c855c83a70bde05f70c0782fd0fae034b4100108f809361aa6043982a3015103e2c251d0bdc0cc71f2ba34f81adc0d760373037ec180ec1bf432b3e44833d306c837ad0690835e8cc71f2ba19e91a7c06f546b7035d80dcc0dfb069d81b580dc4fd267dc83f381581a1bd11bde869c035081b201b2e06b40290bf40867b218c421fa86e84374a1ba91bac869c069d834f81a7e06b1035c81b280daa06e1037201bd00df806aa035f036380d980d6e06c301be80d92417d02908fd240d02bee4055b0fb71467a3ef61ea0813b1140cfda2199c08fa033c224e90a6221de7dc9400a1fe90ff507fb03fd50607305650c603123031b018c418ce0f4e03f801fc80fc4406a060fa1ba10dd286ea434e034ec1a7c06d1037201bf01bfe0d6e037d3ff6a02f03d380fe007f203f101f8480d436eb07eda2ff8172e3cf645c302e1c0b8c07ee42900a808649c31ae2099229dc150c053e02a003cbd0fa087c944cd84a210e1c8e1f438081c101c5e071603a20a82d70c4179a181c8cf6609421bc51bcc869c069f01ba00df006f66b51094746072303d19ecc0e842f70331c0cf486f4437aa1bd90d380d3b069f01ad40d900d97037401ae80dac06e206fd036980dcc04590603b03c4183e8c460613a1378191c40f9032d21a280ad484c11fa4812b91e5e8967131c2266c4bbe047e050f215543e4c3039194c0625064b8f8e51efe856202a8bd548607a18507ae28c2742a881f250a8c31b044dd3f7ea070a2a3c0a8c05440797a1f257e701f420a0b037e7d7019e6181c8cf6422c89c81819c8608206a019690c4a064a1a3d86798322a971d0ddc8cda069d81bd433cc100108028c0e4607b0271815486f4437aa1bd90d380d3b069f034dc0d6a06c80374037f81b2c0da6060fa18500cca0c27462d0315813fec098026a026e8137607c94208aff78107c0522125f040e867b219e90cf2866503488aa6c32d430390df086fa434e034f80de806ea1c4f867a867b21a054a1abb1f0df104a4467b233dd0d200c9a034881a501a4e0f7f503e8f6740cf2856a5ca1023790de886f5454f0301d0e1c8e1e434e034ec17b40701070301ad40d900d9706a781ae81c5e0754038901c700e6c073c1eaa2d3083d140686429202599191e04bc5a26aabf82b4079510d6a8d6e435c21a701a7c06a1037881bd00dd40df77ffb0400460721714803e840d04cf013400f4a04040407818307ae6065c465ba31fc807a84c8026481328159c05680f2a21ad50d380d4706a701b100db006f4043789f080b34857c684d0cf65541100cc8070868a7ff33ffa1a9cad6dc7f96b3eb3ef10a7702b2814f80a803ff903d0a3cfd805405056a7316ad5fe48cfac147c383543cf226e80aaa044c027707e4450f41001181c8cf65fb7a15d815dc040502040cd0d6b7606d8436d21a701a7c06f80373037980c0c8605432e21a25c484303919ec8cbb032f033f819fe0ee6078f01fc50b8a0636150b2f7b867743d380fc2fd8e7f6e107a7f92ff424caa35394643953d9b1a22e18170e05c4032b0329c0fdc8fdb429009c8114ee0947467b215180a8807c943e82ff780d02866402a88345d0ad485f17c8d066e055b01a590ad485fa02a8109587ab81f987ede3f7a0faaf7b6080088177f89040042053fc69fe50ff2c196eb49442f8209f9fe08cf699f5b34582da084b07f7432de102c3f6f1dad040042060fdbc3c2cfef51a4e06910f18060590518cf6855b019b8da8c1ea90c98323248530400423c024387f5ebecf43e4a10807d92127a08f0090e049d2fb243e4c33dd0d0cb653497504a44607a194408b23f95031d231687f16bf9004ffa122412cc89ba02f902abc0f9284bc5f64811e049d4303d0c3c211044ffa5d0828241291181e862c062b0fdfc181e8c5a7ee706b546b721ae10d380d3e035081bc40de806ea06fbbf63826205c2862d09ff86a3a1a950d4c869c069f034fc0dd006f806f3037b9fb1c18b0216426ec116e05864a4b05c57b4f05961f1ba2e18170e05c47ea537377cf50400464d0834d6760884708c10c0e467b2c89521fa067a5fac01a0519b40691060fa30bc32d4303919ec8cc606878307d0c4a196a7d1092e3573981d290e0807197e390cf65bbe86819ef9840184a3a17b8198e0c0745f7812b9154e08f61eb8a6388200212387c9ea3fd5268814d10842f952190ef92e19ecbf3443370337df88423e9f864247df104251d181c8cf646670ddb46efa3eb8033d21a050de886f545f701a701a760c07435a81b200dd00dfe06cb02f780a44fafe0a401e8a6e6f07224723a1c040e08070007178387df10c10057cda303e0bc8d0460d02a50d437d21999f6ec1001128e8cce1f64819e17cae893a424f21bd10dea8d3e0210024580d380d3b06b70fb3d095c86c806cb0209c0aa0f8a2128e86795912a319c194e06e84374a1ba94a1a869c069d834f80da20dff06b7015a90d2c855261270cf643370337c0d02a50d437d219941a7cf95e7da4869c037a0c8950dd28dd6469d834fc0d9806c97da106c806cb8148453341001081c8d37434e0351c0d6290020d6286b4434e01a840dd006f806f7843f45602bd470cf33eb24257223f80ab805295570026d860fc33d919b60cde0340a943518ceddf608008947467b219e10de8869c069b81ad41aee0dc6037c01039095c868142ae26348391028f8280c1bd152ce1bd60d3806f456070cf64247024ed0d62869c03640365c0df005210340a2ad80ce2299e0dd086ea46eba1a701a7c06a10358835b80d4097f6147cf9ea5602be57437a237bd1a7c069c0350835b81a6e06b44bfb2a0b563b0b1f42504221c7c94f9be4e589e8a4717a1c650e02070403910381c0e948d324240211b4199324e18d70a8087ccc850142c202c1cd1041005181eb24e18d70a8080a04be5c059fa2c7c0b2080b60e72a9914382026681c3ed62e0dd406f6087eab0182002251d1a6e06b51b27040e93f0a123821faa7b012770aa67c832120108d881e179eef8ee0ab412ba186c160a7c728bef055384ae8663817b87c72b41a037e287f433d411c508cc8346198e79760bdc175a7b483e167c5f10fd4633818c40dd4900e6f2b0a86703f273179ed0a86024f2e07d43fa1ac64e62d1aa1336d6e20a54b49514ad06ea536ea9f391a7c1f5e70cf1e8a6b2d0cf6432721a500d2204c2531a046199fd22a199f04251d3ea033da128e898f02640132479ecbe04025721ad50d3806e4037889c4d17b60c065063217d8190c29314131040044a3a239808ea2713487ea319c0c6206e8434e01b840dc80bdb05d3a3019198ecfde734e1e621374055504ffa13b809e0d27e6f6c7952128e8cf642a4015240a940a96054b81d981dfe07a207a381f501f7607de07df0253809520cfb033f0f6bc0a403dbb45c3817100b8a2e5007db21f651f5eb24e04438a808635c31b203e3215007b888a8f03ca213245a70b0c65a1ab7d10280a2638133607ce427281e515a706d4a7b4c3da4170e8f6ac0f28b7d11ecba266c0f9cacb3029f06735d43413280b8c3da61ed2ab8740f28844407d7a18d9e7b42a3d70f4f68d0c60f3da147c37d103e7214f80ce0056a4368a36990d380d3e037401bd9912c266deb1413600cd2293e08028c0f426902698134e0ebb03bd03d6c1e7c84427a5704014607a1348134c09a707ad81ea51e7cb6931ead0cf743f401fa81fb40fc747bf21f957ad6b5954328096d438742f7c190c20340c0d06f15eb6264482f726c982650df69bef414800a3c1ec64886795208028c0f42bd02bd81f8e8f7e43f2a28e9c12c2fb834b4148009f0281c054799a28607a194442608c274d39063a867b218190c0a868803490681829081f250a8c09ba04ffa139409dc0a660fa106e606f3018190c0aa1247a770c0e467b219900cccc9420cf2bd100cf504004246024ed084214ca6ad62cfa09ca69c2181c8cf6434901a050d123896067b219f00d12064e0cb3040044a3a239811ce093a0eed06700f9d09ff4391239190e020e061b2e21ca4155eaade0e1c8e1e470fa1c041c0c0704072d0397c1c8e0a5b44ffa13b8523c3839ac9c6b9d4e4e9025431c818e009fc62e2181c87c65a0787ce8200a12910892044a044b01dc80ec08887046da1c391c3c870107030395c0e90072909718869115ae056e028b227ec50b4c748f454251d181c8cf645cb8f2e1179e05e802f4817a817ac0770078b83d681f740fcf07fb83fec19f40c06437221b950dcc8dce434e034ec1a7c0d3f06df837180dd006e2037701b680dec0de71582a14640a340a3705678e2790f8487b9433ca19e9199c066507cba307d1374054603128313c0b700fef4467082181fbc888718e9040940b90cb8e0800894746072e94d131c098f026401324099405640567015a00ad23b211dfb2165878f08445025601d600eb8076503b403b7c0ee20ee70403010180eb4bb4d04430f16008703c865d9621bd10dea86f646f721a701a760d3e069f81be01af40de6036081971196e9e516f77075e515481480265e86f4437b21a701a7c06f806f301971196eb4681cd3876c82002251d789e28861ded8ed3468d284720473011d00eb2077803c003c1c1e2c078d078f83bd90eecb47c029004cbd0de886f6434e034f80df00de6032e232dd68d039a71e1d0d474352a1a990d380d3e069f81be01bcc0dee3e070947467b213e0781e3c2f42a402a58152e0766077f81e041e8e07d503ee03eec1f7c0cfb03ca228fc785688861d84a2a380a8a07c643e7233382c54af5b033d213e473ae1bd20800b469440382039be64251d19ec8548054b02a5c0ecc0eff03c083d1c0faa07dc07dd83ef819f60794451f8221876128a8e02a281f190f9c962a57ad826bc55869c631ceb8d7e84a3a33d90dd0bb4d434e01520152c0a9703b303bfc0f020f4703ea81f701f760fbe067d81e510de80886033d233380f8c8a8e051fbb099dd42efb10dd0bb4d434e01d901dfe0d471dedaef85d8ec100177968dee5d8da34fc0d4c3be144030101810de84f8774f04005da60ef6c68d288070407086f84a3a33d90a900a96054b81d981dfe078107a381f540fb80fbb07df033ec0cfc3ba90f2909474607233d90cf2867a466381994183e8625066d0313c196e86f146f321a701a7c06f8036d01a050b328548054b02a5c0ec80766077f81e041e8e07d503ee03eec1f7c07945da60ea187b3c3b59d9f41001128e84a4460722ff810b43b4c4222812b00eb0075c03b281da01dbe07710773820181dacbb4d1d9621bd10dea86f646f721a701a760d3e069f837780df00d7a0377037980d820db60fd101971196e9e51076da31fc0c923468157381db11d7e8a3a1b4ea2e3c119c29ba0387238791c3e8701070301c101cae073e074781d300ea4074e1dae218200afc0619032722cb913ec869002c4813940b8485d84e610c0e4607a307d0c8a8c460313031381a1c0c2745972de8915ee04d4026e214912a2ced1867b4251d19ecbb3e52beaecf512ac06e8437521a701a7c06f1037a01be870d632de0f0a959a0800894752bea239c08ea09561d9621bd10dec869c069f037181bbc06f806f3032dd690ed212181c8cf6433ca19e9198e0665060fa33680c4a068150df32aa869bac1590d3806654a653b0e1d8aa1bd91bdc8d3e069f837981b6c499e181c8679433d21994183e862512cfb2aa83742375d0d3806a10350305882cb0c128080085051d5e2ebb50dd08dd7434e01a840d780d7e037081b900de206f412b5a1a800cb88679433d22f6c0c820cce0603292ad0b000826636d132f460721bd10dea86f646f721a701a760d3e069f834dc1b2e0d7a0377037980d82065c465baeb450c820c1f43128313814cc24ae03e7292ad0a48c23a08028c0e4607a1f650c8a9aed430a018640e1ca4a103808d57d0e000e1703a401048184e84114933016483a8810b2181c9ef41d55095ad0d3806e80997a1bd50dec8dee469d834f81a7e06ee06f301b040cb8a57c13f50bdb06032ea6c265e8c0e437b237b91a7c0d3f06f301b040cb88cb7427e219052da41001181c86e846eba1a700d4206bc06bf01b840de206f40350027e90cb88679433d21864199c24ab5259820bd8db413e050380a8f0290066890b2c3a5548e70e96074ac1325441f0e9990dd0869c037a019e50cf48670066701f390f8cae2a4971a18e00e948e975b9281c101c1e1025038cb5948997a1bd91a7c0de6032e232dd181cb9a703eca1904183e8c460d75a5ab0812c351d37301a9a3ff210023a6615925a0f0947467b2e61d0a90054902a502a58152e076403b303bfc0f020f4703ea81f701f760fbe04a7012a419f6067e1cf601e515b1e8a86028c81468146e051c07bd23d9d73f63a2b1d17215180f8c88fa31793a075d108a6ec7d7c34dd0d40869c035081b901bb606f1037a0375c2d5ae27a63a41e8a1d0e05ab4734e1f66181c86e4437321a701a7c06e8037b0ac0d0cf48cce033281f19183e89ba066f818a00f9c9a701715227fd40a84b8e4fba07c644dd0ddb44fc216ad0faf81f390fb28fb642770a8084ffc9fa5110e07004703a3ebd0e020704038701c643d1436010b5687d7c0fb2a7e81f6d049a1cf28e75910b42c1e451b8a0707b3c29dc151e0a8e02a283d9d0f8c87ce451b8aa295eb6162a50f3213e40da2869c2d6539b0437221b991b9c8dcf434e034f81a7e06a1069b81ba00db40de7036a0de8c43cc8cb7429f015080f9c8f67451f0df4573780faf562191f78971a1d210e948e97438081c101c1e07140391039780e320e0e585716ad03ecae6990a320a37028e03d9d1336364354da21469cd183d9d0a84b0c609f0399842ec0b0c5583c853e02a001f390f8c8a3e1636aca687d7ae6290d3806d10378815a9196e865c429f031fc0f9c8a3e1be8ab1b55ecc34dc583c85205887040044a3ae4d108e408e60473811d008ea075903bc01e001e0e0f1603c683c7c72e034721a380dc7c0de2348e465ba9e312f9414640a340a37056381598159e077c477b262f01df6854602aa826e8728406064302a5ab40bdc0f0e422c8e5450d3806b11c71024e80f0aa02a03bb240940b92099b08e30cf6437c0d6904be4068143c421a48119c2aa2033ca28790dec8c7f069f0379832cc303919ec86e4437321a701a7c06e8037c037f80dec067a4663819946476e0ea080089475c5a21114088c088e022401d600eb8076503b403b7c0ee20ee70403010187190076c5c832d4d1159e3914437221b950dcc8dce434e034ec1a7c0d3f037401be1c6c433d90c0c860542f7017e046e68681434e01be91bb606f1037a034f80dd4e27a1db6b8ec1bf62e07d09f00a770543014f80a800ec643b0ad1c071ec0ed651450a6d19044dc790d380d4706ab81b600de237de065ba21bc4e3a47de0a320a37028e02b3c0ebc8b8f1c6aae3890d3806e86fa90c0e467b21b600dc806f40303218150cf4867942f73865837701bd81bcee1021daca9b4044389c814552854603b0a33384fbaab01421ca37b91a7e1a9a19ec8bdb1a3925ab540988acf037221b950dcc869c069d834f80dd006f8036f01bd843b8867a5912a343d927c303919ecb8951322099bd6dd696ad456382b3c0dc886e6591d81a701a7c27ce037c037f80dec0681433d2ab800cca307e181c8a360567819e9644a8665060fa19140c4a1966198e05ee1a2a21819159ee0b219ec868143490349c196e8acf033cac8ec0de88606434e35bc867b214640a340a3702b302b3c0f3c8f3a4b15019e50cf48a8f04cd83cfd198e09ba0340a5a7d0cdc04ee0f4306f846fba1a700d4206e4035c35b9833ca19e90d220cc70d030d6e037d359b833282e780d24e0e2092c0b8f094421c391c3c8e1f4380838180e080e2f03aa0397c0e2c074416d2812810902371d6bf338490343215800ca005185a5ca13f8bc5c10050ab00c8f050f226ec1374344d0208a1254250433d9644a867a46638199466b01a06183eaae00d03250d46278b2e92e0867a8b56a2f6c0af806e44372a1a701a760db7036f296392ab86e6837a21bd90d380d3e035a81b99adcc2338171e36316d3b085a04438a23c77b4303919ecb8080303218154aac380e434e01bc40de8065c465ba19e50cf48d0f0312830bd51dc33d90dd006f80340a1a203c78998619ec86e446e72a5880d380d3f037401be01bcea5520dec19ea128e8c6e087ea319c0c62075e03dc83bd80dd086ea53e721a701a7c06e406b70181917bc05ee612937e84637043f50f729c766fc2271d1a390df510a84075e077b342a886d21ee50a84ddb60800894742230223846b4355d1ab6869c069f81be01b9c9e3621fa376d1bbea78d84a3a33d9152c0a97077fb7a89bbe83039265e86f5437b237b91a760d3e069f835e81bcc06a603608caa90cb89e51021c027e90c3242e60ad01e54433c253b835ac1005128c9f6d438a238b90b080701038301c000e74041142c805a185a7379284a7012a419f6067e17150f678567b76d82a12978832222b085ed818190dca8d3b06af01b780dc405aa45d32227c47fc43f5a9fc1819612e18166ed479526ee68701038701c506eee128208008947467b215a90aa40aa6106301a0519b60679437a21a701a6e06b506bb8371932141be10df4869c069f01bd00dd44cbe147e0471445781159abc41c001c5edd860bdc0bde0340a157025741b91585c1b9a0c5019e60d6a8d6e435c21a701a7c06a1037881ba81beeda7209488a3f02aa8d64d1c3e8704038b02519094085e504930b51c6e96259a08028cf745ff010456aec846402c802dfd0d3217fa19ee8bfe0238a38790e208e06038301c701cbe0e8e039a078c917ce8d1e0346814b90a6c15d20e1c0e5e14a812888200a1291536212e347f321d210e948e97438081c101c1e070e038c8383808e08471423201198cdcc100530b8303e181e85200812a4b8d501c1a700df09e3608c80466499b08ff0bad04910bc304a4467badc3c12cc8481022c015583c64857445f32a08867ba1198124c055e0263215d117f4a7f2094889665b29a2afc191e935219ec84d51b2308c59140e0ab619ac868186072303d6de609f6426a01360143c8c1f46472acc86072303d09ca04e9028c2307d193e0614184f05c468e50e3e039431cd8393239390e02070403870381c47f240c6128e84ae423d015406d9c36bf44d78136038c604fc4d70235f91afe8ab6034e034ec3f320d4f035d2a9c867b27d2908680d37434f21a701a7c0d4e035c81b440df408a6025c215a90be2d6ea13f48d7f436021b051a760d3e069f836581b4c0d6714a10a4e835aa35b90d380d3e06bf01a78436c9f4a55850400467b213f113f4893b4358a1a701a6e0d77037c01a050ab8056a426128c6125dc2e3cd76417106c8881ee62fa36666d2504a443942aa890e020466467d08ce6c9b367702002da2c3e9421b6427e2135925e4303919ec8d37434f21a810d380d3e035081b440df806fa06eb815a9156e068142f70321c0cb48d17464ba1eb8607233d9154c365f04fb286d9139e069e4350234f80d4206fa06eb81a05183e8c9a0321317586bf21b050d380d3f069b81ad41acec5da135c0a0e0f2e065a8252238bccbb4100109f8a4ae0299295f40840d57e0b8ad0f609488cf7471781d504b94259a08f212ba0948845913f421c392dd8870104af146282ac81398f24cd1a032e4251d19ec854902a502a58152e094e0254833ec0cfc668a3c70854119252375d38b87d2a128e8cf6541d27ce9ac185c084a3a303919ec860e032f032f819fc0cff03f8a1fd90b8a29bd1b070d86d53768d37434f21a701a7c06e406b73607820027a2c1276b25d0302aabbd0bb806b546b721a701a7c06d8034f31d484a3a1ac51acc869c069f01ad40dcc2816095d069c0358893b8fa5284c83f8a1715516c1b910dcc869c069f034dc0dd006da67ed35646b0504a4423821c390e020e2f12dfa93b91908cf69af0213243ef086e44372a1a701a760dc603710d790174c88f60802a2fbdadec17b817bc10054f9f35bd83cb28aac147e35c144c70263c099004ca02b487951200a86b6434e034ec1a9c0dbb03700d72d0bc805e5195427c895060d6e00fc88fc65250219100ca4045102dc218002d549d60fbc41659891c5ab43eac82da122e2efa17bc7cfa099482ca156c1a066b56251e0b927ba2128e8cf6532201971196eb5980643819300d0286f8434e01b900c0c860545ef1e39833ca19e90cca0cc764a106064302a17b9191c1291171e12885ab92257808b0d64a0c0c85ee05ef1f3a832e2321d0e7ca68c200c2e3cd7343839aa0428fdaa0411c51c3e8704038b0251909448495688f0458418f05c0461d9463851f86bb508b20e1e509305b08c5a873e8200a97903ec21686080293b70971a11c11d2e84644a4506900bfd049404932adc8200a1c000e7c7a3e4a4c251a0948870e470fa1c040e080e2f038b3560839c21ce50e0207040380038bc1c3ed5020b92058404570d0b8238c7ebc4b341001081c960b087104a4439c21ce50e749f8f438081c100e0c1f7007178387c1c5c046e4f7289669aa1b4909aa48c0f841f84c2873b016954cdc18781876107a0d0c8bf603390327834d4216855149eb208acab7667e812920cb8b468196f34715a2f899559a2c86913eacd4dd1d74d1aa147e35271a99ab239a1a9f5f8607218280f24b4f0467b21b991b9ca58e469f034fc0dec0de766d504004607233d90934346a44cf0267c09a20f4603d601eb81ebe060a03d42d318698e84f813fd8266c08b234f046e7296391a7e067c06f381971196e8c7f03450343c69fc079e550b8d3bd1e7e855504dd0d2cc6712a9b469bb0a1f064d81ea92510870e470f21c041c0c072603948a85c0a080f3f42aa850d92c78606867b21b991b9ca58e469f034fc0dec0de7032e21a281a1e2a17033d23cfd0a7c09ba03d0ad27106bc33d917fc25c7434481a281a1e0606550b81b991e7e8d3e04dd01bd80cf4853e03d0a13b80bb009ff42f321c910e0c1d1669863cea14ee0a8f04fb0f3a82a109f684a3a25e8157e04ae5a5ca2f780aa0047e02092a9c8200a1c001cae041144ef0518928284a08607a15541374048419c4a28790e508729439521c041c0c0704038001c541c8c073004ffab09818b440361336406a08228504045b8a16839121c910e0207060380038bc1c5ca97a0a78148a0de28de7434e034fd2f7c21685514a21619ec86e103788d1e90cb885ee06878ba7867b2349c0d222efe181c865c465ba7e8855ce277e0c9d18b90dc527920d030a8e4a6325a00de90c0e43708376c0de2065c4322a30bc0c30175268be5ab6150cd0820dc88dce434e034fc0dd00de7684f2b2242b426ed86072978867b4d0d832e433dd142c8a1e42ba21411191e840e181c8cf64372237390d380d3f037401be01bce065c52f10cb783032827c0dc8865c465ba1a700dd0ac6e094889bb026f02c3c0910897616cf04014252211c520ba070e4208a1c0409008cfa0802b42c181f31ce469ba1a7966a2869c069f01b9136bcab9c65bc1b911b9c869c069f81ba00df00de73f450e1f48318b3e830f0107027249c743ef0a6621330aaf99a120cf6851fa7e8946da56b8607227e94b4e7b3655e8ab1a5300a030834f01ba99fdc31b833d433d90de886f5434e034ec0df00dfa0340a2a993dc42a3c1336a8320ccc5aba128e90fd43188319c4f9c85f902fc012b90be294360d6a8d6e435c21a701a7c06a1037881ba81bee10fd3f451e3867eb063106338181517dc94365376af6a3e94aa2a5342ab2e558833de19ec86b5435c21a700d4206f106fbb3e4867b21b911b9c869c069f81be01bce33a30d03040143800385d251480c521fa86e853e721a700da2cf22128e8cf6591327cb51a6e869e434e034f80da206e406b701be80c0c860559e401a050bf42940095d0947467b217c52ea41001181c840d075d03d7c0808080f03060cdf86768cebe14ee054402a301e851e7ea3b042a823fc8543011a80c6c0439650f0ab70a250cf6451f0ce000d02b3a319d2a29dc0a880679433707a199c402a199d0c1468193432de19ec879e433ca19b80cd8069103d0accfd0cb28abb02770216818fe30f0508d88c250aaa09ba0391228790e0208af03800b51d49bc9f890e5087294380838180e000748072309fa54bec2a18198e19ea19ec863019bc01a05150c0cdb0cf30cf6433e0cdc5190c265545ef81599200c1ea1168e335d59b60a6d07a7433d966d0065c4687ab01828d01470159e064e42c502cb90b72b27d02f7090450b9c2efa19ec8cb7432ca2b3d46dc28d9399c33d90cf80691065ba1965146c1916317027fe19ec8d37434f21a701a7c06e4037881be80c0c8605432ca1a254bbc18194bc0181608008c0e42bb02bb859742a1999ec2f7d043cc7046444323d19370ccdc0fc2c94e666884ce03d326139971218c0196e8659428c81468146e051c1989a3ae80ef20f4603d281eb00f5c0f5f193a21e7953682e730971a1ea10e90874a438081c100cf2870e038c87a2835ce07aa466db232997f0984d0aea076903c201f581f9c07e907eb81ed50f7ca9b4173984b8d1f8c874843a5287000e020704193187e48200230390dc886e6434e034f80d520dbf06b3024ed64fa261342ba82bb815de076903c201f581f9c07e907eb81ed50f7cae7302dd04b8d64ce1f923d1411c208008c0e5952215d40aec0aee057781da40f0807d607e701fa41fae32aa03daa1480110e327b03f22cb040c0c860553eb8981d122e327805f703e7d0cb28cb65010815106556c4820dc886e5437321a701a760d3e035a81b781acc049e449dacad04fae3e7e128e8544048b812b9096a047a025a03e3d0b542a071f8d0a3706370cb785ed816a90b52864408a332870303218153ebe261343d523ae80ef20f4603d281eb00f5c0f5f193a21480110e260744a3a25f8651027d7193c02fb80f428659465b2808464fcc4820a88c82e0dc886e6434e034f80d6a0d66024f2c83049dc9c9cd73cc8203d441001108cc81e0bec1f5f52e005b893dbaa9210d3806b13f390400460722678133e0f3a451b84fa86bf21b010d82869c069f034fc0d6ac7e60e90874a438081c100e1c07190f451ae798d70a808649cc6ca08008947437221b990d380d3e069b81ad41acc1e9c081d0f4e1303a245d9244307d19b41a061d2ea9ba4707838393f4cc891645e9f3a181cb24013e7043f4644a8659433d23378fc942fb8177420e4644b06f45221b1f7867b21b910dcc869c069f01be00dec068143490679867b28701190ca912146e32244f7a01ba10dd4869c069f01ac41adcabbe0a38c49221fa19e6146e1e3855153217435aa1a700d6206d80372012790c0c8605590a02e7c597cc8496426c5ca49aa1b920bb8981e4c187c120c0aa50b4373234f81acc049e447b320a93eb87a184a3a245c25741481503c251d12f622fe19ec859959002349c16dcc7fa4a168bbb0cf3064e46ef21a700d6206e455df06e606b3b1b8837b237bd1a7c06a1037301ad18dc42ff8179c8b066347040153938846c4612872247232391d0e020e06038201c000e14071c03a08c760082288c704ef0236d4340169f4285146284dda51f84a3a17c009682d5a081c8afb165f0719508da1c100e944b8e4afac70e4a42845913f4011980a082adc4f13a2abc556e8c8e09c905c50637aa8a8378a37991bce869c069f034fc0d6a0d6606e70abbc302ca6ed577c17645d34266c151c24c608e129b402a301405542a140a0e00a9b81c0f06e454f1a1a701a6e7d2a0948897a05f78259955da301e080284a44607a15c815ae0544094421c391c3c8e1f4380838180e0807000713038bc1c760720038501cf00e720b3f42c802c7c082284980613a22b809c0041e428022ebc090c09ef42d822599119c97360b5812f20de28de6434e034f81a6e06b506b307d292fec19690de2af8e1bcd1e2a128f040044a3a3039102c044604470307d4bac235a0a4414a6128e8cf658aa22a7c62aa8d3b03560367c0da406e503790a2050ad4860544bf81a541574851015240cb686cb130d84a3ac4b8095cb131434e037780df00dfe13dba1b951b9c8d3b069f8353c0d8a0d5b02362a205456608ba022f0130012fe079e5438a2aec09dc21d4439121c041cae2338428c219b00c921a5a128e8d570372286a835aa1a701a9c0d570372011b10c0a8606422a22f7d0634a2614fd418d83f0c3ce9110ea16e0a340a36051b815a40acc0acf032c0c3e062208eba079d21e790c6c0abb02770c3c47a74c404620c31091866211140ebcb1031d7f077407c3ac40c7bbc1da40f6a87be455d813b98784c3f90f6a86364f5f0636187d0c33151203b5a0fe288871eef075903be23bd90c6c0abb027701e15110e04014252233dd0ca20bfe10900b2f443a89e8a0391239191c8e8701070301c100e000e5a039888ce10e520e6707578291814dead47046da213c08ca041144b3226ec155e0a1e42ba234b80d1834da080284a4431b0319c0c6210fd437421ba91bac869c069f034fc0d6206bc036501b901adc06c9086d01488612430af4225022581d7c876050ea22aec09dc84a6614407c947b72c269423621200332094354f9c860642fc0c25c41881fba613c309953e72c25c3034c2690cc8250d45f727ce9258840083d92ad043e54251d17be05f01286a17e825742168611e27ac510b2aef4f9d0947467b2256c0a92054a054b02a5c0ec80766077f81e880fa807de04a7012a419f6067e03e3215005fa83074431b031b81f5e8f674443ae2a97ed8bf8509f02f9203ca2bff01336306a07d7a2219827430395eb6305612be8a8951a7c0de6065bac1610d3806e8060fa18940c4c067942cca37b91a7e36da1afc06d854470c0e469ba1a810d3806a1037881bd01bae681260942f5b18248c10c7bd41394e0a4303939f20c1f437421a700de8abba181c8abb181921c015d9c8701033601c380cf286f4437b21a701a7c06e806f30307d35d632de08008401425223039601887010717839680e6223384523019b014de86794493012500de886f646f7225990822869c069f034fc08aa0412069b81ba01bcc06c102072307d0cb88cb75250a31fc35d684d4557f040143870c0000822845612a32bff908e288ce02e483ed93c681f6624cc11ce08e1045608a784718200a17100b8a07d947d7a2218133612134387238791c3e8701070301c100e000e2f038501c583178962a423c013500940849416a3810450b08107a1eceae2a57ee21714110e3ebe5c3aa0720a340a3707bd23d9d157604ee17412e2a8607a18c05f382f744272831685f92851a051b83de909dc3d9e5e062e1d03ca2bed81ece84f0027f013b81ef4afb94971a40940e948704038c88c90d6843ebd5c2e898e5eb504014607a194409f01a76430f0266c38280c77474d23a6d0e9c8701070301c100e000e2f039001d200e14071c070f81d0436ca04114b3304f682e2017145ca007d947d7a3d9d146e2f9203ca222197c54132443cc86d146d321a701a7c0d370fa52a208200a266c2426870e470f2387d0e020e06038201c001c5e070a038b0a82d2c548b3b026a062f108b20478020f093d0250430395de28ad6056d02aec157c055e07bd214685e062e1d03ca2bd341f5eaf5a57a2073e45eb60c1f4c30a375d139c06a1096821a812bec1360b1743d9d3344962a4265087995c2e86d146d321a701a7c0d37036d0b10d510c16585e8c0f674971a1d210e0207225cdd2f44024d2f408265087995514a5190da32f0f02522bca10e02070c071781c981cb407310753025990a080a461796014e909282f15470f238180e52bc16181e8c570f12a179033a4303d0e1c0714176626c1c0e308719470301c100e1a073207538396c148c2f15441f075500a748c570ce904014208a115811b6847142e40469825221c011c0e8701038201ca00e320e4e04b3214102c5484d4556f085a177e2b9cc1eceaa8a4264822183ca4b8740f28a81c0607a19444fac8700438083a6818ee86100c790c0f43288ba101ece8a37177022168551484c903ca222184facae8e4380218400e020e9a18ef2eb35618a263809920794576488ce10e02070e038a0bb385d988718438ca38180e080732072da336838128cf0382c10055416859e598b0c0e4607a19b018ae06794d3b21bd10dec8614034e034f80dd00de6060fa32dd0c921aeb464b0325c0e1c8fb655a20f7a8200a1291181e865107d7ab8740f28ae8844c70ba390c20061e030e030ec18ee8e9a474da3a790e020e06038301c001c5e0e5a039881c280e520e2e052306a4514de8926024a024fc12cc8411422a841e8607a19440c789a76474d2315d21948799551486d1525ca57d827c0b9c510b4281c426489fa50e048705470301c180e64072e0523014e114de866c0244a7df8971a5a9919acb92c5c7a2e6c04ffa1350b154303d0ca207224392a1c040e100748119c23a7c25c6066c062b83ebd0c748614033ca68400de88dee43ca21a701a7e2324069b81ba01b6c19a255052bda85c3017100b8a07d954d88faf828d014701ef48abb02770b8f43d1419a2431c84b8d0c7007484c5c01c049adc303d0ca20e2f438c21c650e020e06038201c881d340732072d81d2813fe8a460971818780a708c570c752cbd16c703ebd0b8a2dec4272813c009e204ee07bd214685c3807944264ad8f91920668909942e0d03e3218d80a8021e64368a36990d380d3e165921bd80ccc19ea080284a44607a9e6059408722472321c910e020e06038301c000e90071c072f81d1408228c27430a0b2c90d3806e416c7818190f288bda1505a24180940a7a944930b6c912ee259a0a02872247232391d0e488701070301c100e0c0700071d81c980e620754038e01ca41cbe0e67071701d143d1419a24265014705b2e84a456c781e515416ada516e42155812cc89260537a295c2504100509488cf745ff015d15b640a764537a12811a5c04840296024180902068642f32104512cc868c02f101319119ea316080284a445ff024fc092c0926024a0179912cc841144df02979175cb64209488cf745ff02b58157c055e034322599090204a0429b012580a5c866a0bcd07c642a0018d843cc8da6469f01bd95774116825e4b4e16944b43c0f2884c90f450b4345a26872247232391d0e020e06038201c001cae073103a401ca40ea00e1f07338b4e50a340acf07bd22aec09dc214603eca30395a82855504dd015d15aae86140b56a2f6c0dc886e646e7280c40d380d3e069f81ba00dec0de7060fa19e535d6066c032ca29d918fe2d47143d0c0f467ba1944184ead494200a303d08ac08af16a381045526e88c7062d9656850f21a303244100509488456045781045125c259a4670866c169d019e50dec8d3e037316ad85eda031968f2d358543043f53c74879a181c99cd169621b911b9c869c069f81ba01bce6bce3ebe16ad07db24a203ecc3039150c21e64d08236991b4e8d3e069f81bd81bce546e181e84e50278813b8184e8f7a430a0b2c90d3806d1054321e682812140509e004f12d592324168322e1c0b8805c607db21f6554042cb30a032cfd428d015a4159e0f7a539384ca90dc8acab0dcd2cf7438021c040e44050156502cc086072b3090e448e464723a1c910e020e06038201c181c2e0e5f070f838b8360e2a0b5664a1328595e07c6565301f6517b60606437221b991b9c869c069f034fc0dd006f606f3843f40cb88cb74f1a019041f6c8c1f42aa826e858ec0625052f2198867741005596619cd08e7011c108e29266335305014f7081f19595e84ca596704014607a38bd0e328701038201c881c0e074a14a985028272a069860721ba0335050220a8021e64368a36990d380d3e037401bd821fa4cbe4f302ca0439121c041c5e232459350c0f4281214053dc289bf027896a78200a12910e000e170717838ec0e620e8f0f70aa82d1c8c8e0603850b1f40940890602408b1d80822896647db213c03ebe9cf84372222e8119e069c0b1a0f7a8200a1291124c049404b321045116c7b92080284a44483024fc0902041144b3213c008d0aad658800faf5621a34dd1a7486a0434e034ec0d4206d1036c01b900de206f403580371c1bae21e6430321815196e865c56222297c568a8c0e424d0b11858960c1f4617815f8165c8bb719dd0c0e458b01894165c85cc0bc1040042100491829f07ce94dd8a82846141e5225c6874843a523a5d0e020704070781c500e440e5e038c838385862853e161587ce90f321b451b4c869c069f01ba15c842a180a80079443e328c90080289ba04ffa13c00822890612a4a29b82504aa281eceab5645ed02f6c0fb2abeb032e21bc51bcc8de7434e034f81a7e0d37037401b681b4e0dce15ed087990c0a9f5f07d7a29dc0bea0fb645c7028f85362053e03e721164150c054015b421e510f8c8c8f0222026e84f30211b028128c900e44a7a943808241809022ab44b670c7f15ec832dd0de28de646f3a1a701a7c0d3f069b81ba00db40da710f3229dc57b42b6a1f5f262a08012ba707d7a97ec0c0a9f5f15d6047dd0db086d9436d236d90d380d3b069f034fc0d520d7b0363037781abc06e20377035681b4c0dee10f322a18181c85050322a1820185e06180327214f8080085400677217640ba888ff42010105413b4046c301306e8496821a70162e06d80b332b9a437421a700da221e6453b814f80f9c8a8602a001e510f8c844456552b6f0302a7d7c0bea0fb6451f0ae3c43cc8da6469f01bd8997c29dc570292e343a522a180a7c2b68438201e510f9c88b7022e01c644648a9da0948853e03e722a180a802b6843ca21f19116e045c0222026e8423605025192025990e44855e544d0dcf435081b5043cc8a77051f01164150c053e02a001e510f9c87c642220155413740a1e439421ca50e020e06038001d201c8c12e33dc306064372237391b9ea5fb034e034fc0d420faf43740379c0da80cb7432e2879914ee2b3f0543079483808395c119c146242361e8a428d04440607214f80a8007ce43e32acad0c820c1f451f026e8192e102507bd213b813fe87224380838bc46486bae0fb2852002e48266c5362272c150385d0c7bd4ac544cc40cb7432e29c743ef086e4434e01be157fc33d955e8867c1330a963104fc251d19ec85e802f4817a821b486e44372a37390d380d3b069f837180dd006e206f3832dd56041972150c19e65600303a150c19ea4c50989619eca6611328a1a050c82064a547706e446e721a701a7e0de74ccd0cf6530fa7d784ad6a9624b4127e5128f0cce0cf50bda022c01558090212f24fd0aa8b145f0c0e4fa18cf684978279853b4aa5c3e8428fc110ca66a0c940cda0d2d064c196f09c6083d0401481484a48717aab550e020456038704718200a38bd0e328701038201c381c0e04704232041186230c2784b3222bc238c10050e000e860208a12545e3c1a1549fc27e909f884d804d79c63825221c391c3c87010703038bc0e52165712cd0a3f04578a1682c8042c8252233dd0abc0abe47f70c0f467ba1d200ea80c27467306868607a33dd0e9007540613a1a190c280d0e4b8f07284394a1c041c0c0e2f070f296e845304b8860721915183e962c1bb70fdb43f72948c1efe87e205c78233813362521527fa1c3922269f5a27be1c3a08008c0e5540a2678133e07a207ab827dd5486a9a219ecaa7a153c233ec0cfc054254bb045c4b9310da42a11ef482a10a8d9527c10050948874943a523a5d1c0c0704070781c780e320e0e04b3210450abc933e19ec8d7e436021a701a7c06e606f3018190c0aa8780cb9232454170c0e50f321b451b4c8da7434e034f81a7e06e8127001b001bce25a9183f0af70ba91ef403032181519eca60114a72a8bcf9f433d90c0c86054344a0c692d006e486bf21b010d380d3e037c01b981bcc28ad196f0c0e52f58307d196e9b150dd10cf64f7a018190c0a85f113102a5390d380d2724bd0c0e467b232ec0cbc0cfe067f83c7950b41c052d9c1b000db409fa427e29604200410011acc06c0024f224ed13f484fc4417a4a382fa84c682a0162995098cee8200a6888607c251d0de886f6434e034f80d6a06e63e8b05c83dd124f6080325ec08010a8653f70abe0d0d0c0f54dd0a8083c4ca5ee0a0307224723a1c040e080e2f070fa0c1855706869434a9dd84a3aa7b8095c86b546b721a701a7c0d57035881a7808d8a88d5103094754f3018154a168dce44bd834fc1ab6a206128e897e02602889837221b990d380d3e069b81ad530a4a6f4128e84ae435aa1ad91adc869c069d834f80d6206e10372036bc1b8e069e0302aa6f9080085b414e1a1234081c9e9e4200224d8082817520800893b42f02a6ec0844163a0bec1fea17de091749a1197e0801074843a521c040e08070e038ca0c182e4a9b1830e0a1e834886798200a1480110e12e343a421d291d2e870103820383c0e1c0719070707a2808e2907953250401451f811c508e084560463041194b684a482e482cf90e708739438081c101c5e0e1f419108ae0823297609490459064705b1820023039133c04d102020203c1e748546079fa11e80aa00a4e46cb234ec0d4806b20372a9558200a303d3c4c8501426f1a31863709f685f70681839c21ce50e02070407178387c12cc9e8a4baf1e8a4a430e2f039f0259908cc0bf716ff04d9081d069c069d81b201b2ca2ba0b4816aa19ec86e44373237390d380d3e069f81ba00dec0de7087e819e50d2232de08727e724cc21a060a0284f10278202d856f0a5e828f0516867b21a050df086fa434e034f80de206ea0f1c096b00cb8a5134a1b09374298056a8543292e8607a1848184c0772526504a44717838ec098c259a09488e2f0398825990abc29da0f1c9f12181c8cb64623865c820023039518884ce04cf0267c09a004d1075d03d180f5c0f5e0407818285234886e027d21b011a7c06e6512f0f3a44a3a9ef44cc427b5051f0a428512e86e646e7234f81a7e0d6606ad81279096811b2128e8cf6442d07b310dc886e54373237391b9e869c069d834f81a7e06a10354836780df00dfe035d036580ddc0dfa037b0356c0da828e2433e02fb851d28562025b0235950d890be19ec856a434a032d90c8a889f02f81f57867b21a053f320aa702b52a3680cb88d0f0cf506301200a33d918fe0d0f0527819e11e7e867002a3026e80aaa0aba42812287c0e448e464380838180e4c072902820a17867b2a2d8517428974303218153e5a85f105f707c3c34f4303919ec8cbb032f28b283722a2a50d380d373e5b2897433c27cb549721bd20a4414a219ec86064302a17c4f8641001128e86e44373237390d380d3e069f834dc1acc0d5b02362a205089a04b402072211849bca1f8128e86064fce225b81acc846c469f0d5a8443875e83bb21505282410011276849e442325fe9440a24ed3de0356a110c202a1e4f28150637287f85ef0c0782e308d78fcd0947943428348372237390d380d3f069b8356d43bc1a24f9f4251d11ae846c5318225b9208416385df433d90d02864e1399880a022a419301934118a4bfe181617bc8d1650cc86360fe3040044a3aa171081408160256025681daca42d42e2a71d942d218d87a7418d80fc20785087ea2a180dd086ea46eba1a701a7c06a10358835b80d40049e449da10013d1609170207211e484ac251d19eca42d437421ba94f9c869c069f01b901adc06fa030322fbc17dc7e56128e8cf64f661f1e941483db91eee0f6703dc81d781dec0f3a13f9217144f5c1ba2501e27fb10152a00c0b8a281a140d890b50dd0869c03720a07050087de208841e5208841e5a0fcc0fde486d278d5216c17c03034263c099004c913f809fec501a8f3742210f7784a3aa0181ece07b903af03bd83e8e9fca50062802422107768221075a93fca1ba91a7c0d6e022101e500f3479521e7484420f25040053f9280a9485a84050204043583cb43db90f6a90b60c6a0c66063781fc41dac0f4e03c2a5d191ff84018467252182aa826e852dc24ed3f38097e095d0459143d06700247019e54fb224ee199c08fa033d212791bde86a10d69048e4c0f242c080308ce11bd0401425221289128c890602409f36837421ba90d380d3e0372035b905249de1375c1779177e84260b1d25bc0feb08ff174d040046072267809a004042b4506c44362a1a701a7606e54f6f0c871a2f060545f7a7b382a902278507c18150c0c8bee3f3320720dd108870fc3069c03721f789015022187b7424984b3412910940892613cea1c040e000e2f0f70a25991c8c8556106b04bc8252238dc0e441e3208141ee1838a238b90e020706038001c90f70c2fb819b6067945dfa8c6437a49c5867b430390df086f9437d21a701a760d3e03788371c0dd4065c465ba1908183e8625031305e082002303915dc05780bbd04004607218c04e8285760577015e0183c0ecf078301014081027580fbc2263c099005680f2a240150d6c86b8434e034ec0d4206e1037a0371c1bee274902ef219e1198e831a19ec86e44372a1a701a760dc6037c01b884e9205de45f782fb83f320681466385d2867b2336c0cec068142f705d2851f0846c4648851a4e6484ce075d01de40f4a07ae07af81e490f50a2af063703ce9088805204e5b0c873f632713138e90fd82ff2131428c42a3c1336851a4e4e04704238a1194118e75b60e1c8e1f438081c100e0007480723a34c908d884803d1440c619ec86e8437521a701a7c06e4037d018150c0c8bee4027040044a3a26380ad00569137d09bb511cc08e7023a8201c21fa8c67037421ba50d380d3b036a81b841b8e058202ea22e990cec0600177f044503ac01d700ed00771077381db10eb48886063701d7945520520428d25303ca9212025110ed603f101f840fe00fdf03ec03f6d1e9c078503f909b554dbca0193ca926d63ef106e8437521a701a7c06e410a2a1be92f9487f437249a8d1a1c05ee104f89b1c0c0c86e4437321a701a7c06e8037b26c8832020ee9333a6618200a33dd131c098f0264015a43ca8a07b432e21ad50c920640034e097450dc80a3f022c83118192e0c96060323dfd40fa07ee42fa82e3c11be870e43808395c1cdc073e03aa017090d0ca1340b290401467b233dd4ce0898e0264015a43ca8a07b506301ad51adc86b850e781a701a7c06a103f721b901bb606f10375037dc171e0c06432e279440d028bda063f819150d200c9a030a028fc08b2207d046fa1c391c3c8701070301d500e520736039e01a1916ce85580587a20ec50f499884cc886e4437321a701a7c06e8037b09999159e4cbe0cb8a651196f0606528b86059320209f8607233d90cb88cb74344819001a1e0606460fa1b990c4a0d3e4c8b0cf6433e0321841541972181c8cf6437401be04be49e510340a1b994b1c8691069f030bc0dec33ba0de29f681bcf040e531a04ae8378a379d0d380d3f06e70181517dc0bef3f33040042eb212e1105c160a0800891e0261210902f0c1001128e844d025a01039108c127226fe24cb0b330c0e430c030bc2e94307d0c4c06250bbd045904cda509837c257b8607295cd0d3806f1037a01971196e867a433ca30bc0c4a97ae1acc97f60800a6074f9501234081c847c024f21ac51acc869c069f01b98fb2c24ed4a1686b146b322fbc17dc947a19ec867c4b1904c011af0415081d09474f7d9f05837221b991b9c869c069f034fc0dd006da06f39267867b218193e1a18161b9c7d8a137e04f1184f08673fed0c0e467b2307d4a1a86e84693a04e82820a1682c80119083341904190c792e0be0831a094887284394a1c041c0c0e2f070f0259908cc11c20dd0869c1aaf04ae468b013042b5430390fc210954fa30c1f85bd04c6862b0316828c4158434342abc0904970a19ec86814322a1be10d38376e0be412f22c4e295a346c36fe17ee259a191c309e171c2cfa181e8cf7463d018f818fc0611034120118380a1df86270c1f8200a12910e000e2f071d81045499e259a181c8d7e0378813f1189c32de181c9e54503da1ad5189c946e184e8c8e143d24d50d030400460721bc51bcc869c069f034dc0d6a06c0036d04255437684fc4314813a84afc41364aa218160dcaa4a81b9d0947467b21a241a2c065c46f3a83691a7e0da706e70934c2b5416690b32884e020c840e925a8400830c864584a3a33d90d029f3e469381a5412de1979196f06f804a3a33d90c0c860552ab01a054ab47e66181c8ddb037881bd041ca197219ec8faf084aa81ed0d6a86b8434e01a840de206f406fb87bfc32e413040d1024e54f17067a867b2349c0d240cb74f1d8679867b22fb817de1f99506d01a700cb88ddb424b055505470138452d421f846dc194419ae0c770c4504014607a1c391c3c8701070301c000e4c07480394810450a080c27445b82718191c791a0de819ea31783bee0d6a8d6e435c21a701a7c06a1037881bd00dd40df73e071f6b167d0907083d0a3a4a2d0a3a1eff1a2308230b8f022c88df843f1666834e034f83f3292d20d380d7e09f9069c069b9f3985ef20c683900395c13dc1462181c86190320027e949c0869c1afd0c0e4f2c0cf6849da903c302c1724110c09464238a8a2c38b41001128e88e60473824dc3bb4100520ba047043872387d0e020704071781c5809449c1a024a04118200230390de28de6434e034f80dd006c0060fa26784fd41c041c0c0e2f038e1e45867b236981bcc056a4345065c8607233d90dd006f80340a879946b28da6430c834f80d8027ea0d381be20a08143609821816468217520ab4299e4680181609240468098d04014e1b84a4858b840e858f8c2785d3a174911f6160a0948870e470fa1c040e080e2f038b07b984b3423f8294c34ed217427382074211c20742fe826341a7069bc2f6c0af8234e0c0d0431436f06e60c0d0400420c84dc8527a14a1105e26de080084fc441389f682002103909b892861a760d3f03770379c0c8a1972084a103a085810463c5210024852898f026401328159c2486032e21bc50d3806b5124a23b990f6410014920840a040b2442924623bbc0f440f573ca90400522123c180fa8040502041005924121e880fa807de486f04004607291a5133c04d0075b83bbc1eae0f5e0202079510d6a869c06a701b101b7606e4037881420196c845103260808416ac85b5180d0400522d23b3c1e0c07e607eb0101408101005434e036ec0de221ea465b21931010c91611dcc910a181c8cf65221232ec0cbc0cbe078f042650d6a86b646b721a701a760d3e06dd81b841b8e069e488b0a661f4d040045eda293834e06b5921b878d08a5c90f1135e09fa44130a4e82002103938d884e8026c09f685ed843f50dd0869c0372242a8380a338837421a7037e4336c34b41b885d3c84a0607421f8087810460bec301a080089475192a8d584818881702060239811ce095604ab890490aca240e0607218190dcaa2225191278d11a76061606fd0d179207024e90c0c9e2b1acd0bdf11911f5f84a3a8fd9129c094f02f8087210dcaa322469d82a9c1bf40cc71a2f0439093d087f043d04118247093a823d0a4e84b328698343410050880087b082323f243ea01f9846bc7d7e128e8c0e467b28f910bd00bd607ab843693c6886e55111234ec185c06de0b53040044a3a303919eca3a144cf0267c09a00eb703d101010101e21c8437221b950dcc8dce46e7a8c890d380d3b069f034fc0d42067c05ef81ad41aee0d4f036281b781bf406a506b301b001bce06d41014212b93f62065c42fc88ebc150c063606638345d0ac40917049da1309117c10e614f68da20a8204fa44370114416ae8b5642db08e990ac48352128e8d1742b521744097c24ea128e8cf651c9a15240a940a8602b528d5d1b4e869c069f81ba01bce10fd0cb909474607233d946f021c8437221b9544449e34519121a701a7606080617018580cf80bdf035a835dc0dbc22135014212b90b5285620fee016d906a41001128e8446022408db4fafc33d91b7e06f80340a19300bf02dda181ca22251912182017be81320800894746072267c09a207a207ab812b90ab409160a6506e55191234ec17be06de43d521e64f1c1a17837221c88607233d91976065e067f033fc1dcc0f1e466506e551a085d28200a303d147605024280a277c13bc80b611ec1ecc45d3a1b951a761b8a0dc8a319177f0e2f12cd091614cf0e06038301cc80e5c8cda1cb40731052305388200a1104087c1046128e8a86033c21bd10dec869c069f01ad40dcc06054303217e40be012ba17b68c3a3e24129241aa33da462833da1b7e06f810de05b882fb016283ebe85de437221a706e341358135e15520a780a9f0ad506e446e721a701a7e06f806f3a2009184218d80c0c9e2d0cb9099b33451150406f040044a3a1291181c8cf65156a1338133c04d0075b83ae81dde077903d103d180f4a0f5703d601eb81ebc0f5f02020203c1e9c879250e421b910dca86e646e721a701a760d3e069f81ad41aee06f806a7835780d8a06de0371037e80d4a06f606ad8379c0cb88cb643180326c0c98079e4340a8abc18dc0f3a421d028ec088822c2422607ec44566211b1090012b912ce096644cb21c784a3a2d590b6c05b506638345d0aca05620553815440cf084ae447f81309176c2e9e128e84a510eb0451822805098547831b879d487c144b28a9e151e0c6e0f6b075a4547875e8607233d9451c860d065d81978197c0ee6078f229d912d094690fe010013ff486e44372a1a701a760d3706e301b88444aa1e2080104e1048308a344a348a20ffd41c59361a87041c3f075a4222075e8607233d90dc886e54373237391b9e869c069d834f81a7e06a1037c0353c0dbc06e206fd01a941ab60de7036a0877043d40cb650f3088890c9806350617018580b528b5745a3016d80d02a0b9455382a9844b804004228a863511ae880e08750400420a85d68fb00714820021594448c840511290319c44447fea08008c0e467b232ec197c058002fb018110dca8d3b036f01b890f0c87fc4486a1fc43d509474607233d94462895a0773087711b7686de46df287e50d380d3b069f818580df006f2037f22019018a1001181c8cf6432f032f81e3c1ffa437221a701a6e0dc60207217d80b18177a181c86e446e721a701a7e06e806f3a1f2867b21bc50de4869c069d81be01bf40d170d03220d02d4a1b791a7606e5086d21aa867b22d1840a6a1aa434e01b951b9c86f8069d834fc1bf40de7068b886f065b41f500fbc80c62c5843f60dbc8d3b03729ffa8607236ed0dbc869c069d81ba00de40c1f464b0cb6832e2379d1a7e0dce3ff50f1e21330ccf183f04004607215d815de16a6128e8cf642a4815282b54160016ae84150bab07540d0d066802a8852882002251d088c044816ad04e904e78aba845f08d790e98e46851da1b487030e5f835aa87190e7c5598971c33d90d6a86b8434e01a840de20df7437b05f6436b046511b7069c0643186283152275813ae2aea09b430de0c0a85f840c51b150df10cb7432606818200227e913ec8421021b040e8fa509fa85ed8604827705018200a303d13bc09df0208a309d08aa07484c5a88db85ed818110bf2851e110e3d3e0eaa8e0f1c6d0e1f5085a1c1013be7ba63d1408af11b704014252222bc12cc8e2f438c21c650e020e06038201c880e580e070208a27784070140212f4259a080089474607233d90c980c960329085a10dc886e546e721a701a760d3f069b81ad41aee06e8037c01b781bf40d5b06f38307d0d029ff545ef811383f5c089f105ca103911ae84ae4fee015880840130a181c8cf650aa0307d185c061610a621a701aae0dbb03788840917be05f01010a1a05117c08d64fdc01138ff641ba10dd4869c069f035b80df42135107ca0fc867b21be04012068145efa00f82fb201d90901aed8372084ec30341005181e904f02d121685184e858402c904118607233d91bb606f1065b21855092c84c84a3c158010ae1462117c1faa095d0c0f4613a8161421a1d221bce8d3f06e720f18fd18516831a018c860fc381839e41a24322c17e00c0a860642fc9f99870fa842d40be870402791ee98607a38bd0e32a0c0438081c100e44074a02812140509bc4bc2181e8c8e030f050c838082778aa04303d0e1c8e1f438081c100e900e4710768c2782b0068686072814c196c85a9464b030b860fc33d90c088bdf402d0d5706dd81b9011ac889f0fe6232580ca47f720c0a85f802fca0da86678d17826f0502867b236dc1b7e06f805a381a050c982dda2a34191619ec86e8437521a701a7c06e406b701be80c0c9e8c212b06f1504fa1a70fccc13b84ffc381838e417e0340c245c26143268156e289a09488459045781fd00fb4259a0ff00fb707f321fb93d146bb60b9211c6128e9f7219ed0fdb47ef81f603d144a2208028e2f438ca1c040e0807220703a02e860721900409e19720fac0fce03f224a207e34263c099004c90802a1a701a8e06d804378b2f867b21bc5413e869c05ef81be0340c7950302c19390d028ddf469d86f98378a379d0d380d3f035a837383ca8181a181c8dbb0372018190ad21e5446b7235bd1a7c0d3f0375036e8183e85a40320816a5185c19720be07cfa0af82cba09488cf744670172008e28adf050b2153828241fb9119c3dfe0ad21e5450318cb785c30171011bc8470422c81f68f4541a70358c1001128e844803b621d6917b604c91026060684a3a33d90a920a96054b867fcd1dc6c5435ac18150c0c85f94043040143872387d0e02070403800391d0174303d2d580c274281254f83a441b900de2060442da8cb6830b0d17834e01b90302c30390dc886e5434e034ec0dd006de060fa19045ab410050a0089bb0208a1c010e048701070301c380e5808db4285051682812140513be5ab216ac9e360dcb08870fc510fd4374268d830347978208c104509c0309e110e1e1a110e04421e5f0cf64372237390d380d3f037c0379cfe04251d19ec8bdf02f81f4e84a3a18110be004ae46b7234f80dd443f63fee1a060a1a8ad6145f05ee0d0306890d0307f042e49f948302217e40b6a0b5646dda1a70fd84251d19ec86b5037c01a0517be060442fc816d4095c85a9425b036f91a2e8d3f0dfd05f60c0908774201087682fc0605842f040e8607233d9192c064c03290307d0d028c2e05ef8b578200233d91a8e0d5706dd8235d087484220fee0181117be0b4f0340a16e50df28d3b0dc109474607233d90bf205b50257235b90d708d3e035081ba81bee0c1f4340a30b817be16a6128e8cf64fdf217e00bf204ae435aa1ae10d3806a10378837dc196c8c860d03060442d402d3c196c8b764fc806f1837c21be90d380d3e06ab81a783e5a235e154c14223f32181a124e128a08008947445d822f8f6e433d90c980b6f0340a17c43024326c0bec2dda2a7c395e181c8cf6465ba1971192c064c3e8309474303212d424f4251d19ec86b5037c07a3025747b1008b27d26185e307e3dec27fe0d3836fe080284a4439c21ce90e0207060380038bc1c5c13bc08230401425222ff80e000e2f071d83a3c08228966442b016440b200bfb098d0947467b218190c0a8bde02f702fbc17dc7d3a08028584041b01689128c873a43830e2e8f4487f9834e034fc1b9c1ecc0303217b83e7c18160e709113082305f60c0b06e446e721a701a7e06e8037c0379cf88423d825c4251d19ec9ecc0303218150bdc05f902fc012b90d0286b843508df78d6b04008f8e828fcf9ac12b9201c1baa3d981f3f095d0c97064d0307d0c801a0617de1816128e8cf6435a81be03d8a12ba0800842e0433040e89dd84118f85a7bbc3d1485b24717a1c0473bc39dd27b87a2a08008432042d840e84a3a33d91a6e869e434e034f80dc80d6e037d07b300c0c86054f6304ae8583016c50e788e7b47030383c1c3c0e560f73a2b7c15ce1436132c04cc12cd10fd3ca30d3e037d068182f70349c340c11c51c3c8e06039481cf01d1c7b2e095c88f6093d0cf6487e81971196e867a433ca343c0d221a060800849e449da11f00914103a0e528e061c8d06e4434e01ba03c707b661a7c359a17fc099a0f45217d11c5e87010e8d0e470a0310743cc30a3f08e30481128d09860945058404df0121420f410050a04850144df013c0208c12b9089a103a17bc12e2181c86e646e7234f81a7e06c006f3813f113f4865c465ba31380c32307e17bc181a17fc05b142d92789c160c17d20bdc05fa0d0304014443821ec08800411438021c041c7c0728022c828fc0a18850d42aa84e48200a1291170c0b8702e2017140ff287f543f827a683d140459051f87a2510f604400f358104511be8700423301c0412cc87283c4f047c093d066214bd04ae423c849e8200a38bd0e3087194380838180e080e77073f0381c3cc604114232016402e0417c4340c123449dc79f4252412913cf6846402c8017010e7c8e7e4380838180e1c07180818a265c1334259a080284a44f35840c5132e099a0eb6825991c5e8719438081c101cee0e0702d8a1610208c10050e1c8e1e4380838180e00073c0208a1610115c16c60802905d0844841184dd850282f70d178607233d9192e0c9a060fa1a050dd48d3e0df5094744c7813202574303919ec865c465ba1908190e0c1f43250681854f813543c8815aa3c7a14320978259a0da28da6434e034f80dd006c00f1c09f6856f050e833d278b86f3458b0368c17e42574303918cc708a1a761b7a346c1ba20dc89a351b9d0556097904e1083d06e6433ca34f837b4379d1a7e373a1a7c1b9a17de12ba13ec842113f50aaf0a1b05200a050947467b215240a940a96054b81d900ecc0eff03c081e881e8e07d403ea83eec0fbc0fbe0254870843a4086300e9983d9d146e1d6202a101005181e9df9025121c510e2a8701070301c000e90070a0208a309d08ac061e061d8107908f07736080284a44607a12243b5e1dc604a3211e03b948701038701ca03b9a041143812381d1c1c8e0603820383c0e580719074b8309d0c28061c030f077380f9c9dcc07bd2147820ba85c902e401f651f6c9b140299272d5130c08da0d458966851f9a91848318bd8273070d4299410050e001d90420904118200a1291181e8714438aa1c590e020e06038201c001c5e074803850387c08228c27422b018781876041e424002599147e437a0800840142522303d170c05c403eca761508041d94438a21c553ad687010703026180e000e2f03a401c283ada041144b32309d0b080480030f041e8ec821c040e1c0a3f242704014607a1c001c5e07480208a309d3834061403e72718cda941005181e8a3f0909a41742acc070e470f2387d08228c274380838180e080412030a018700c3c0e2f039481c58352207ce4e319cd18200a40ac252410050e288716438081c100e000e1f0208a1158237420f80a841d5645c302e1c1f6c846402c8075053a90851e0eaa0f7a8933028fcea841224092807ce42731cd18ea0a17240b90059c03eca3ed936281d440251210b10e2887011c2f0489024a0710c3e741005181e9062423821c041c3e874803820309d0e2c0739061d8128910ac2cfa080284a4429004edc274e12e343a421d292acc87010382020780e28071909ec0128924cc04920d4908db8e55220f83a360f674290159382522303d146e1cf203e72125009448714438b238b90e02070403830385c1c5e0e3b039883a3c0e900e1f039d0309d209e07d942e2031b824cc042c42c80164439f009664457828fc46dc273ca03c33dd17fc055e0263229d90d302fee181c8a7a0e648128909121ce04633018d4183e86e9469d81b300a6484e607bd2147820e88b8639ad1cd1427303de90a3c107445c3017240b9007d94e220fb686072307d0dd0869c0372114f8200214c91b2e86cc434e034ec1afc0d3a36a90c0f438a21c591c5c8701038201c181c5e0e5703a40387c0e740c274827818500fb285c406370499836a48c0e4273013a41ef48c1f428f01ba10d38165643788192465bc1005181e8a3f0ac9055980a020c2747b3a1850146e05420e2d810450824108942c282e180b9205c803eca3ed918dc1b14022b071b00f9c9c75438a21c550e2c8e2e4380838180e0807060386039680e620e6e03850387c0e7408db42d021655092c09c6020f26c34120c0469452301578537c7069360e0e2f438c21c041c0c07380737816542d04100138c605324b5921a701a8e0d7e027e2108021c41001181c84e902740307d081c8dd7435086a0838021c091c0e905d4380838180e080b8602e4817200e280728039c039bc0e3207d947db21289128c84890e2101f3918dc1b1403380a6782522303d360e092602ca825990b4084b9025d01884187e287a090209062053040046072365d0d988d9a434e034ec1a7c0d7e0374835581b1e13b90288a144908c0883f064b813f10c6a307e09ca0a3f0d3803d9d146e054206371c14825221289128c892602400966838a04a28200a303d35c007944d9ca1c391c3c8e1f438821c041c0c0704038301c001c4c0e2f071d81c800e4c0e5a0398839b81cec073e03a403a980e140712039481cf01d1c0716039c81cd0376c8b8605c3817101f6c87d94df22316818be0b3f42c20104536a404f40f9d04014607a309d160e1bbe42f20179436a407ce4de42207808540857025022cfd0c381bd2022c8b678252233dd17fc097604b3212210be8855e055701a342ba41005082284f6422b02aec119c1b6f020f21350138e63ea08028c0f425126e510854061c030f06a444f741005181e9b9e462d069d90c38061e061d86ea809449a91021509ee8200a12910bc81b5203e726d94082284f6422b02aec083c90f636df1b944dc2a135013ec8d7e4360a1a701a7e06e806f7132f8200a1291181e84a244a3210a808229089441d012000b9005a044b32317c124e165608028c0f42f20473836a407ce4db28104508ac1b7843170317c369e2cfe181e8c27427b2161415760b3f420f21655119c04a4467ba24fc120c04800523025990a7284c6434c0674820023039181e883e027a02798184e8f7a430a0501c183e86e846eba1a700d420d7e0350013f1355e27da0ce00a664a7786798200a12910822883702c2020e80fb285a5025021224367889e703e7212650a648465026206c500b823eda09ea8504049316ec8200a303d24261ac80d7286be809f889f64d872184018be1b220238a68510e00905d4380817940e6a0738059fa20dc08b21622080085c902e401f651f6c9ab8421006c500a6407ce44f383de924c24ee60d381bc61b2e86cc434e034ec0de206e9277511ce360b0714438aa1c041c0c0e2f038510fa824b017902514129108e084714d0a21c091c0e8e06038201c840e321a9309ed0c0e46bf21b010d380d3e037403798196e865c4d758307d0c8207d942e481164238c3258192e0fb647bd21720119c11c2181e8c5a0d6806b510c3c309e080084c902b521b451b4c869c069f034dc0d8004fc442f810d02074303d35a00c27430e1acb874ba55991c1e059e07071a148607a309d18766a960802883e0214011c10b9205c803eca3ed9357009f646bf21b010d380d3e0374037989dd41001355c13ba43742375d0d3806a106bf01a80d53c209c207410010de28de6434e034f81a6e06c002072209c27e412913514870043812381d0e020e06038201c500e500721038c827b909ec9a9142cf011c108e2846504578966825221289128c892604b3212e40974287a08029a144208a167834f48701071781c8009ec94ab087d21289128c8e164a76a1c1039541c500e5004a24a7689468607a1944184e8c7643a421c0474d41005181e99ff0d1da13f818b412e3481281d211d2e921303808383c1c1c1a420d2c214681ef489de0208a115811b68465028a19128d0a217240b90059e03eca3ed9348a8641032e21bc51bce869c069f81b181b4e13db02b52559809921e52345a1a100ab307948543014f83428879443e72167809e0559a34021a2e42a001f191374687a0d381b920d380d3f03740379c9dd4309d09e409bb082318fc343d0c0e44ef049981ef484704a0381720183e8fb64be986e987078e0e84df826f8184e84f20823102502812484c0e448701038004738d0a4369d0cb88d3f1bcf04014238211c5085066a6181c84c902b521b451b4c8da7434e034f81a7e06e8037b0379c183e867943128cb78200a67ec25241005094886300cf4214681ef489de04ef85ab0204a05024391239190e020e060380038bc0e520411422b0236d08ca05142dcb19d50cf28f7a84dd1025887ea1ba51a7606aa06c701b302772051147db222e80b9004704387240950e0207482b0904ee03e7214f821fa86e9469d81b300ce0299a080284a44280a1c891c8e8701038201c001c5e0e1f0cdba43f50dd0869c03720453c08e084714463811940822845512cd0f7a4633810053350869c0372043f5229e06e94238211c51a760d8e092681158208c30390d8c06e8060fa311c0c48144a181c8faf42e28619c0f2884c90caf865f01ef499924319018d0183e86e8434e01b44cc8c6640150c15aa08008c0e4368a36991b4e869c069f034fc1a6e06e8036d0379c196e865c464b8307d0c30059a4218010d4207465d00c6c0a8631ff0de742b5234fc6d3c259908ca518a080084e5027701f3914f6056a4368a36990d380d3e069b8365c1acc06da029921230081c8435024f21060314c166a181e851a051b02b3c1ef498a60c7fa139413bc09df027705ab00f9c9906420901158326a870e470f2387d0e020e06038201d200e14072907238309d0a048614030e030ec143c841e42aa811e02d6487c6434e01af00d9409b7149d04a44607a194417fc08db4238a233808ca05140c8921c041c5e0e7603a4025990b4c0c274557828590e52872a472b238180e080e0f072301d001c2c0e7b0281217290c380c3b020f225d85b341291181e87220394014090a188a16430e02abc184e89664813074a8200a303d08228e0e470783a5c2d6c309e31b418f904ffa13501374162a0f8d040142522194417fc07224723a1c040e080700070b838bc1cae0e1f03a081045118e08db42382595908b208af02e5225990b78042c4244824b80f9c8670033ca53bc533c12910ca20bfe04dd8115813fe872247232391d0e020e060382038bc0e140729070f81d0411b684714467011940b94896645578287916bc041e423c012140f8c8cce02942589c33d434ec37ac303d184e9688316907010e1d04a44607a309d2d58874943a52231c1c0c0704046da1cb00e3208af0285145f820021005181c865105ff018c00c640634060fa1ba10dd28dd7434e034ec0d4206b1037201b300d40060645ed061a80a02872247232391d0e020e06038201c001c2e0e2f072b81c701c3e07410c3a81045107c08c702072236d08e09656421a81164127685ca424496678200212910824045602072236d08600465024f2259908f0596221e884ee024707ce824d0567d2d4884e5031b18568378865c860726169183e8d8e469d86e984df026fcb5443039280e13b90be10c1f8200a12912e621808426a026ec09bc09ba03e3260a1188c09df0279013c41ef4841143e721c011c0e853c038081c100e1c0714073f81c642ea08459045782599305e88ba04c301445094086c6423c01a700d94293a181c865105ff011c10b9485b40be1162f820021005181e865105ff05ab1184e883e04ef010a009e0074849cda3de90f9c87010b07214f00e1c0e7f04130293908e088db4365211640d3805ca435481b180b6804600a2304014bc9a113008b20456045781f652fea17f8438721c040e00041144ef03de9280e5f7a2f740f7a4a0397ef8200a303d18b404f20281254fc208c19442fbc8701039103a682fa205024238222e80a228d8e46c7a34ec1a7c063a437483668aad41005181c8c0f438001d2008228c27430a0307d0dd297c2469d836389edc30390ca20bfe073f817290b6817c2060fa2be80c82065c4379234ec17b606de16af0400437421ba50d380d3b036c01aa81b1c55da080284a446072194417fc0a1f04ef0277c09dc041143e721c011c0e8701038201c881cfe0e9a038c814f80a04863a44b32185008ca16b24aba211c10d3806e942e521bc40de80d3b02da032dd0cf28ddf0312864e8bb325e2c11b6975007bd2277c0a2804652e2704a44607a33dd17fc070e470f2387d0e020e060382038bc1c76072603a401d500e140729072381d100a048c5a0613a30ec0c38041e450f21431127e0480048382b580ab0050444b3217990d0c85142d7d04014607a5d081ef497504387238791c3e8701070301c100e00072603a401ca41c8e041142820140909e4050c430e0c27846da11c5117405114363236390d380d3b037881ba4196e865c49478326c7db41005181e865104ef0277c08228700438081c380e440728074d0236d0a04863a428a018702864100509488c0f432881468159e0f7a44ef0277c09dc07ce4b5605b8d08ca05140b89810450e008e07438081c100e440728074d01c640a04863a44b321870115e595e08ac16ec0b82814090e448e464723a1c041c0c0704071781c280e3807412ccd0c0f4b7c21c040e120e370394039fc0a189666430e01c65184e87040e9504a44607a38bc0e9009664613a2abc18760a16487d21ca90e08385a0948870e470f21c041c0c0e2f039482599155e285a080284a44607a33dd17fc16bd0208a115811b6870e470f2387d0e020e060382038bc1c76074803aa01c280e520e4703a20309d0a048c3b030e01079143c893f02400241c15ac055804b3217990d0c85fc098d0651038021c040e440e9a0281218e90c2816b2434e01bd0abac30391b2e06e805332337c60fc2f6c30341005181e89bb026f01045184e8e0e47078e978afb05a250a340f7a4b19010050948865105ff027fd0e448e464723a1c041c0c070403800385c1c5e0e57038501c701c3e07410b3301045118e59be2d0c59460e1c87010e9116320200a12910ca20bfe04ffa1c891c8c8e474380838180e080700070b838bc1cae070a038e0387c0e8216660208a499811b684704b2b222bc08b2096642e5212480b7810b2080284a4432882ff808ac10fa446da11c5107408ce02328172912cc85ae055784bc85578a1e82522236d0a3088af055f896687bd258cd0948845604dd827fd0e448e464723a1c041c0c0704071781c980e520e1f02820143111b68a16463f822e8155e065c44b321bc508cc069c07db21b188b1c589509a809ba0b1587c6860fa15000ccc58a60d381ba20a800cce033d2293d0dea8d3b1b2d040144ffa1c891c8c8e474380838180e080700070b838bc1c76072603a401d500e520e1f03a0810450a081266046da582423841001081c886f469ba1a706a3c1291181e8cf7432882ff8115e045904b3217290924042c459382ddc184e84c642b082b580d0c8646142f04004200a30390c600632031a01405183e872247232391d0dd086e943752375d0e020e06038201a701a760d3e035081c001c5e072603948387c0e820dbb037201bc41b1c06e0036e01a802b840411441f04e6d081c84140ae183ed90bec06054603215a417b6124d03eca116446dc16d0922410010824040e458b856e81ef4851a04dd95af822b0194417fc0471446da22e8119c0fb642e5217d8169c4a1e09488f7a4282011580a188a16446da31fc155e0cb644b32326c08cc3eda141e8508432204528607255dd0c600632031a0307d0dd28d3b0355036380d9815910280a4f78aa8c13942b16883e04ef04f6c08c0446e181e95510ab3014092b0813cb1ef504de184f04004607a14682772051142302211809bc09ba0613a1f1909e215410f9d14802a7315040a2306700cf30c0e4aad2307d1b2e9407034e03de90de206f40277032dd0f9c8625029f06798200a12910e90874a474ba1c040e080e0f038701c500e320e0e2a8b0c0e430a0307d280e0f7a427701f3919be053e14cd0401425221c891c8e8724438081c100e0c070007178387c1c5c0411425122519106c535a0a7814ca0e4414060e0087010e450508432e21b151a761bca08028c0e4607a141421e214d50a7105465137604de04dd01045184e87c64380231180e02071404a3211e00a8010dd4365236590d380d3b037401bc80dea0c1f432e230bc33d41001181e850244ffa139418b40c27430a053ed0dd086e9434e034ec0db006aa06c701b302a020f7a4288a4ee408c08424041f85998a55813b8094487ce4244814f887a43039183e940707bd252ac29e88489094504ee03e7214f821e894b946cba1a7037a4129108ac0480046da1431130c051404b3214110e3487061c9f0401425221d210e948e97438081c101c1e070e038a01c641c1c43920900437e0ca2051a056783de92936050244ffa277c09dc07ce4a5581289128c8489023c043d11b2e86cc434e034ec0d7806ca037a01ba4296a8701074d018e9181c8614060fa337c33cc1005181e870003a401045184e8412048301850136e436e08028c0f438a21c550e2c8701070301c100e000e2f03a401c281c3e04114613a30ec87d41005181c8c0f44dd813781374041143e321c011c1c8701070781c501d2e09464613a11e0188c10dd4365236590d380d3b037401bd40cf48666183f04a44607a20f827bc145c0a2ea14681ef489de0463827fd0a0288db426f022bc0a141462438081c500944849204b321c610e328e06038201cb00e940a2e462b0c278252238bc1cae0966455f8516893314428200a12910e1c8e1f438081c101c5e07160251225190912042a024a0124808f009ff43e722599090207c6429e043750ce006ca4533a1a706cbc303d08e088db422605008282c09ff4280a1878080084590285026e80fb287c64a1221bc50de48de7434e034ec1a7e0d3706cb03738081c8bdb047f018190ad04376181c8c0f432e232dd0c820649060fa3118192e0c2747bd21d25145c8e060e59040146072303d09ca042a04ef013c809448f7a438a21c040e900c27430a0307d192e0cb7428921bc50d381b1a080086e84374a1ba91bae869c069d834f80d420dbb0378836380db806a0065ba10390c9213eb07db21690171e07d9457d9101832882ff80b6813db064d827fd1ef48459028501729145c8e7f43808e5783912412d0e0238be09ca09de09dc8f7a8200a303d0a340f7a487884f2408228e0e470783a5c25c605024280a137813be309e094889de04638140511b692e3445781d210e948701038201c500e3204a24249096688e10c0e828d0326c289410050e1c8e1f4812a1c040e08070003a401c581c8e12e30251225190a02841c021504118200a2e180b8a1213482e83ebd0e1c870103a404b8c21121074082311890992a1468146c0569056783de927028b8702e20171424268fb643eca3ebd0e1c8e1f422c840950e02070404dd81d201c8e11190971850189a484df87d7c4b50607410010802935209ad21a701a6e040e420902bf80b3486d9436d234ec1a7c0d4606a781b980c0c860545ed81f65114e0459091f84d790e1c8e1f438081c100e000e47095184118238a2e3c0bec3eda0e4427fe0db00ddb03788166923ee057c02bf0191432cc10010dd08dd7434e01a840db006a002cd22bf820744cfc0cf4932f466701ba10f8c869c04dd01b90204a4caa080086f4437b21a701a7c0d37035481b180dcc040e4995210480e1c915b438081d20971c30390cf4867943328337860fc1815229e05f60238223387db41001261084120207234dd0d40869c035081b280db006f106eb84c30196e929807d7a473826221025022b0471826a026f80f8c854006670a4f82e28484d1f5e89bb204b04014607a4a410e1c8e1f438081c100e000748072381ce4082292ef45c302e1c0b8a0fb647d7a1640204a92e3059fa14050c4204f2184f04014607a4b801f5e902548e704b8c0a028857027902cfd0c42309e181e8639031c0c2782002303925a012be065ba1bc51bcc869c069f034dc0db4040e42cd2166515fe0b16183f040043742375d0d3806a1036201b601bb606f10350016690cb8840e420c82bec15fe082e05078645820023039181e9298436c21b650db4869c069d834f81a6e06a90363035181a9e0de602072456d0cb88afe09510307d188c0c970613a3de90c3c09de13ff0c0e4607a18500c32064203208309d114e0c5a088909ff8200230390b348599494301898081c8aff183f121324f30c0e45c7823380fb28f7a43208325c60fc2e3c818c2d1c2dcc30391a6e86a0434e01a840db006f106eb81665196e865c43130186060fc1001172e1225491f0499808e091ce07d7a497515fc040e469ba1a810d3806a1036c01bc41bae11f7196f08c70232049351ef48fb643632326c0d3806f1196f040042cb016690db086d9434e034ec1a6e06c606db835180dbc040e49268236d249811c21174459e0898123f04ffa391d0e080741092183ed90b48443e0ca20bfe02da011642e5413508894100509ca042804ef011c11ef491ce07d7a48c00b3486d8434e01aa40d8c44f608008afe02be010390fb28d3745c781a701f6c86f1064d8cb78200a10450e0087024703a38390e020e0603820383c0e280722039c03a1c1c4e0e6f038c83a5c90742e18170e05c407db240c43ecc100123d0040e469ba34e90d40869c069d81a840db006f106c70375c196e865c48f92139423ee0faf42f20473808e2919b08e10c0e42cd216650afc0626183f0c0e4607a140513fe861e0613a31180c700c1f485d0faf8607a2ff823b491e004ffa1878184e863823b70c0f45ff03168184e863902ec05e682812140509a804e508d6011c511b688ba08df047381f5e8afe0b350c0e42e4017241f6c87d948a7a1b911b9c869c069f81ba01bce0cb7432e232580c82307e181c8c0f436c21b690d380d3e036301ba01bcc0511065ba3de9119c09df07db2309d192c0614183f044c08d303ebd15fc059a48ce86d982f2046442330869c03630466c08e0914f4372a34ec1a8c444a1174119702888f7a8351111282522119409dc049904b3212e42504303d15ee058003eca172420620b3f462f85958200218c02200040e4209044e81f5e90fd437421ba50d380d3b035101b900d540d8e08ad8458822ea8b86229f04014238a11c1089808ba08b3810450e00870103910140909a8111242c0115c8463811901ef48fb6464d8a2682b4819600c0c914f05ed811c508b21f660802870e470fa45250e020704028d01c001c8e0f7a4208a2778280c17200b920fb643eca17d817b6301a0802870e470fa1c040e0807000723810450a0289de027283de90a228512464d84608607217140c640634060fa1ba10dd286ea434e034ec1a7c06a2036c036ec0d540d8e036e02bf8165e858a02d203ed908c0110f02812140509a804e508892113022320f7a428d05118200a233813bc08db4208a1c390e021c02083488fe04dd07c68200a1c891c8e8701038201c001c3e04114232011c111b68b8f022601f6517b616aa0d4086a106eb830390c620c67183f04a4422b0107911b68480023289668272813b80a641f3a080284a443912391d0e488701038201c180e000e2f070f838b8209604a244a3210450900045604b32261846dc135013740a4e0f8d0947467b217a00bd2181208008c0e422102218202c8a370849042cc081c8d37434f21a810d380d3e035081af01afc06d80378835b81bae1095484c8171418de0cb7432e242e50c30166a181c8c1f4627027dd09f88a7e09b90400460721108110c10164849010391a6e869e435021a701a7c06a1036c01bc41adc0dd7084aa171418de0cb7432e2190821320c1f4313059984a3a33d919fc0cff095d094747ef03ebc25741001181c8576057701f500fc290054826a1a7036c4100520fc0946438b238b90e080706070f81ce808e288370b450401441b020e808e290640b4504a44238a11c108b008c612cd04014834812890e2c8e2e438201c181c3e073a0238210a42d0c1005109e08560238216851c3e87040e730401438701c5008e0884f094507004703a1c040e08070e038a01c64094489464252211c508e084b904c3096682e482c1c2d14171418de1662080284a44723a1c910e080706070f838b80944894644278124811b684b912cd08ae048302519181e8714438aa1c041c0c074803850309d161c107a080284a44238211c508c80466045701160082289664703a1c1038cc303d0e1c8e1f438081c100e900e470281227fd18b40639184f04014252211240894236e0800894747b381ed40f72040e425721a791a7c35ba181e8a5e452d230e8148e8c27439721c1874b41001128e8d37035a810390fcc12ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18710 22805 == neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18710 22805 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 87, 88, 97, 106, 113, 121, 128, 145, 173, 193, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b44 b48 b53 b56 b60 b64 b72 b86 b96 b124
