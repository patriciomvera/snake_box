import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863536647)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 44532435656713)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 97316511015053)) (.fork (leaf 97316511015049) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 1220629))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 1237015) (.fork (leaf 47832447000599) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48930482233367) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 119309428007061)))))) (.fork (.fork (.fork (.fork (leaf 119309428007049) (leaf 123318403422882320981606536)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025421)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723173) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 61026049777679)))))) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460757) (leaf 131781917195880447467733156)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))))) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 1646665) (.fork (leaf 48933166964745) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 59929625468997) (.fork (leaf 100344237589254090412032012) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 52232238784527)) (.fork (leaf 61029271330887) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491847) (leaf 122609439662223)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327403610195) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 119311307415701) (leaf 121510330671253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65427317907527)))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 135804250415303) (.fork (leaf 122609976631495) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882121) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374))))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 122609976598687)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 141302345490653)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946257)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615707) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))) (.fork (leaf 4260177) (.fork (leaf 4292945) (leaf 4276563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4506033)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4456927) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe532944bf81d041dbe0f1e03cd21e701e7f4a8a09248fff298fa239809320e7e076f01e011e0c0786a5450fff2985a14940e920e9603bb01e400f940f9603e801f490fa80faf28aba15d819ee060c029002db8097d1e2ea5ca85ad2983a1d0296dc1005124cd3004413012840e9a0759a5790fff297a21de40f028f07078702db81dee860d2936ada8009fc1d7a1ffe52e12977a18b4a5443fea1ffe52eb07fb83efe96ad4acc16dc4b6c07eb01fb40c1945c60bacd2a9296f217a00c2007e207ff52d5a96e21e6695054b651e4c07a0a53d52d443bc83c1c1e1c09fba4df0fff296403fdc1ff40fbf03f014af80ed4d2a107ff942b510fe1faaa57652bd296121f940eca84fea52f52a2431681ff80eda84fea4df074d030651518200b4ad10828074d28a8a1834a38a3a7ea56487e5a54505d66951217a40c5a07fe04fd949b50c1a51c50fdb0fff022001cf80e800755475783ad813f74a5e13f749ce1fde09fba53909fb03cece5087ff81d501dfe07f447fb14a351d4c077e079783eec1f7c0fee03fd149b50c1b46620800d288420683cdc1e7d49be0baad27f42ee81f600fcc528125b607ec82bb06bca92fc1001a4f688160757526f82eab49c9176e07d507e3012f896d851851fad060da4db04006937210300c1949b60c1948faa41a520817d903ffca4ba8f1f03c903cbc0f34879c079f92db01e4e8b6e283ca12f9716417590cac8fff292122f38179e0c26030a019900cca0eaf078301ff11daed24928b8a3f5d0b5a0598025f45d982bb146380fe28b6e067b9487919fd45fa1ffe523d03aa81e000a41483aa4668ea603bf03ef81fec523442d6945c50aed466a96d93dcea45c877503bc01e1896d943f6a426521d25b6017590cac8cf728bd345e50bd2063106330331c0edad18e07f3346000a41478a0e94074c075b10df51cf48b2f02cc01d411d3cc7db97ff05ad2907a3ad816dd45c696d9481e19ef4796080289264413012840e8345ca19ef481a16cd45e60cacd203433251ffa8ffa3cbc1f7c4b6ca335052007ff947d8a3e0879203cd21e7096d851c51e4f0fff03a601d551d5e4b6c28e2cc74a8f721de28f2c3ffca3d2d1e468f2a2d983c0547951e0c4b6c28e251e48326d1e28326931b81ffe51ce42ab01de41f2e0fbb07dfa1f880fca51cf44bf147410aec224810cea2cb81f6eb5df8d1751c50fb551900ecb4b6c28e423ffc0fc08fc728ca0fb6a8e323fbe8cd4beca8e1c2db810ff41e61ffe4bfe28df92a8c3f5417590cac8fff28d623098184e0614030a819940ff88b6e025f146bd10fe22af68c50ed7a52b342c5a2f74232a34285d6432b216d0a2f4d07943188319810fe22af68c6876d87ff83fec1f4c060c02da941e5086335861fec51970fd350d50fd30ea603bf01f428c1c15580e9c077a07e750fea5ff019363a9c2cbe87ac36f91b7e4c6286bf0dbe46df931881c5e1ac70fe30b6e1716507987ff83bfca1aa1fd219fc05b6a0b71ac76467a4a28717c140285253a0e7b9c3ffc0fd48fb607eb81fa41dee07eda2cb0759a2a3516407db03f5c0f9c07e903ca03a78a2ca84fe0767225f8a2acfe32a2ad3d366d40515d228c039e88a88076928ab463c827f0166086fa4bfe021c8f85a2f4d2db03e6d2db01fac4bfe05b7833de57cc1005124c8fff04138105008800444022281118111c04a0073f03a580eac8758075b81d70a27acb6c05b30e9f84fd9441996d80e9f6821a10c4a24a8cfe289313cdd146c051e028e03a390e90887f17f5a39ed1b8c0b2f039281ce033401d460aa3379219ee0520287fb2ff8119c47c6496d2349d0d2ac912265b850c90d000d07074721d15131c069d06830363c137ec6a11c70813401d0e874844ff014c814f404e9486e89eea5b603a7da0f2843125ff014806670087f1cf70b669d070ef645b3141e5097c3c114371237180e71396e124ccbfe067b943b5127e0784077ba2dba85ac1959a1b8d0e6433201d641fae85b6a1a750e4685f8e9fa87023fd80fd285b69ee70b6f285413a29a18a1fb697fc50d903f4caf9a85f943511fde0ff605b74f7382da01759a15050c542f002f1c097c50c92631142c5a0fb423e97fc0431043f8f89c76bd2ff89d14d0794218821fc7c4e1db6124ccbfe025081d640eb80b6e282b210c410fe3e271cf7507942188f89c10fe1d7aa15ecc621daf4f73683c87ed87ff81ff01ff607f4282b07ea87ff83e990fac07d99f970926685025305093a4b2a08029b2846eba1bb11b7e06e1037a038d80e00336342a682a7c2a1209d7420b21140654c4952918a508b4280030d87ab419340c18508546e3142009d3e1ed60c5406f2038a03958a0fc12460dda06f62f710c1f8bdd0550054b818309d3f395a0bac865647ff941590c5a0631031903198198e0eb603ae01e181e1e0f3f07d781f940ffc05e102f203feda0b084fe025f12ff898c40fe6682e12a900c55232a19fc462746e301c8172ac1db512fd0db21ffe504d429281d241d2c0776078f01f28a0721f4a0baa8fff2821a17740bbc075a075b83c380fb050391ff505d547ff940dd176e05dc075701d601e0e07d507fba33dc097d193a19ee4fb704fd81005124c8fff280ca20980880044402228223809400e7e03a081d340eac84be23ea81d4598c40e7b446facf241bae86ee46df81b901cdc07266cfd0fff27e41404c0f00078103cd4f9597d9010010baacbff27e5812f89fb684c00260826180edc0795609c93df1165e092665ff13fad2012873a4373018300a400def1661a1a751a7c8680068381a281a4e06d9034681b4425b44c20030c88fe88bee89563f1f4bfe2667a28d8148e0522078ba1e350c1804de434ea1a790d000682036c93e0186dc96229d128eef27e89333d146c414c27be32ff80c9a060c8e8f4bfe067f018300a4040d223a2cf7c83ba83c7c1f2f3dce1ffe073e03a501d5597fe0750425f13ef10c18437d45979034a7be53ee80c190df60ea08b2f20a64f7c87ff827dc154c0aa702a813eb50880073e03a508e503aacbec81ffe4f8727cc21d041e3e079a65ff019340a40060c1661b22440d3a87954340030d80f10861904ff08fe83c543ffc9f26075607d303efe7bb41005124ccf894222022380e9a47d503a8b318866e639ee9ee68f974729040047ff8205c08180e7e03ba919383c04195597fc0d56036d421e875f01d941cf4075d03b603b5a7b9c148019ee060c9ab504014493219599e9a8b7a05bd824f80fd2cf4e272d2391d0e4887254393236fc0dc20dc60372036f81c6c06e9037901bb89e9e8580263101da512fc4f5242a8011c93650083e08ad04014248b179c81fd24087ef522aa72d424990cacce8a4294814a814ae049e0330033180f9ccec1679b03e7d9204c8f1467f13cdd146c051c028f01f05471e1ee60a4937c60b000b2f03b2225f810fe4ef3451b015400aa40522052381f050f72860c048b817599e240f5e498caccb108c40c4f06eba1bb50ddc8dbf06e301b900df80e06072781c500e4c0bd745d3a1596118c13b809a24ef603d2a17599e008dc603710373c1bf607140394080fd719688bf02b9010c10c00136a0dda07250238a6ca1174e85d4458f836f9167e13d815f54bfe04c79037c26f53a74080285d6674b13b4d1b8c06ea037681c040e5c04724238a22fc9da80416422b236f90dca8dbf0373037d81c4c0729047d13b590aca14eb02bf22f9c275418a8187d0dc6107c1006080286e2037901c500e5038cb4248a5ead1bae8dbf038b038d81cbc0aff27618ca9881fc17590c54ce2219ee064d0306012f89d168580263101d9110fe4e9e42a8015480a444e9f07af24c6508c40dd74376a1bb91b7e0dc60372036f80df80e06038b038d81c9e0714039302bfc174ec0f584634bfe9d334e9b4280030d83d2d2ff89d2ec132606f0d9f87af210052632b7f946eba1bb51b7e0dc606df01bc80922842e207f48ee1f3f0cf7025f13a195c59193a97fc064d03064af98200a17591ffe055902ad02ad80f980fbe03f021040082405e507db212f89cbecc6203ee317fd6376843106e3037ec0e18071423c7a15f119fc052403030cd206716b09c0723a36fc1cbc3b80997107665bf3221fc154e4c7e2012b0ea124c865642de02dea456417590cac8c27030a81ed566583b5e080285d647ff8261c098a074203b801e440f320f3643cf01e84103e0bc6272032db237a538a90aa0055102a901490124ccb6c03ca3310198c40ebf443f86c186cfc8e474393236fc0dc806f40377011c508c27e3e9c1e8a9f05538155019fc067e0804a39b996d80dbf03ca21ba01bae0dff0396027ec124c862a26202160098c40c3e075fa13a810fe047244a70456832692db00f28ce0126202160098c40ebf44bf132b90a000926443f937f4d36c27dc09fc4cae44bf0ebf84932127408c20b9705d3a1c910e4c86e1037201ba40ddc045611bd04310200a24991ffe4dc8422201114111c04a003a081d340eac8cfe043f812f81cf6cc6203a8ac71961380dc6039407dc571fe85d6432b337309b9c0bd7431c82b1c0be8066642c331f1c737419590ced37260bac857103008592833a8b26832b23ffc9b808cfe067d819f01f4c46ce0ccd4db166dea3c7d687536ed1f2f23f25a1ca2af443f812f81b7c876446df931881c8e103e1f3f0fff25ff01e681f4c0fbf26d024cbd0db28db643400341c0d3a0d0606c7933581f1c93796f8f0fff25ff13585455e887f266b0181826f28dbe437021b890dca9f795c8381da91f1c86c646c72363d0d908dbf0370837180dcc063e034001a081a0e0684070f0399c0df20dfa0703838dc1c8c0732039e01bd80e700729034e81ac01a5e06ac034a836d80d52065462fa84b6899604cb503df21ed174a407aa44ff024999a760946453f01195b57c3ffc9abc4d581fbf0fff263101da910fe4bfe02c44a4887ff92ff80aec4a455157a21fc10f406e043712371d0dca876a4370837180dc806e6037c837e81c2e0732037b01ce01c1e072922fa934a15ca6228b02924cc28249224990bac865565ff01274128e049c429c023fc203a0cbe466f0eff9173c064c4457015c40c022c9e99b80ac6047b024991ffe4bfe04a33343d0ae00571047d01ef9140e2e95233683e3914f6152642e702418096a8465047d026d8140eec0a0924892642eb23ffc97fc22af443f821e81b7c86e043712371d0ed48dbf0370837180dc80e26037c837e81c2e0732037b0383c0af8894662fa8255899b808fa048b01ef9140e4912174a919b4093892da07c7214b814f63b02428c213400c0009b644dfb272809dc4645466f0c9687ff92ff80a440a4707c732a043df48abd999c86e242a682a7c154e0dc69499064d995d06565157a8d0d1b7c86e24fbca36fc1b8c0648073381ce040ec199a1b7c86e24372a7de51b7e0dc603730399c0e7007294bd13b97124d069548fa13878268829bc0a2484dd606c854a82eb2e35c32b530fd08624c4e265321f281f2c4b6c11cc07cd8200233dc993e840d03c912db05a283c9e0baa8655664521774196e075a03c281f98175e0caf25b601fb198a0076c427f014800c184c8b4597923b83f952ffa2b8c175599088bb707e312db047303f5a98ca4c1c2637131d098e24c7743ed23edd5c9409fb263c09ca83b2c1662629d2db00c184bfe95470400440b12db074f531bc0c1931ae09fd31860800840c25b60ef6a5ff12be50eca87da4597027ed6c6415d85a28c79071e74bfe97194bfe05979314c7c4e9aed43632363d0d928680068381a181a2e06950342b8db82eab2ff80bb0b9c65af2925571e7097f03a003b780f200f2603ce81e8096d8079444fd818309882087f1d7f4bfe97ad48ee0f2d05d66611225fc0e800ede03c803c980f3a07a005e30179896d8079444fd818a897fc060c1c79a37180de40714072b0307c0afc8ac603cb327501d7eb8b209234c1e43c94b79832ab2ff96b95306896f2855625b60fb6a5ff015d8980a2a1442ab01d300ef00f9607e301f980f60c5ff6604a13f0165e0cf718cdcb7f8200a17590ab2055a98034c0347cb4b79a5bca1f9a60044c7c3b352ffa5fec160248643cba32e4175597e48bb703ce83f180ffc4b79568683f5983d609fb8c5d05d6432b32df897cc85e902f5018c40c640c66075b01e181e7f2dbe080285d665d7225fc098804c503a003b781e4c05e6075fa13f8975e857625ea0183093a848ef0f2d4bc5430312f409716c66259fe8b2f217f037180f2c86f2038a0399867168491485c4bb88493327500f2cacff578f066981b8c06f20248a23d8128c8a7e025809ee832b21951194e8afb4d7f82d5c0ccc864c466bc156a5b607948200a1759970c855602ac81568156c074c03bc01e480ecc84fe25c703ed90b304b6b03ee2c270334c338b4723a1c911b7e06e1073701c6096bc4b6a07a721834087245e494ab057622ffa2cbc93a8937943632363d970a1b2648012de60d000d0703430345c0d2a0685828b12da8c454b7a44bf81e481e7eb63696f0ae360c18acde0bac865642f4817a80c620632063303ad80f0c07e502f081792310c15da5aa413fa2aac195996ca862803332170a31b424990b248590423288d18128c88a70b0b0549096d2349d0d2a868006838367c1b1e134c1f22062c8200217551ffe064d067b8305c964a897f02600130409840986073f81d040edc0edf078f03c7c0f240f2e079781e691e6e079c079f03cfc0808080f02ec812f896620ebe427f0166094b31a66119c09fb2596a16b635052c99165c0795572509ca86c84458668a54a598d4105d5432aa3ffc8cb84b0b4316818b818bc0cb7032e81d681d6e0785078701e800fcc07fa05d7832bc1ff484be258681db143b8dcde09fc059894c51234257e12bfc96088ea621b792bdc3b4c3ffc95f20755257b90d843b543ffc0fa04af90fa50fff03bf01e01954684be95ed04fe956b4aec474b83bb80f2207cc03ec816d095c00764427f465e84fd81005124ccae704774adf874b12b8816bc36a025650e7b82cc039ed16bcda8295544ac1256d21de01f2d2ad295a2879003ea118b90b300b2e0763a3e799586da8295688ede078312b1c9590075d652d014800872ad6e94aeda820b30335f43aeb1a190b5a370a8aeb074003a603abc86fac68f5a22216600b5a2e4a073d29ca86e15070e0b311976955e0b5e1b5011a158cba3b5e0b3005b42555a2d7a2a250df9fc643ad80f0c0faf21c1a166016bd0e020aa518861dec0e9e07eb83bdc0f280fb603f681f381d3e07cd025f129dd119c04fe253e92a350aa04a8e42d690569086319fa0a411f7a0a4046b042d692a010a440a47253fb07b51f0e8f774597810c474b119b694f0acde146c052287e50552029011ac10b5a36e24218c6848767227ec94de8aa7029011a150b5a455d835d4a694804a1ce11b8c06e2139540d2a53311a150b5adbc2146c468542d68b0ee10ed295c0c9c86d546d7255250d000d07021b457882d6c680859b816b62eb416b62ecd23783f8cf2a82144462d43632363d0d000d07068b81a55756c1bd80e20073822fab6b082bb1290c94800fff24e60fdf82c0127b4947e84be8c6b0fff24fc215400aa20a9702a7127500ed4c9d307ff81488148e0f8e43df2321893f48dd7437621bb51b7e06e106e301bf00dfc0e06038b038d81c9e0700038a02bfc7196ca0f03da229bc09a24a09467fa1a0566a4c0df034001a0809bc8d0e035601328723a21da0bac84622314108b517ae8be6846304004200a3ffc09dc04d104e39037c09bc898e04c7813280f54840e4274a108942c43ffc365082721ffe49d024eab27bc572604014238a11c9117e4bce1ffe050041390dbe4371236fc1b8c0dd7037801bd893c685541999c9d0a31a9275d0aa0092647ff814881f1cc9d803b5211c9129c4b2a165f05a21ffe49d203b522cbe0a7525264bfc1245861d0d1e1ffe04b623ab825ec3b541600928127160b9a0a7b025aa28b908ca26da0c184988455302a9c0a98499d42a2925249376c2f9931d040047ff81da913fe0500217c81ed10f549374195c298011b3e86d04368a1a000d040d0706a7835581a1e0d3e047d01ef9131e04de426881090345a087644178a0e87ff90bbc931c076a44ff814000f6887aa49ba0f2ec4c008d9f434001b648be4db221ffe333858d10f2b40f6889fe0f5549744200b17d50de886f646df837181c4c06e292b305b01c750485867d6065143282b3e118fe0641034ea1a00d105256092c0049147ff9252d124c8fff047d011f011ec07be614da36fc1c4c1ec54371237180dec09464483492f8378237991b7e06e406df01c5408028ac681ef0fff24a5325390de086f246df837181b7c4910248b876a87ff81245922e43480ed50fff6d91120d42d80349d0d0006d50328a194118fe064133f7055002a8827ec925a8dbe46df8375c0c180fff249a8291c3df43ffc66f2076a648904b680a440f8e4643492487ff81488148e0f8e43df21830190c4918248b2ba547ff2945a467fa1a000d600d97036a8327918dc06361d290c37a48b3244896d43ffc0ed48ac6023e45088693a840434ac1bb40dec040159560926a484924051f2f240a1e3e0f2f2477233f891dac62542a8c149a47c1238491fa85512476c8eea47dc8ee825f377397e48b9bd1b8d1896124c84a2025f123c519fc05241b2eae6f867b81832440433de460433de46fc24990cacb92142de017511c8e872546df837181b7c0e4f038a33c4833c833f80c1923020bac865647ff830980c280664033281780178e07fc6467241590de88dbf07179ac785bfc3e08315114410aa405242313ad4241b8c0714072b430786df27aa00922c3064553c347849321959914e85bc05bd02dec1dfe079907df122b11c8e87244392b22a81b7e06e106e30393c0e3007147f5305d142aa05d08723a36fc1b7c8abe9130855603bc83c980f940f9707dd01f840fc847db2448a25f813f6076542904753a440225fc1dbe0f1f03c911f6c8fb22e4a18ddac6c91b8c0714038e81c800bac8b7f05630cb818ffe8afa485da17c85caa8b56166d465c243ba14940e92077603c803e588fb604be8c9b486b43a601de80f98486e22ffae3410aa8131d666704be043f814823c9c148090c8875a078701e800fb047dc8fb50926432b31fe50a540a56052b81d280eea0eee03c881f540cc00cc6025f027ec902a0764641a8100516fe0ac6223621548154e047c2423015f915f48572228184168200a38990e2a8dbf0372036f81c0c0de6020b212450858042e0242011f813dc07c161680f5e821888abd1b7c86e046e3a36fc0dc206e4071f0391c1cbe0e17039901c780bac8b7f0563111b10ba2855202e402cd80b428916047d01ee518f6ae95233682efc0f828c960a31087f240922a9d9e1520410aa4cf0a08028ac62402815f915f4847c21ae8375c0de00491628197ab871321c511b7e0dc606df01bb5a9a417590c5414e702bf22f5d34c0307e13f605d6431511f850e800ede03b801e74178c05e6056311f948fd4855423f4333383150c6ed1b8c0714072b435b843f83afd8f2684b68f8d47dd17d9012f98f351d5a37dcbec8097c8e62097d18de8c9885541999a37180dc4c78e16fe0ac602c2a38bd0e30871946df81b841b8c071c07278389c0e402e3c0afd0dbf1c5f0401449331e81104e0414022202238097c47ae42188cce1165e075163d98402433408724437081c623d8439b91b7e0e2f05bf82b182c2d1e85638c8dc6038a01c740e40072823d28b8f1737440251cdc8dbf0717bfa9a3ab87518200a17598f2a479842ac81568097c3c947c7704be1fcc210c599c42cbc097c478d43ee2c7191b8c0714072b3bd8a3c501e585c5919320802892642eb219595c9431bb46e301c500e3a0720072b01cc08eb0898702628207c178c05e619a411d6c158c0b7f23ae215c0166c05a1447b023e818f68946433f0335c0cd40b9719c5ab9410e4886e1037481c000e3004544d63a13a90b1c054c8e83062a67650916031502b1a1adc8abe32642cbde4a42a98154e05508e0d0fff02ab01d341dde0779079303e5c1f760fbf43f101f94097c4745112446cca384a16b48e7685528dbb092642e92391d1b7e06f4037c3906a38691cdd340222af7f51454a1bb9a8bad1f6e855002a70291c1b8c0c360371037dc0e28072803d328abc124c85d65b3e8d9f9825e8e474392215986f62056506df81b84133e0afb45eba1bd00dfc0716071b01c000bfc0aff207a81641138e0b97219f04e985978b8b059fec0d61f6f46fb45538154238051bfd0e80074c21bea16601d3c8b6e6ee7468542002175512ff1aa68de6897f03a001dc01e4c46ac1fc622db83ca51ba10e7c074c21bea1660165e0e9e43a822db8638cae2c63cb040042eab1ac10aac0aaf02ac01de48d988b6e236c11b6c3dd4919d8d9c40268da28522236587c2852391b490a9a0cfa1233b1a5d157cb45159bcddcd2012b6e2439c24955157c964d0cec12490caa950e464301b550dac8dae434001a081a0e0d27036101b641aac06b2096d01695169e84ad024e214b80a948539050f832f90c6c08ef0a1104014493223b88d571a160b30f186080085d54260013040984098603c901010101e05d98d3f145a8c9705200ccea1488148e2cc343c6a683878bc148031c0b30e0cac8dbe4371236fc1b8c0e1e039c04024bf550df5688885981b2f8e7aa344ad9cdb26c2cb81f6eb6426c9b37370ebb05b47f190cf7233f91a008cb919fa8cbc3bda8cbc3f5a8cbc07cd02900cce166b68b2f19a40c6ed5c940dc6070701c308ccc0f875d2c119b411f43dde0caab7ae5ffca19000c840cbe461741548200a249911f4041e047b0281c128c8a7b728705988bb311d58bb50fff02dc01d481d4e0efe03cc01f441f7407de07f3a1fd80ff24634231f87e88306014808290fe32080085d5480fa26fd099204c8452d069d469f21a001a0e0d5f035919b1830606bc48c7604be7f190520067b812f84731053e5c948abe0c3c1612829efe320aec04be22ae01da109fc059802da45d99c6a8c47560e808d7576c046c9b5c85d6849321bda3124cccd8ddc1c946666416a0c18f2528c12c61e230d0fe6859702cbc0fdac35a0edb437042cc01fb50c9a46110248aced11b7e0dbe654b062a0378237991b7e06e406df01c541caf0c1e13f6460321b8223388c00b1987931060c15a5905361b8517803f6c10050bac855902ad03ef81f8e07dc58d48fb68249317a824e4249912ec04bc128d065542968152914ec4a860802857e457da1084f60c225d1eacf1a57238f8620802842c042f0591833d033d8151e05497b8b0fff031681ff81ff6c555227c8fe6821cb27d859b917590c1b0df6124c865662cf214940a540a5703ba83c7c0fa207d503eb01f600cc00cc6067b8305c8b5845bb451b01540148e052203dca1f05837c076462dac572a2db916881f3e8b5e58e145af05af451895a5852508b56c1e6070324c6c7af515541f3e8b7f8a8704318b4941e607af2118809f289ee431001341c7b4148016bcf73e8a94903e4723aae20392d156c8ae836e20306916490baac58822caa17722afd14451e3c0f2e874d457d22bb115288b104511478f03cb80f2a8cf705af2cc182eaa177a2b0410010baa84c00260813081e3c0f2e075f214819eec17550bb807821fc6233de2bbc33fe0ff4148210e490fa1b042dfe1c7410c40b4515b2839f0796414e86d55ccaa1a001a4e4b6a8a228f37079f033dc182e0b5e19c901e5516fe454a467d019fa29fc87722af4876c182efe326e7a9caa0c1b0dbe0c200f0603ce01f500fec0ffe8a8f422049a621b191b1e86c943400341c0d0c0d17034a81a162a44160016ff137e2144e36e182e0b5e21c08da8076bd14fd12fe0791079345118200217558a60452c4260013041e3c0f1f079703cdc1e7c36e2460b82d780862b2320fc80c1705af014810ced14886dc4852503ba81f440faa07d8060b82d788703146208624517429281dd40fa207d503ec0305c16bc44701b5007648493219590ccc873a4373037bdaafc305e1bfc17590cac8c26030a01994358e8e2f568607198200a10596a688572098f06ed86df2371d0dca8dbf037201b981c4c0e3e038f01ca571e417590cac85e902f5018b40c620c66075b01e181e7e0faf03f281fe40ffc44e003f6ab9551c7c8e3f46df81b841b7c06f111578ca94248c305e1c1c183008028926432b30df4895685b805bd02dec0ea8077e079781e640fa00fbb07df03fb81fde07fa07fb024f80ba48e47439221c951b7e06e106e3036f81c6c0e4f037481c600e28047c020b312b00fd285d66256a2338239c0f67423206cb017ae8acf02c2a16110c3a115286c21da6455ecbb608028926623f2209c08280444022281118111c04a0073f01d041d2c074d075381d600eb20eb703ae112541d3e8ac62231449321b08e7b82eb247380e8a903e584e043991c8e872446e3036fc0dc20728070301c60161c858542fa82f5d189e05924302b005a230214940eea0f1f03c883e5c0f9807d103ea81f580fb007d92236111bc3e74473993ed11b486c21d9216bd0e060ba88e47439221c951b7e06e106e3036f80e380e4f071f81c51decc10050bacc3db21f011134888e855602ac815680ef0079207cb01f781f8c07e607db2c6a510fe3e3b0ecd05d6432b218c418cc07ed61af2e55a21c911088880879d03d0443783f081f9221bcfe3188784437621d8fd683f62b73c0a410fce12fe44051e4f04014493217590c5444084262013141dbc0790079301e60103e0bc602f301e51158c05d44873223d81c8e872446e3036fc0dc2071d0390039580de80718039682cd80b428946620483afd10fe37e557372307d172e05240329018e82b161a0542c6b5709f38be6fa1c71100d0fb4adcf206b10e69fc630ffc87f443fe1d9d07cd57638b73c0a400cf7828d43ee451b0148887eac3f40fd143f256e7833de0a7c3bd81f0e8cf71fcac1689bb983bd80fd005d448732391d1b8c0dbf037a0ae1511f4043107bba147999c417590cac8c26030a0cf0c7ebc10050bac865642bb10ef1179e05e803080309c0c280615078301e700fa807e203fb03ff886ee91ce03daa40f96a120e4746df838181c6c047c020b21190600a885f0b25040042eab0e8912fe04c0026081308130c076e078f01e481e5c0f37079f03cfc0808080f02ec90e9816bc0cf70290199d851b0b30d19ee0b5e591505d561c4a15581dde0f2603e503ee80fc207e403f281760871c076561c8a28d819ee0b5e433b438f1e6b90e68218ae7198ddb0de41b8c338742a83cbea1bfa18b40f0c0faf03fc81ff816bc438042903c619b50076d85af3f8ca1b794f98249224dc1d5c075a566b272a504305d482eb21959179e0c26030a0d2c076bc267c27550db03b6c233a1b0c19550a726dd60bac86564318818c81e7e07e502f08179086b407ed460b82d79b9bc7dad0e94ced07f34ce9c71fc36fc1b7c7b8e183e15fa0802862a21a5a15400aa405240815a37180dc40714072b0307c0afc8afb42109ee3a19b22a9c8678c33d4493236f90dc48dbf06e30375c0dec04715f8a847284a7094695c997ab8248a1bc10de48dbf06e3036f9b34c18a885fc0ca6218f8124538fe86f04379237990a980dbf06e301b900dda0725038a8395c174e8c1f057da4951163e1b4211bd4306218e10c32130418a80de086f246f3236fc1b8c06e4037681c940e2a0e5705d3a307c86082bee85e60500854b06f4437b236fc1b8c0e2645e10c1f66570dbe485bb2a28200a24990964085e097c82c7c46f424990e689b8a46e301c94819c3ffc1ff6075503c00148019ef0bbe08028926423c820f88bfc3ffc0c9a427c03da30a0c85ce07ea45af427f8200a3ffc0aec42c1459783f7d158c047c216b812450de08de646df81b901b7c07152519040147ff811f8859a42d0020b212107c741344190c14fd66af092647ff81b891b8c06f6047b023e8128c87be44830ba5483103e3a1ffe076a428001ea90b10040142eb219590c542b93214a011f0854a04914378237991b7e06e406df01c581c6c0e5e038a8105915fe0572045f90a5c2c941005124c88f6214da36fc0dd00456046f222fc096049620802892646df01bd119d4164515f68cee67110fff02c0016651af686be434001a081a9e06c606ab03ffc11de08fa03df214b4131e3878571d0fff02d6909fc0b6a1faa1ffe41be1b9b876a87ff827fc13fc076a42cc02cbc0fd48fdf42da8100584c804914378237991b7e06e406df037381c9e0715207ba10050ac8330e23cb425c46df836f80de80926447b025192b6e1006124c85d6432b218a80dd00e26071781ca8846c08f6023e07b15158c045418dd21b810dc486e54a7382be90dc20dc603730307d0e64073c037b01ce00e5205f104a3282ad0b0c89060259017100b1a0c97334f040142b80121415f4856441110afa4a73815c8163c6dda080285d653fa216450c0405721bd8826dc17ae84164a758cf41133cae267c4eab4b2145178f197d239a210d22d783e6c17550caac1ed4317031780cb807ec5b711083084168598059701db183881fca4e5a52520800c1fc42910291c0f908f7f464f21b551b5e86800342033fc1a7edb660d2a12da73050c9e436aa36b91b5e8680068381a1019fe0d270346834fc137e84e060f60de4c3b642d7a0d8c4b69cb0c1660165c0ed643f830349a844de2a0995077929288cff4340a42bc3a74bcaa82bf3a5819a9097680c58a7d420aca1a751a7ec154434001a100d8c06ce06d7842955884165456ae3e370a4a097680c58b90560de09f500d0041c10af341c268a533c642a83793834e82b5c41061382087205986671040042eaa18b1720a85ee031101a0082a80d670270210742b141fa01fac36e220ad215400a9c0522052383e1d1eeec17559e303b395d2a335b45978ce2d1c8e872446df81b841cdc0e7620cc03219ffcc19550cac945a4234833fd0d0006b0036a8e9481e9e8b7f06430327918ce063608d6376d832aa134414de3ce120bda516908d004690340a40740d040cbe43531015832aacd4871c23ff9496d0190102d505a97f2a1c141f1b83b3982dc412e6f2d062503162367d82481b4682d033c61d9d32bc199c2f2b4086a145a501f233fd0d02ab4b034001a081b2e06d506cf32879bc0a2eb8270226fd134e820e148c0a7a523d05d5434ea1a000d8c1234177d057682912b4b0a2d3e278819237180dc503321b8cb9be0c9a09fb091a41448a2d38dba065104cd0ed8c13d03f92d9086620d14a0b000c3607aba140034b01032480483718587407146f8d36e2823f104306178186505f503dc200c1955678a8d9f464301a00193c86d9031b032f90a7296260d000d07035281b181a7d034e81b08580208db03443b448bad1b8c06e2037901c500e5041104763ad9f46f8c85504729040160688d9f46cfc8e474392236fc0dc206f4037f01c581c6c06e903800f0786ee6ae3f057f81d890aa0054e0763303b80ec2c0f5057d215c881fc10050bac856502b302f5d082c8464365904014493213b809a209c7206f8683d131c098f03b0213a909d294eb441f8253822ac1a750d0006a1035281b180db2ddf20a0a140a81a832c91d9f2e4a06e333a199d340d1998d37c78553a9f5961d0b3fd47288dc602a801c50360cdf1a119c0492432ab015d0b720b77077d81fe00cb440be45978c7983f742cdc0baa85d65b7108bad6ee68dc602a8015380a440a47037101c500e3a0720039401f151ef4ae3e03f7282318122945a421a833fd0d0a868003430359c1aec06c9061782ef90ac2367d1b3f217e0160c872445eba223c0dc2056503800c7402bf4cd4865ea869d434001b180d9c05a21175addcd1b8c0550054b815380a440a47037101c500e3a07200394039980f8a8f7a571f0cbd5190c07ee5046234f91a7e8c361f1b0f3b81a0e06840368836bc6cfa367e4316232791c8e872443132185818ce0dbf0370817e00dfc06e90380039d8192e047c047b079d808aa6d020924865544878fe490aa40a9702a701488148e3fdb059b88bad1b8c06e2038a01c740e400728171f100607fd08a4e052783eb8092a0cb603e021ee11f3cc02919a90cbd579dc069d469f21a001a0e0d57036301b380da2391e031621899190c04d40a25145a421a810c819fe8681468321a000d040d07068f81aa80d6006ac034a811e07204be1a412d05d5432aa2cbc41f8b35943f903e785d2a0c861ffca516919fe86814342a1a000d040686036a81ab00dbc06c9064f218d818dc0cbe45df214e409a80621028a22d1833a4195566a432f55c70834f91a7e92da068381a100d640daf064f218d818dc0cbe429c8b9102a54fe61414e87c8436aa36b91b5e8680068381a1019fe0d270346834fd2a64100109248474023a812640f0a0ee747732195945d68dc6037101c500e3a07200394039985c7c077c45978cc9c0b440c86064f2319c0c6c3fac43400367c0c588620030b0d9f46cfc8e474392236fc0dc20716071b039dc1cec0aff0f3b01999172c1b410cf10d57036c88e6c823c2b19988c10050baca2eb46e301c500e5033155970017200ae01eed56b7a4ae017fc0416421612b5999c251695696cc360b2c3e370a2d33389fc805e9dbb9c37bd0dcc073a0804b7739f41a19e40a9a055205538402519fc0cfa0737239bd0e70873a46df81b841b8c06e606eb81bc01c4c0e3e039501be41c2e0732037101c740e500def1f7c2fc9109fc059805978fd3471a03f65476f03bd95c7c1df27ec6879d77632b854200a17590c5404c4026301e400f3007a005e3017980f28879642900307c67d60afb4a2d015c07e700c960517878e8200a175908623bd81f9aa1310098c0ede03c801e600f3a07a002f301e590a4033eb1f9c01e39145c8486064b0a2f9b638cbd47d701e3278223f301f98a8abc3f64f049f97c8abc7eb48abc0f9a05200200acfac083c041642110fbf01eeeb6bd41353eb01f8fa3b780ebabecd34b109fb04932fc511d7eb73703ca221fc08e484714248a2538d96cae157e123f0c1f8781da1f82cdcdc5af207e87e0d076c5b9b8b5e43f643b596e6e2d791fad272a076388abc1d9c8b2e02900cfac6da00762480421005124c842902153a1b82eaa19557dbe862e062f032dc0cb8065d03c281e800fcc0baf0657819390daa8680067f8349c7dc4076c5b9b8fae83f6413f825b4145a732b040042492fb2911ce0474023a811d80932049a076f01de00f04049611aea10c47d9a84fe1f50bc1183aeadcdc5af23bda7d76879803ef01fd47d8407685b9b8cec43f4413f87d7807e855c2a10c40a40f73e455eae162468fae65af2cd4e13f6face124c8b7f085da2e5c11f6251a7d343e9f1f5721d996e6eef627d4a8ebf5b9b81e5167600f164a880148066ecd18a570a843111578fa810a40ad6e4e543b3a0f200f960763adcdc67621f367d24879007cb0ae15086222af03e6a1481ecf4f9bd08623c931f45810e479300794570b040142eb215640ab407dc58d483ed97c26428a080285d65c640243c734c3c601f370f82d098804c5076f01e400f30079d075fa13f87cdebc9303cb2bc79812cc72d93ec10050bac855902ad02ad80ef00f9603ef03f180ecc84fe1f2001f71613819a618ddace2d1b8c0e47439221c501b7e06e1073701c607c903e521f1d8fb69f090ac6456beb91c04570f7380b2492da031007305ee4410c471a090a24e9d218580c40058451a3059095bd8f89d1f6c84311c6d0afa83ee2c6a56396043164fb390a0bab391e46cfa1b410da2868003410341c19fe0d3606bb834f809c0a0d11308030bc2664ad2c7c3a85490997a1b650db8868003430345c0d2cb4260caab9155c8792da826a0191828942a380a38f7be151e05491ee03e128ece1dd382a484cbd0db28db643400341c1a0cf7c60baa89fb1ec7210c424683df2076381d740ed03dd007672f7cd151e132f52ff01b650d00069d035b013813f2a0af7457b217c1c7ec14815a941481eebc345c0d6cf722080085d558418ad7d56323dc8435b235b90d729cc1434001a080d0c0d370363034d80d403dd945d702f78137c8426135d05d54a201fa282492f74d0932049a69d33dc65ee781fa158748abe19eef67a1a4e869543400341c0d6c0d8f26d30af75cc28af6867bbdab832aabae865780cbe575c2ec6820021249092a390443e6a16004bfc3cd01e6b21a0019fe39685e63a34f90d408d07034301a340d72046c441b0af79ecc8cce17b3c07cd5157ab73c0dc48f9e506f2371879dc38f344ff07ae82eaa97f8723828a71a023d6182eaa1488148e3d5f56e78cce10f8087b843e6acd484bfcf58e7a4a8a3602a801488148e12341ebc83b1c0eba076803b1233dc40cab3eb199383b3d6da031bb4767237180e28cc3e19ee040042492f4c47ade88e7023a011d408ec049969c305d55eafac6ed1b8c07141e50acc300f7087cd421c897f8723828a71e1c02ef971f21942092486555e50a1498149c0a4f024a832d81f3c87c043dc2cc287a84945a4219010d419fe8d0643400341c1a3e06aa035801b540d2a047802a5219410c84825a66a43cee197aa1a751a7c8d3f43400341c0d0806c6036701b441b5e062c5c8f0194171f2189a0caa865e077d81f151ef4a065436aa36bd0d000684067f834fd9aa4f1e47a188efb03fa81da10a400cf71e8e0f3603f74160071eaa08c550a227f81eccbcee4a2d233fd0d0a868003430367c0d92062c46179089824921955796a8a4e029401dd01f4e0ec75e6ca16007208aa14506f227f819ee07ae42900f3847204bcee4a2d2233c19fe8681557401a000d04207f43530137080b4f3ad1b3e9244667f062c4617842250d8cb4134340011281a2e069d0850046a835821ac90d000d07067f81b181a7c145a27010f9e58dda3719e5f41a201a2e069d035b011b13f2a113628243cc7467fa1a000d3a06b6027022bd90992e3f60800b9684207234f90d408d07034301a340d72544a16fe24604d0805d48358235990d000684036301b49300417550caabc9003088f248795c37731d9d3c9f79433caa0a2d0c889965433fd1a0c868543400341c0d0c0d9f06db01b2588ec33dc7244cce2151c0a8f028e0147879283c9758ab0c72d94ec3ddd1f0eb64e1f9f391555a5945a82002f1c024941001092492341e39af1c00a38051e1e3da475c56f63c7f46e301bc87352208543e22cd2171ecc6ec71e6a522520a07bc8763290503b1424991b7c94de494a236fc096482e2080084925e362239c08e80475023b391f867b8cfac2928ad6e239c0439191104b6856a4aeba175c0bb18997c33dce224b3fd1b8c06e20379037dc1bf60e0e038501c300e28071d039001ca01cac0e66039a027ec78380ec703ae81d981d7e0768076b0f0c81d9ca26645970cd20787a843102900748119ee37996d7d2e3f171e83b190ec48a3778690daf5a0221a101a7e6a3619ee37996da122af1e0ea1600080289265b3e811f011ec367e420b2391d0ae40dbf037a01c581c6c0946457f82e5c118e1646148eddce5c7c3b3e165e05981e040f0591dbc079878093c0f5e088f0110fbc22af0fd1077811578ef69c6801480781487e8571f07ee9e0221e09a74c1e401f2c07cd5dec8f9e9dfca10c471a03bfc43ce81481dfd429dc171c257e0a403bdb1a8c145a9df221524150e0545054704b6940c40d27434aa1a001a0e069d06c7848d00baa84e044dfa19450ca08bdf02fe0bbe9dd7a28d8152e052205238ef3d0f3a078c5de8078e83f823f59455eb8fa080285d64315015640ab405e202f28cec87db433ddde341238122e38d0047b0eec419ee3bc41bdaa1ef167d636c765eb040144932cd20671689464723a1c91172e0dbf037081be00e3004b5446381194082c883e08ea0de903d8c1fc15c7c3f5a0802892642eb218a876e0855902ad02ad817ac041202f1017941f6c87dc5c68215f16138334819c5a391d183e8dbf072f0ee00122c3b9304a32253888f424990cac862a05cb816410b22862004570119412cc07b044db018a50cea051a07c321344137e93b93edd051c028f03e191eec89264315011e8122c094645cb829ec0b2085914232826d867b018a6080285d65d612261c098804c5026301e74082205e603ca21e596138334819c5abc781c8e872446df81b841bac0e5e073701c000a4009265d73aebec265e3b2703c72ecfc128c89561a312124966a432f55c70834f909388d07029701ac80a948a6e053783c5908caeba609248926432aa1959128e047a04a70253c0f18b352197aae3841a7c849c4683814e00d64101d02a5232f90a5a0cde03c4aec54333424990caa86565d8001e317604094644a382538129e3b0b0517a19200ccc8cce065f2ec500f12861e09d9049242968263c09c09432069f212711a0e0a772f730a6e02a60d3fc0f12852d04c78152909c092c20d650906053d8a2e8493211e826120946453d9390849321b651b6cae951d2c01a001a0e078c43c721a741a0c0d8f023d04c246672094649c8229f878b427b974a4e32619ee33eb1d6ba24587596862a05172146514f4053e053d81198192c862902b801720593c24990922bacb44830251908f4078c5b5e884810daa8680036320d183c72db1c74b039d5197a81e2574e8078c5d140f169d602ddcc7eb4e94159d20fcf584e0cd2067168e474392239391b7e06e1037301be01cdc07000396839d80e2422ed5d5503e1d0a38ea6e71e80401420b2121010ac04291d4f2249908f43a9c44a3215308a74281c6dd8e50e73ea249a1f0eba5809978ea2919feb352034003ddd0d3a04e044dfa1344134e04d403d8acf8474503d3e08028926432b21078082c8429042b8e9a81e9eba7403d8acf3813fc066642e1018780a6a208a09a406731133e094e09db04d104dfa1a751a7c8680068381a840d4a06b20270b342832aa195909c8270d5a80834f91a0e06b2030d032f919bc05390333215290b84052c029684d207bbc1b651b6c8680068381a741a0ce3720caa852d73a93a4a46832341c1b6c132f029033eb9ceea8abc1f9eaf1e0cd30ce2d61380cf702900391d0e4887264727236fc0dc206e4037301be00dfc0e6e037481c601cec070503890e81c1e9eba2507c3adb1c65ea147c07bba1ec50a6409fe023d19cc8200a249971e804164242010a47434854c1ca1a281d08f44bae080285d5432aa10a410ae3a0a03d8ad02c297089a605df21b190d000d97036a8ca78328c195914f433ce33c304004200a249909c839d504e303e1d73e6041e048b010590844085602072132009c0b6bd07bba11e820424bfe0c54054c054f01405080285d6432b21078082cb94344d78119010ae0a075802acf3808f40c4f03332115017ae85c267992b375ce92148019ee39d51cdc2e6a56d7a836a6d8e9c360a94861a287f05d64290033dc739685ec05ebae6ddcd8c1001738890305cd4a20b8081cb3fd424106555cdd092116d8e09bf5be3a13500d8cb9ae434019768a5c213446ee63e1e08029030571fa108429ce33481f9f340b12422db1d2c6c1755177c86c643400365c61bc406c5c7eb3480f7905d5432aa18b818bc0c5f0318032dc0cb8065d03c281e800fcc0baf065781db109fc0520731306d5436b236b90d0006820683833fc1a4e06cc03468b4245cea30de730c8c9f589b06d59c96b97b8200211b171c4235e0d1a06950366811b111aead0917468c379ca403dfd728c396d567fa2cbc0b300dc603f921fb10dc406f20cd30b73d230ce5790a920a8702a28818864fc100109c089bf5cb0a1a351a0e0d6f4beb040042362c97846bce5691a7e868406d78c9f820021381137eb94e020721098109e0428046ba345d0d0006c2169f0400420d011b10d1a8d0706d70c9f93888e4f919fe8680036a8c9f8200a105920608484042b0a2e864fa1b550dac8dae46d7a1a000d040d0703420349c0d98068d069f84b685d3008d745978c3782910291c0f908f7f464fa1b551b5e86800342033fc1a7ecbd667d6516a5cd2a2aa4517049646bb1af40bab211a08010cff4342a1a000d0c06b606cf81b24eacc19555696390c43400345c5a12869652c501864918c349c0db2e3660d0a9d3a55ac351c9bcb9f79825a894695aa062c83e6ab3007cf412490caa8a4e28d70728039a22ec82eaa2ef9578a8bfa216305d542fc817f0443218b26cca1fa2083c10060e200725087322e9d124c86565687a450119de63ae0daa8daf436c21a000d080686067f834fd961420d95b8c349d0d2a8680068381a741b1edf1e25b4b4265a001c520caaab1b5a13063c063b25dc86cfa36990d000686068f2e758200a17590ab2055a057d0fb682bf2dec457dc27f83c4c10050bac88ce1b9b8dfd9082a04c4026303b780f20079803ce81e80103e041105e3017980f28852004fd821fc715aae36365409264d37267fc096011c60800854c054f0154013fe0500078b21e257004b8221c45a1510265e86d9436d236d91b6e932d434001a081a0e0684034e81aa80d4c0d0603540363c1a8c381042688683d09901cb959dd05d55c2b2263c0a5a386313002e1e071028680034eb87a82eaa353c345a15e246ab21a080d3c1a0f44d3137a82eaa29bc09a21a0f434ea34f90d000d07035281b741afc3864431287db909e486180952a1624177c86440ce90fff253106c6436421b250d000684034301a740d5406a903428683d09c084d17021078c4a2ba11e87090078e453781344709286c6434001a74341e84c8279138474c01090670090fff053781344706433db05cb82e9d258887244393211f80dc206e409e5a1ba40ddc0680046f235ec08ac85800b3305d543128cf140f2c861818dda2ef91b8c06f20248a11f827968680056f01a746cb8683e1b3e86d04368a1a000d040d07067f8353c0d8c0d56069f04e0170208a6f02688683d0990098f27dd040043c7268b4700889061c02a263c0a5a1a0f450721349090c4eb03c641245259828ba0c542cff46e301c501cac0c1f02bf22b18186c1e5a08c409ee4a85047182492dfb50932049a03bc01e080f0a052004fdb4e98200a17596ed837d242ac8156808200fb64493221fc15f4931f47132389d0e28850006df81b841b8c06f4073701ba40dda0725087322e9d09504cde6f088a3602a80dea96efa10324d83037180dc407141bda37c692c785d58200a24990cac9d754e9da2e5c172c066645c3825190de88dbf03740375c08e484714d94331d829107c48200ad3f96ee4ce1e080285d642b8a29b84dfa1381134e04d4410707cd07eb01fa019ee33c64218b7a0829103e1d09a236c7137f09fb02002cfac0a440a4707c3adadc7bbc34192178d99a0c92b97e0f628fcf44ffb6e692668de4166ac249a124c8946437a236fc1c8e2c52174f0d9f4368a1a001a0e06c6069f1380961d0b3fd4e540dc61b3e8d9f93420ae165874b5e60baa8655461b01864185e04e1065f22ef9134c5d0665688bae170c0b07044f846a465502bea33ae32fa0baa86554317031780fcc07ec5baa0dcf108622cde428004f1d1eae85200a44233dc0c9c86d64341035585a00101b07bfa23bd9a2428d80aa009fb1ba5210c4360c05220a4401ed9361ad9fa08008cf7032721b551b5e86800342033fc1a7e0a47029103dfd6db21f2246c41b8a13f62cde428004f1d6e383d5e0baa865547ff8db8d0c5a062e062f032dc0eb40eb703c283c380f4007d803f301fe81ffc05da032c83fe912fc370d44fb81400278e8f575b890100119ee0520032721b551b5e86800342033fc1a7e4db229288cff434001b5419ee193a0a4009fb1b84a1549b70cdbb819ee0651436aa36b91b5e8680068381a1019fe06ce0368834fc0d7005b41b78252506de405221b2681fc929100b2e5ae1040042cab6e5961d09ca959bc2d9c5876cf1a14f6053e04932d9f46cfca5a722972e4a65af1f9519bd840e891a36d882a917af8804a1ce10e748dc6037301b881bde272a570b36b509c10fff1b5001d540f0007d207f3827ec19eedb3e2928dafa1ffe36b442900160067d614941b5f023e83df41a751a7e86800342036bc0ca28650432101900d104d8f11a7e9a1c4342018d8a6fc313c0c0013ea341c101f567509bf87ff83f7d67248b2e59672e530aab0926432b2b94c0aaa8534029a825190ccc85ce0314012d50cf084fa4bde01458dbcc25f86cbe36621b328d11067a207dc07f301df00f2c0f9f03f883f781f3c07511b44a15400aa4368b0d2c016d19ba49ca90920b0ea13f6367f44ff814000f6487a8467b8148067d614a369e736746cdf1a830cad0926473721ce91b7e06e60723837bc174eb3600ba936714804aa76c39c49ca90b68b44e6cd61a580804816d159bc33f816cecf1a124c86ed037b1a4e9b0e065583a901fb9165cb1c20e7c0efe19e88efa82c001481b25c371994fc17550caa861a0272813c90d4c8d4e43410341c1b1c06da06cb02ef93a7032fa6408406e68842e4a68a73640422001cf80e80074a03a603a981d5e0eb66bc70aa71ac890098200a24996c7408ee6c3b1a8d1a02355e8200a2499088804450250012841cfc0e96075381d640eb833c91b12227dc13fe050003a2a3a1d6a32351109978cfada79c11c11bae86ee46df81b901cdc07266bb309fb6c290cff4342a1a000d0c06d503648194535d8498e124c86565af4a16f016f40b7b03cc83ef81fde0cbf03310d7bc174c8e474392236fc0dc20dbe071b039780e30072d1afe09ca9ad9417590c5409ff02800d7d00b0a8b0e42fa8c3f8200a18a8113e046d19d0041685538d7b06b64d7ae6bd405b40ba334b91c8f35d8429281e401f2c07d407d78d7814e5485b45c9535dc4553815400b68d42269dc35910804816d0cd04d4b10cf2054d02a902a9c19fc0cfa033f0d71d086235cc43bab3f59ac88403429468f0603c31009832b2d4cc6b6e8ede03ba81de01e0c07860333239b90e708dbf06e30375c0dc4272a66f3358b1ab68d66d0f2233eb6b590e474393236fc0dc80dbe0377353482da011f06b428dc60376811c508e48462022903d7969e61e96206007c1447d054390f72b40c680905d65acc217a9aca417596b22100942f40cde51baead0c0ddb0e6e439d236fc0dcc0dd706f7b4618200a24990bac865642ac81568156c07cc07e383f380bc406664737239bd0e748dbf037081b981c5e072c071b837bc6ae08b8605cf8251908c216460c54058559c8858499f58d548124c86565aae89ca90f3c07a1033321ce90dcc0def02da02dfc6aa642ee69c019461b7c86e246df837181c8e06f60493216d016fe05d1447b105d84932195914ac0a5703c881f6410ee272a46df21b811b7e06e10723837e81c0e0e170399016d016fe05d142e40d2f90bac846204f7213e5180c09b7464b0245828c4cfa8200c1e600fa207de0806a1ce11b8c06e24f83352343cc01f440fbc07f603fc816d05c94351768a734f542da0d47d0eead466080285d65a8ab51a8343018889bb4d45829288cf767d705506a110ede69d3055a055b03f1c1f9cd3f20db28db643400341c0d3a06b606c78ce688edcc460493424995c94334808d229ca808a224cd128d10a908d710e3829a04e9823924aad9c3ccecc124cb348184e0251908c20b970b230cf719f5b4d99a058d0100ca086515a2585d58723a1c991b7e06e4037733d782002124911ce0474023a811d81e0c0786024b23368637018d835009a1c0340013811b2e6b3a6970877503c881f300b680b7f02ea2391d0e4c8e4e46df81b900dcc0dbe037701c484e5434bf15c0a11c9148e0522022901ee50f82b46a0f4b09ff07af223e8681607b95a0221208810272a82eb2195969348bcf02f4030980c2805b405bf817511c8e87244392a1c991b7e06e106e301b901b7c06f4038c01bb84e54058445872ae150ad0045102a80cf4c238c10050bac85b405bf817511c8e87244392a1c991b7e06e106e301b901b7c06f40703038580e120718071f81cb40ddc345d1a302261c098804c5026303b780f42346942a602a780aa009ff028003c590f12b40b1a02019410ca2863e0633828bc0a1a078e43c626839386cd185091c3390078b2d02c68082120047d078c8938892693950ae150aa069f6080285d642ac82ad8156e05e202c2216150b428452235d272a0493275d566f29d3b45c30375d172e452a0c820c7f05df26881682686800264126b959aa2cb83a841005124c85d6432b2247866f29a7d0d2c0375d0dd886ee46df81b840dc80dbe06e701bd00e1a0e4f038c039d80e22341b05d32cfd0172c0b9705eba1999128c8536022881230123e04790d3381555082c98100a830926432b21708170c066644a32150009184952080086c64364a1a000d0c069d034291d88d071a8d8912819450daa8daf434001a100d8c4e06080086d546d7acff40d00068419ce840e82eaa1b551b5e8680034201b181a7e33ca177d07d129470926432b22e99172c0b9703332251908a22040679933e567d104714cd8047282eaa1a15248a4dde0baa8cff434001b54944410010baa84c80264903784ff8667c3c5411b808c208bf28af06480a35047142392227c08a204014d8d092685972c28837f038199bac2e580c502c9e23ce061c161f04d5137f0aa70804aae1023846c199ba416512ea48a2d719ccea0d63c2dfc0ba88e47439221c951b7e06e106e3036f80e380e4f071f81c505af2b8fa1c7cb95608a2447a183e15f25af26962080285d64737aa3650dc204c402628381d3d1c1c61212e175216cc2dad5725037185af2071465c10b2642c8a15d4314c1b181a7e06b802002175524d804e044dfa2ef9083a0bfa0af50b2e595b0452187f046204f7211c1152c04513399092642ea26699889417f8314c24990ba8927e4723a1c991b7e06e4037a01bb808e28472422f122482ca82b5c57b411c908e288bf34bd20670ca309c613dd335d0cad0401449321959088804450250012840eb808de42da0375d0ddc8dbf0372039b80e4c6a12124c9d754e9da170482ec1df1165c3bda3aea9a813a77059805978fcf83de22cbc3b1429bd237c6d080950b69228b4cbd6666eb6360baa8cff4342a1a000d0c069d036481381137e899637390def4cd321b980e7440260a5a098f142d0a6f0268857c0a724367d0da28680068381b181a7c137f3ed932bc64fb05520804a1245364a39ba124c8656437b01c9420ac85bc05bd05d08231150c8200a15f915f685643dc705d5432aa1b551b5c8680068381b180db206d1159d062c858f81159107e2bea080084d1026f27db9083040e6080285d642bf28ad857dc53acd63c154196ac1da5985c119020b4caf194ec1f405c94cb820a440a4703e021ee118de330143210135029fa144a0baab2f30a118cbd50d3a869e434001a080d8c0d5605df22658507c26fd134e826a28b48432067fa820c0d0006aa141f0926432b216f016f605d44723a1c911b7e06e105630393c0e3014eb0b090b7f02ea2391d0e488dbf037081c701c9e0e3f5c7d19c74d9511a99960824990cacb2c942de017511c8e872546df837181b7c7b2625b4baae5c9431bb5155037180e28071d03902e3e86932cf882eb21959184e0614033232b588e5842b063442e882a69132d0997818612f9ccac91b8c06e247230926437b01c940ba88b86101089468239211c508a2089f2021047142168416928184018f62ab955216a389e124c8ba7425914de8392903e86678c3799412516924680cff4340a34190d0a868003410341c0d0c0d9706cf81b541b3c0db6036484cbc26f2062c4dd10c4740caa8520158807e1c4f8e30de0c18327d43ce81f540ffcc97219ee0520175d0c88825b4046c446babd1864dc8d9f4368a1a001a0e0cff069f326182eaa18b14fa814231930a1a751a7e8680034201b180d9c0daf15880bbe82002407d3f30841a0213040e99210c85c1fbc07f0067b818300a403222175d04b685e8c2eb818ef895380f88852216c2240251cdc8738439d236fc1b8c06e60378037bcffdc17590cac86100613818540cc807b5467b818300a402eba191104b6811aeaf46175c022b863be0f5647c7a27f80a440a7a027ca38191c0e870446df81b841b8c06f0037a9ffb8693a1a550d2c8680068381a180d3a0d9f06830363c0db8c81a64008d27434aa1a590d000d07034301a741b3e0d0606c781b700a40060c02eaa19550c22132f1901862c86e331bb82eaa50c928827db225b4123404932195919ee060c02900bd185d74046c44478c77c63cc85bc05bd02dec0f8c85d1429101c910e4a86e106e301c60206085640b0b31bb5725037180e28071d039001ca171f417555d36a59a034ea34f91a7e8680068381a100d9c06d106d7818b1562027d4177d05d64a73853ac17ae8be709db123418cd8c67c25b431a263870725039c04024cd04124911ae9052022c012715d0010500d769297839c31a38200a175915f6857e42b9015c4158e2591082d2e695725040251cdc873846df837181c4c07285c670afa471321c511b7e0dc60737040256d6c51690d0a9456215f0d1748e5a1a000d8c6bb60d2a90ac48fa1aed84932195919fc2fc918ab214940a52052a03a503a5c1ddc079107cb81f300fa207d503eb01f600fb204be02920b3d40aaab1714a2d233fd1a0c868543400341c0d0c0d9f06db01b24265e1379085283d79623ac58e5fc88a8e05478c5891a2e8d1e434001a180d8c0da609bc8472c60e80f5e44ff07a582362235d60700f5e44ff01e955ceaaea5176c01a0026f20d9f623b05d658a7217a40bd4075c078783f99097cbd760bac8656586522f3c0bd0061006130309c0c280615075781d640f0807d403f101fd81ffc0bc7033081fc5097c0524188e210c589a41a0019fe516a124c945a4219010d419fe8d064342a1a001a0e068606cf836d80d92132f09bc84a5c0f6aa021188e83d5913fc1b4908a51b749803065584932c3bc6222a2af46df21b891b7e0dc6072381bd882d441605d3cc4341efcb108028f2f5298780c42011aeb107184187b585472fe48457024995fc8851c054703e3d08d8901b453d0223c1b8c08f7037b01c100e322edc027ca2c3913fc0b8607ab2251912acb9da0c0cb9ba1a2e8d1e434001a181a4e06c6036c8369825b4132f17a924de4239607b5583a03d5913fc051c028f0c3551f1e8f7e443d014c85da49b42480b0401428e014781f1e8f7e453d014c85da4855544530425870f41005124c85d6582fa15580ab2055a055b02f580e98074e03bd03e580fbc0fc603f301f71097c052416d6abc781b8c0714057d215f10862060617f222a38151e051c028f03e191eecb08303d82c2591a3c868606d3018b10c4019a6184e0164908ca7fe61c6c8e3746df81b841c8e0e6f3341046c446ba223c115c111e1840ac230138c853204ff19cc837f237f91b7e06e407178391c1bdc07391400058588e58c0e046bc29e860e68d17468f21a000d0c06c606d3018b10c4004f944ff03d395dbebfb60caa846c446ba223c223c306644ff03d395ceaaed8175281a001b3ec01a339884f94299018801e9c862c49402e75825f010050bacafb217ff21310098a04c603a001d080f200f2603cc01e740f40041103cb2b6b55e3c052406e301c30604a2fe44547014700a3c078e43c62c0c811ae88ae181c03c5914f409ee451722a78120c4eb209249052022c0ba0026f210ac5d050d17468f21a000d0c06c6036c8369826f210a5078b229e8334c3003145d0926432aa5169086a0cff468321a150d000d07034301a201a2e0d9f034a836d80d9212da099784de4215e1d3a478b21880334c300544570119411ac894644a3811355dbe4a8609f0854c13ed0926428e014780f1c930d0f192ec7422003a580e9a0751475381d601d6e052417f9a10c57d14bf910a38051e03a423a394bcebfae0caa92fd1a2f05d6439401cd03ee2a28b032504e4432a417555f7e8549096d2349d0d288695434b250c90d000682068381a180d3a0d9f06cf034181b1e06dc09bc84e1c3ed8862c45ef06e8817ec23de0c4d0926432b216f016f40754077f81e641f7c0fef07fb2cfe825f0bec85f60844003a001d280e980eaf075b0acd50ea0adcf03032e698200a23b849341005124caf7d441381050088804450223022380940075143ac81d700a48be864bceb9be5d702eba174483a1d0e8a89fe17cba18780b840535226305d656b4237180e5007340fb8a8a2c0ca8af8605eba2fb817de061d04eb216190e0486e60e3505d6432b232380c0205710333216491cde86e11c6f04014493217595ec6855a055b01f301f8e0fce03ee214905d702eba174483d3908d888d743d82223c115c09fe088f0673140a8094645cb9b9082eb219595ea485ea066383f990a481b8c4733a1cd11b7e0dc606df01c94455e05d445c31b8a97a3a1e440fac0524167a8ae055e942eb80f4b09fe07af2bae9744c149179a4bae05d742e8902362235d5d8c08b6022c8ba0026f21ba20200218b13a7406d142072341c08344a82080285d6578ba261c098804c503cf01e595d702eba174481e2508d888d7478b2223c115c09fe178f027b9152c0a7f5d910e064703a36fc0dc20e47037a839bd400c17590cacace946130309c0c28061505e3819840fe2af005157a21e80dc086e1175c0bae85d120dfa070383d5911aeaef00f6b04015776a20780ac82efa175c0f568453016191c5eaeba1744836fc11ae87b5437e03818115c09fe105d84f9975d0235d115c2eb807ab2ba240f6a89fe0da486dd11b7e0e060daba2a5827cc17550c58862126f504014211010594042537a1b6c86dc468381a181a0c06965d1b053204eba37fd0e008dbf0370836f80de806f11157ae3d974f99cc82922ce9836ca1b691b6c868003410341c0d34069d034e034181b1e137959f30d1754fa29b39755a4cbd0db28db6436e21a001a0e0686068b834180d2c046c574688d794d9811b111aeaea509bc8186134d4363d0d928d07034301a540d0aba36170c25d002ea244bc274c842d137e84d42847040044dfa109904d41b651b6c8680068381a741a0c0d8f09bca0d1820021249112c0449288f08d742492414808b02e8009bc84e1c252e90500939040042492363d0d928d07034301a540d0a049c4828040e8224942b82362235d112c044928970400573205d5838a22ac85bf82b180ba8857e498e872591550b6b55c940dc6038a2e33855702abc080a040805db2e2586df21b890dca9f8e46df837180dcc0e67039c01ca52f4c2dfc158c16860cac8cfb033e06668587ab9311c5e92a6201305d448680b0f837124a511b8c06f6039c08d18873414b40a0c0c37427025f0436641488ffdcb8f1719c291d230c175916fe0ac6057d2539c0ae00bd7459b017c82d0c10050bac857e457da2b1c0ac8231c17af09265157a1b8925288dc605cb02e5d6b3c19555bdcae10496d2349d0d2c8680034301ad81b3e06dc1708ab73c1f6e8c3603d3227f81ebe8619030610d18a1a07da96f7a16005b9e07da42900b7cc0c1a1434435b235b91ade86b94e60a1a000d040d07034301a281a4e0d370344834d81aac068d035901b440d40046c56e808d78997a1b650d0006b628692da91f6f060c067b8b7305b66858016e781f690af286b646b7235bd0d729cc1434001a081a0e068603450349c1a6e0689069b035580d1a06b2036881a8008d888d742900b7196dd48abd0dc48dc65b5b12da4693a1a000d6c0579168a07da824921955244408b616c0212710a600ccf030d0129059322db2137f049244dfa138113be09cf022ea249c226cb63c7dbc152909c089ae450f0142026641bd80e4a0738140010e696c7ab6445b288500061b07a682ea243993da00e474393237181b7e06e406ef81bc80de806ee0248a7fec11bc88bf121d076556b988e503ed416b45b026bc25af02d8c0ecb1b2a422b2d830306033dc0a402d86161dad8482d682db90ceca85158e42dbc58766cd20c1ab3420caa860d0a1a21ad939828680062399b7914c040182da0b5d1542884315ae307da421cad718f55862c82902d668313062c82b801720174e8e4746df81c581c6c6ce6267e195a0dec97aa5a9e8d27434b21a000d0c0d17034d01a741b3e06d5036e011b1265e044c032aa183009c0862c426621864197c99c5466fad31832aa16205a608d17434621a350d1c8d1e434001a081a0e0684034301b641a6c0d3e06d7035981b4c132f0306030d809c0862c430c81331197c8ce6066f815290a0c327a09248655446ba11b15a06044c044b83d7d0f4c849c44ff012b85a2a07da4a47218340af286b64e60a1a001a6e06ce036c826b90c4c932f065725c3950a28abd0dc4929446e302e584b2445020a4804be59d30dbf06e301bd15c2c1001092488d7423621128112e511e092490520861046c86e301bd95c1412f80a4805d24723ab3cc392cb37427048a28137eacd509c10e1e4388236fc1b8c0dbe038a08abd156413d109e29089426484e1826522999171236f90dc486e546df837180dcc0e47073381ce00e524e6210fea852080085d542362842c41a22409420d02eb8266410010912848a4427820dc207410010baa85761660a2a3c0a90132f436ca1a000d3a06b6166186c5d6384100147f817560a40b2f21ffe0f1e03e50b1c03e94b2e458e089fb433b040042eaa130009821a0f44fdac8a87ff81e000f340fbf0a4a227ed5a5c10010baaac96455702abc0ab007ca07dd02bdd0d6c8680036101b6413f606554e60a1864197c8672066f85a5828e01478135cb0d2080085d55644a130009820f1e07970b2310a9010cf265f09fb04df21480c7043ffc58e0078003e903f9c185e09fb15a082bdd58fc058258fb058115ef040044fd8b1915696051e15a082bdd15ec855e15e2a10390d00042856c70492432aab0a10b740b76032f03a9c1df60efe03e881f7819eeb146080085d552ff02ef9574086b646b721ae50d0006820343033fc1aee06a004dfa138109aa2610081d0b9649af04be04fd830bc0baaac3c42188983429288cff4340a1a1540260680034101a181b3e0d860364818b1177c85fa0b4b05205867272a46df21b891b7e0dc6072381bd92f7413304df4175513f625fe05df2ae811ade86b9468381a180da206a045ad09fb02002124957fc88e60473811d008ea0476024c839f81dbc077503bc01df81e0c0786040381258097c2c0442188b041151ead6e185e2b4114f1019550c5886190eb00717d208e8d8e43390337c9ae4ae51146c0a470773233dc46327a7e57d48492432aa3ffc57d68526052701254125e1494421c810e819fe8680034c01ac009740cf70290054a95a594948200233dc185e2b9815f00ad2c56820af7457b215789aec1001092485d5432aa29380a50092f065b0af0415ee8af642af0af150d000d9f03162717d0bf40d8e4364a1a080d0c06a606cf01a140c4c926a081d040042eaa33fc0d8cadf6080085d547ff81ad91adc8d6f435ca1a000d040d07034301a440d8406c40363034d80da206a005c782ef90c588c3602fd017e417ec09bf44df228fc0a38051e026621008090216a2080085d5457ba2bd90abc056e05fd0509c2074175556a286b64d7c0d6f82da235d86eba1bb51b7e0dc6037a24608d168a0e8d95067fc08e2846134dd089e09db0dbf06e3036f95c1c16d123044a986ebc1bc90e941c952f7424990cac85290295055585df215b82074100109fc2b4b08510adc056822b5f457ba2bd90abc084e081d05490997a1b650db8868003430345c0d6c0696023622bd9112e044a21b7069a034e826f9186c133256b292da4693a757834ac33dc514ea27e5632235e185c81ee0d6c9cc1434001b180db26e8a514ead2a080085d5457ba2bd90aba055e56710619568f05d5544f097f85df419551a0ca09b4e9d2341c0c4276220baa8655435b273050d0006c6036c830bc0c32715e15aeacda11ec8a1615ac40de0800849247ff8102408140816022001104088408860443824d80e7c074003a501d301d4c0755475783ad8100c0406024a024b813f6ac2e11ec89920c32243d197d0d174346a34790d000d07034301b181ade0da63ab305d5432aa2eb80bda28a80c4d29e342188a964097c2af042d682dbc19ee052010232ab943e2eaae80667017e00e88aaf9157b8e7a821c82db874f4195935d006664d6fa14880b64062834730cf715140ab5055d28439073d2ab68d9a48e5074f42698188c152a0c5929cd10232186833bc8e864340027f80d4a06c603a2242244f34233813fe149043a221868482c82fa0baa865547ff828d80aa00a97155782ef90d8c8d8f43400341c1ace0d7606c38367c0daa0db6031627c5d55680cbe49420337c0e888b5e052381d19472e0b7e02b082c1953741955199e0c9e429103218747c19590a440a470747a1d1909a806421547210e41cf49b06154e21a001aae06d91530233380ccc8b963a77065547ff81a741aec0d8706cb81b54341ea036464f28e5c131e0aef0667aa7e832aa3ffc54f88680034e8359c1aec0d8706cb81b54341e8c9e51cb8263c199e056105bf02c1861bc19551aae06c6036c8a981195c0636064f236b91a0e06d1084d818640e8887504cd301005124c903e49608391d11ec047c06df82519082c86f805cb9528832aa32f9393085390310883e9168c14520baa8bae02f60a8081cf48439021c03a79097c0b6e02eaa2f780c3005ed0617830b81d0c8750467b817590caaaa2811550a89d17ae855004ff01d113514a416029001a00197c8d17034e81aa81b6c88d64d07a341c0a8a04d1035403a3d345a0a0f02b881d19158c4c5e0aa4919e0caa8520150a21488148e2a130747a1d1946fa8cbe436ca1a001a2e069d035502359341e854502880a0f847b210782910291c1d1e87464320032790dac8dae43410341c0d200d560346823590a8a0a16459b84788467025f853e485ad067b814803b12922f03a2227fc0c2c1ae808049de68d2c1009834001b64997c1860185e0e864a4801d4108a4047246eba1bb91b7e06e4073701c98201212ab0ba9052053b305d546cfa1b450d000d070363035bce9a437180dc49caa19ee28bb074f2a6cc21aa0e7a44bf0a2f452ec29c90c70026fd0baa9f1745fb017f0cecc16b40c2c29aa454f840251cdc8739546c836fc0dc8074446ff837f84be6937404e381b191d0c8680027521a74131c13821a2e868d468f21a001a0e06860363034f81b4c511a124c88ce14bb0a5c9152e054e14c003a1953308680034e8367c137e84e0431621340131c0620503705d5432aa1b180db20bbe52f981d1151b22983469f2341c0da2062c4310832f908c4061903a8211483340932008e109bf426a01488747c17550c34290004dfa1381131e09ce0d112a47509a86c56292089ff03a224dd12f9c17550caaa93a03a8230d80c320e8654b0a1a751a7c8680068381b180db206d105df26e8c65f417550caa865644dfaa5290d000d9f031622fd825081bbf03a2232f951b20cde0333214d4529c19ab45290401421f010f02582105a0baa8655432b21b180db21a8a05df232f90e8884d4066f0a3641d1e8666453d014d51ccc17550caa8656547c03a190c34290004dfa1381131e09ce03a32a4751b3e8680036301b6435140bbe465f21d1109a80cde146c83a3d0ccc8a7a053389748ce6417550caa8fff031629a8025080bbe4363236391b1e86c8434001a081a0e0684034c01ac00d3806ac06db01aa4135c8cbe4281014e419be054a51cda122025d417550d3a8d3e43400341c0d8c06d113500bbe82290a37c519e911644c702e1809c085d4434ea1c910e4c8e4e434001b840dc806e6036301c000ddc071212f98275d08e08555427a87448200a14d00a6a10fc489703719469c10050e709ae846e3010f8087849b60dc404704239210a514bc4459170c05d44723a1c910e4c8e4e46df81b840dc806e6037f01c000ddc07120274a11c140dc15560baaa8b70cab05d5432aa15d851468c2e02f682f7809c0869d469f234fd0d000d07034201b640da20daf065f218b119be327a0baa85ee05ef0494c57bc9f001d0ca89342d687c5d0baaa89a42fd02fd8891417550c589cc10368a2bd91a0e0bfa235505d553ef0a0fd50a2062c4e608367d0da086d146d321a000d040d0703430353c0d8c06d9069b035580d680d3e068f097cc137e84e04fc881d1109a00bfa026a013311cf4949002bca2bd9345a0e8f4282025f814f4046202910195550ae0cbe466f067911b8c12c1070701c30140e040152e908fa5145c99ff0215011c1113c105a0caa86690667818640a10859d0ac505d5432aa17e817ec062104dfa1a750d3c86a0434001a080d0c06d9035a01ae4197c8579430ca636849321755177c86c646c72363d0d00068206838345c0d30069d03580359c0d6c0d9f034e035e80d8a0d9e06db07e44137e84e04316239e9292004d004c7018580c40097e13ff89fd9152e054e140501d410c32128403a22118809f48e064703a36fc0dc20dd7072381bd408e08ba74228105d8229013b51bfe870046df81b840de80e6e039201751468c2e9e0caa8fff033902e3d0b140cbe42bca2bd90c329b2a3e2e8b5f4fe30716071b02bfc593419551ffe04ba13f2832f925080cde0623826b90a1c25804960a72a832aa32b80cd2054a44ef018990ad42c5e154e05540804a1ce11b8c06e213e3018b14fa80b5e3e2f05d5432aa2fd80c4205f904dfa1a751a7e8680034201b641b5e0cbe46678c9e86d321a181a3c1f91073d29ca8d2c413904f1c279642a682a9c20128e6f439ca1b840dc80e0706ff027184f448d9f4368a36990d000d07034301b181a7c0d1e12f9826fd3f2207444268039e908c427ba0baa862c5350018680c40128405df21d110d8c89ef434001340858417550caaa78053a7818b14d40061a0339153782eaa16b44f028d9f4368a1a001a0e06c6069f035bc177c89bf45fd0af693501f17934281001092485d5432aa3ffc4e7e8409049b01d68100c0406024a024b84e9e062c53500186825080bbe4363236391b1e86c8434001a081a0e0684068b81a600d3a06b0034e01ab01b6c06a90fc8826fd09c08cbe44d72263c139c0cdf0673014080a948a26447f04ba82eaa367d0da086d1434001a081a0e06c6035a034f81ade0bbe44dfa2fe80af28c364c6d05d5432aa9b244e128c5e062f817680cb2271504dfa138109900c36020029c840c58a7280207233fd0d0006d5414f0401443ba7128200210a04e32868006b381ad84c6c15e608008d9f4340033fc0d84040e4427810a02d4c1ae80d7806ce057f2614869fa1a101b5e829e10f6105a131e052d0270283a4507c1001137e84e044d3936a82eaa9c040c58a6fe12ff02ef938be8bf6224305d546cfa98d48e2412490baa86554316230d84db6a6a045fb017e80a4c0528024a824bc137e869d434f234f90d40868003410341c0d0c06c6035201ad00d3206b9134d215e51ffe0b5f025d216b80ac484c83ec3040042eaa2ef90d8c86c9434001a180d3a0d67035b01a14137e84e04264010390850057942d705628200212490caa8474023a811d809320785040709ab10d8c8d8e46c7a4dd00d000682068381a741b3e069c0356036d8137e862c535001868135c9047466fa39b82eaa2ef94d408d9f4368a1a001a0e06c2069f026fd0bf80bfa0b5305d5432aa18b10c340bf60310934582eaa2ef94c6a062c430d012490baa865545df2188417ec09bf434ea34f90d000d07036c81ac8197c85260527054a8249217550caa8fff02dc016e416ee065e03a903a9c1df60efe03cc01f440fbc0fe743fb01fe00ff20498032c019684c5625f305df23d994c6a062c461b0188017ec062202fd01fb9137e869d434f234f90d40868003410341c0d0c068a035081a900d6806cc034681ae409c40579425f08aa8207c8e474392236fc0dc20dbe037f038181cdc0e7604e3098d9080084014201020b83ec00836022e810591ef4846a023201da113fe5f2e166e158a08008d9f4368a1a001a0e0cff069f026fd09c084d526d5040042eaa1b191b1c86c9434001a080d0c069d06bb0365c1b3e0d7a06cf01a14137e84e0431622fd84c28040e42640984061bc1001084c042802691a1382002107408342c1a0872149443b4233fd0d0a850004ff81a000d0c07a947b32367c0d92062c430c1089820021b190d928680034301a740d6c068504dfa2bd93f2a4e660baa908905df218b1134c8866124c8ba745cb02e5c4b24251a4bc819524bc019521b8c0725039c19a082eb21959191e0649450f05d6432b231dc0c740bd74647066686cfa1b450d000d070363034f906cc18b10c32815a4b9805554493219590a6c04aa25530656470f21c491b7e06e60737039380ccc8b870ba90492432aa10e40af286b646b7235bd0d729cc1434001a081a0e0686066f8349c1aae0d5e034681ac80d40049c496d0235d0a9484e04256014c50a0a8e6e0cac85c102ea2391d0e488dbf0370839b81cec0666429b018e84114438e0d8c86c9434001a181a2e069d0342a54c8a1987658c8e06568372a4bec5ebc26fd3738840044dfa49b114cc30bd1ef4311d043c19550d3a8d3e43400341c1aae06d10ce30512922d8919c48dc2443447b010010924a4d71282a952d495a255d4821a42b0215e0d9f43692369925b40680034201a180d420d66068f015294ac0845a022c01271081c843520a12416446b21398270c24990c300c2f12a726698128c895605cb84b11209c047e04778928d09722479495907a844ff07b2896d210b824928f78482612da12a2229dc496c1272124c85d5432aa19590a94a51c128f22558128c86f446f7a66981b7e06e6072381ce80ccca5225293018b10ce406211051a2ef90d0006c9468b81a740d0c068542170d9f43400828d0b8a55fe0f5a87c444ff030d87a3c124949721272092485d54821a367d0d0006a103630828d177c85c51283a255809388a5f029701384209c12940cdd256d809ac3dbe124c9a11128d24e611ef250282161b8d8249217551d8c85390320093bd2086862406cfa82e50d00068a06ab81b180d940bbe426b01451095a8ff6124c93d7427208115334c094644ab02e5c3de8917e0baa8bae126b83b190a7224df030c13d78821a18901b3e86d143400341c1a9e0dae49930926432b29334128c86f446f7a36fc0dcc0e47039d19ce85cb811842588848249830ec6432003279374ca0b9463701408168c689608028ba7494a01c99082c86e4041f01bb846f4175547ec247e37490655429c829d819cc07ad4316227f847c888961e8f0a7649050c2f030c0929913fc07b2525207ac83d423d1922d456da092485d5432aa12711a4e8694434aa42b00d0006820683892080d3a06aa035701ac01b3e06ac068301aa01b1e062c466f82f780bda06181238a1514142c050211cd81eb513fc3d1e0a7207ad44ff018607a3c12490da4a3e4434201294ceb417550a5c054a4358a1a081aac0bde02f68a1682a528344298c134428a41001092488e7023a011d4101c238847a31009439c21ce91b8c06e606f7a4608ffd0926922409268249224990938894740ab040042492249908120441022102218080c0e8f520b014e40e88a4474804a1ce10e748dc60373037bc370e7e3e4882a44344ff01860743423d840868a164870847e0248a8d8837943479282e8686031083698316417550caa8645120e018b10ce4062105df21b191b1c86c8434001a080d080d17035a836180d802423073d227fcd9a411a908720adf1206216a10b34859c416f05d546cfa1a001aae06c60dce05148821a4a00d45411e896b417550d608d66434001a100d8c06d237490655466f819c82d4c10013ed8945a0a9a89ae853d083b00aaa849148b587109175a37180e688bb647ae1002098004c109bd040042eaa1304098466ea092486554363236390d000682068b81ac01b3e0d16031628f5519cc50960cac9a7d0d2c06c4d226817521b3e8da6434001a180d140d1e47ab05d54693a1a550d000d0706cf8363cdd242fed24ce696a0800846c446b2211822ec100109248655440b8103011ce0474023a811d81dbc077804070125847808671066f819c107d417550caaa3a603162410c188e0672031082ef90d8c8d8e434001a080d3a069c035601ad41b0c239b04d708ea9086226fe46b885a9456fa2bb84dfc17551b3e86d143400341c0d8406c6069f02ef9472c233846b90539144d0b5e1ded19d50aab12c1455f0c6f193d0b5e077b28bad25820dc6037901c5117848d0d455e863c060f036f90ca88dbf1ccf05d545d7027ec19ee236f077328dfc1dcea362203723770643017550caa8c2e065f217b4417e1b660baa8640029c828991aae8680036a817b464f42658185c0c6e119ea14250d000d56469b81b640d041047436b083b51b0c3719175c1a780da01a0f482189ae84fd88d110baa86790804a7cfd1cdc8738439d22eb80a400dbf06e301b983b129f160378037bc33b806504ffd81b55355c3b9e124ca29f0cad0520466d05d65157a1b953ef286e60325140f82eaa1aa80bda1426128c8482082d05d54218a2b29180012f845d68dc6037101bc80e280cf702eaa8c6146360bbe43632363d0d000d07036a836d8148e0522077323b9d0ca08651431b01900823c15d020b4291c1dcc8996342922f0077b28c2d0862043903aea23e836688ee64a36a8481131e052d33e523090e8f9f1782bb01660165c22d503aea1df1366899a60ffd93da825f08b8445d68dc6037101bc80e2822f2517b01488773c13500c841eaa48d98650916303bd9455e0491447b20f8847b1b9b914586548493219590dec0725039c04399174e85c002e0a29d9157a2c282eaa3ffc0cf4132f436d21a081b0c06c51163a8a7017ee7ab2284826fe0802892642cc02cb80eba877c443d821dc334c04164371245a81b8c12db128d0641169f06411161a4ad832841904f504249928aa143e1156212451b8c06f6039284399174e84a802590946857302b9c17ae8ace082d09bf42fe02fe85a7c100510f4087e082d0728039a22938493219591c9e872846df837181c8e06f6039c04399174e8b8602e1043e44a341904f7ac2f5d159c7b8e134e103a0878043e082d040e426a8bbe8a609b0b82eb28a2c3ee28654457da15f9180e0bee17af13930bad04004433821b820742f5d0c72199a124ca1071132245011b8c06e203790124544ee1b8704a321bd11b7e0e1e44370926454b012c444de894642cc02cbc22c43f3e124c8a960258825190de8916206df8375c2f560ece45970ecf867b82cdc448e225e478f089143e6c10010baaa24c42600130409840986073f81db81e6e0f3e02020203c0bb20f2745af066750a8c65ee43a2a2481122213f910d42d783ed43cb80fd08b5e43a304014493287a844300946437a21bd50dec8dee46df81b841b8c06e4037401bc01bfe0e1e072381cb01c6e06e207170124508f81030020b210b010bc103e057f82d781f9ea21b454b0874d3668059242ea2533108aa04f640e920540aab1b3429f311ab0da31b8746e301c94401e20dc429602a580baa865550ed8877043aa99e4466f02d781dec0fcf50f7018b1185e06190942032f940ac07b1436ca1b691b6c9f810ddfa1a000d040d0702fd065dd0d600d860362835fc08fc1a2a02cd05a9832aa367d0d0006d936eb0926451f0147443b409464dc3a371843c08b7f10a221dd906e287550a640b5e1eef0b5e0fd90b5e1fad06f646e3023e808f810301edf0b5e07e7a30d87a7c4104200c85080a4009fb10ce8863009248926432aa86910b740b7603a903bec0fea07e850d6a86d0128ca0dc429903de940ca86d546d7a1a000d080cff0363034fd06cc1bd10dec8dbf06e301bc0092288fa42c707a95046284600ed08439047d03de9131e11b840cb21a143c10787c7eb423e842aa0ef610a90f778200217550caa8aae055781f281f7407e103ed215e1398286b6435c21a000d0806d906d798d590b6a862116fe215942d504014493285b8128c86f4437aa1bd91bdc8dbf0370837180dc806f0071b81b881c5c0491457f811f008fc04164818010b010bc20e84310059290a29b87906f22dfc42cc092644a321bd11b7e803a370e8dc603929ba587bd211f008fc2065481801b550f8a86800361032185a746e1d40688dc6029aa04a820027955100e832a124ca06546d72341c0da2062c50a4266982280a025128d0fcf502d81864d4f437188a04812914ce80d20baa865542ee818b818bc0cb7032e019740eb4078502ed019640fd8864e436aa36b91b5e8680068381a1019fe0d27036701a340da206b8109306cd03b6413f8210c1549431627d68313420bc207419550ca286504d77a18d818fe4a06108e04240a2911404e3fa46a4fcbc249920649c7f46e301b880de417ab4d918375d29f0452a08009f6c4a2d0269ca09c45011b8c06e2037901c5041f012460d000d07034e834181b1e83461d8c8b2f0f89062c4940206d8200a249908f81b87020b2251910bc06f4457d236fc167e6b1a0c80327a124c8906053d12668bde869e824921955149c0a4f03e0233dc190c062c4513246c86cfc3e79186c1e92404c85c04069098f09c1040042eaa6a3429280bbe44dfa138109aa6a2e0baaa09a4fb62516809aa04e044cb0bbe82002124908e8078202002124911ce0476077b23b99147c79e62368327a0caa8cbe494219b3853d026dc27c4816432ac1bc0248c195541540c9e436aa36b90d000d07036c8828d0da20cbe4339062c8a758b0f832aa19003f0232fa0baa865543170317864f417550caa86c6036c82ef9197c862140db0c360f55141a0bab04004a2d01039099413820a8a096f02492195509388a4f03e503e9c0f70a083141d07ee461b07a9831c842a433747dac20b4171900b442dc6df414700a3c3dbe080085d544cb0132881bc17550d3a04e04a0d145a832aa34193a748d0706239d88831c8307832a417590cac862a04eba13a50cd8535a09ea271e0baa8655436301b640dba1243177d0636063720468328a194118dc804e0daa8dae43400341c1a4e06b2096d054a86178fcf880e8cbe831628058251a367e38d61956370e251a0cac86f446f7a36fc0dcc0e47039d02e9d0ba88b9622690656439281ce021f2174a39307c5e0ec08c361d9f11404dc503718dcdc253c49345f94200c10010c589d3a0368a103928b40d0704d391aa8d2d86e987b7c249940568dc6037901245096204b202aaa53bc2e9424990e20072502aaa12d02e9480911b8c6e1e0cac8710039c19e0849322e5c174e8e474392a36fc1b8c0e36037902c99096012460c58867449930d9f831f07d50401a87f63fb30b7f374b0e47207d0fff0ffb27f650b70079807f3a40351cdc8738439d236fc1b8c06e6064301bc01bde07c542da07fe0248c56d808f4251a124c9f8220611ff443fc9fd98ff827f651ffe05b41fcf0926432b23ffc3fbe85b802de02de80f3207f442e921c951b8c0c8603e32406c1ef68a3e3e2d1fdc43cc01480f8b43ffc3fb00fe703209ded82eaa1904177c86c646c721b250d000682034301a741b0c06850fdb012450de086f246df837180e0c0e16073701c40190c1ded43e2a45010cac9fb70333214f80a30855545330a0785c390e6823f032183bda84014249219550b740b7603a901f150b4c8906024207e9c27c2105a0800882e020721480084a4ae608009f6c4a2d0147808d889be446ba106828968896099905203ed90dc6037117ab8200221bc15ee841d09c10e9e421c90d5847b094682eb236f90dca8dbf03730399c0e527bc20baa86854e9d21a180bf24dda120c7db60baa86d946db21a001a0e0d9f06c785528316417591b7c86e546df81b981cce072909c98ca7839a07bcd0c1c329e14de13d208f2251a28b426fe124c8dbe4371236fc1b8c06f0037b0124511ec0907128d044909d10400441b010740abc0c37429684e88200210d815ec8af7458b020d8235428d80a440a470fa707c5d190c1f160baa85f903162367d0da28680068381b641b5c06554321031f80ca287c509318f6f8200212491ffe08e7023a011d408ec049a076f01df80f008f0603c30201c092c1e9f077b22d983d22065547ff87c512012873846e307c6c3e2e9c984320832b833bc86504340070500d8406c43d59051d051f03b9d20363b9a3d1a19560c820c7f3b1305d54f71018b11b3e868006ab81b080d8806c605df219043dee840142eaa1955169e8b4e42b482fe80b8a0ce705d3a14540e4a8ee746e301c502060842115f50fff0f5622b785a7c43f45d3c17590e50073405eba329d0be4329a0bac857002e402be915f68ba745f30391d17ae8dbf1c9f0572082d05d54f6007b583db086da46db21a081a0e0d8606c79ec6832aa7b3c65f417550caa8621033902ef926b8363a0b907a9e0c32077c45bf843991b8c06e2037901c503d8a12463d362efa08028ac6023e02be910bc105a124c85d5432aa17e419be0bbe46c7a341c1b6c0cbe430c81df116fe05d44873223d81c8e8dc606df86e1c829c2e3c5a74311cdbac1455150c289e1b7e1bc23422092642e404b11090a09070c0a094682b60b4f82eaa19553d3485203cd105fa169f05d545df21b190d000d9f031627751147c08fa1dcd0655451b063803d161d8946571e3782eaa1955393099dd030d0333c0ca286d646d721a081a0e0d3606ab01b440a10062c426602fd826f479ac3b129e75253305c00cdd0655436aa36b90d000d07036101b440c588672066f8b4e82eaa1955175c1c98430c8333c0cd00651436b236b91b5e8682068381a100d6806c1036881ae00b3c062c42b1017e82bc424990baa86564f0fa14a40a540a5703a501f540aaa8cf7070fa1b840e0005200f2222eb8f1b419553b128cae0f1ba18583a3e8c2f030c03e7d0f4a89d74ee5811483b2472442eac19550a4012450e4c267790d000d27030b01864199e061a07cfa19450f4a8daf44eba1a1008a406b803b224b6821441c5c383904004249217553bb68441022103ab81d5e0eb6067b877f5175c1e0e421c875803ad61c4608d50655473d2148039308cae06670333c33bc86514340036b90d8c06d9068381b4421281adf0e8905d54efd0747cef64185808720e7a4ef6a30bc0c30075047432114808e48dd746df839b8ef341755177c86c643400367c0c5885203ba906564617818600ea08e864229014803b128cde033321708e5c4760d1f8c0cf70ec8876883b809dd3292919de353d05d5467fa34190d0a8680068381a180daa770e0baa90a2421b034190d0a9549068381a181b6c06c90e388bbe82eaa19550c2c1d600e8f82ef90d8c8d8e46c7a1a000d040d07068b8359c0d6c0d9f06d381b541b3c0695057ba18b13ab01ce14e8c832b80c3207664313241c82b141755175c1d9d0eb007560eba452510baa8655467fa34193a7486800683817e40c4206d506db1c728ec62188815ac1cc10ec00af68ec3a15a82a665252390472221b6c32fa0ad405d5457b2747ce3ec17550caa86113a6f0400456b018883982062c42bc2367d083206800e34a1ae884fc69f42ea417550caa9d6b0e60818b115ec86d04368a2fdce63c17550caa85fa02fc8188415ec8cbe435c2333c0d080daf0c9d06d946db21a001a0e06b606cf8363c38be18b20baa86554ea602bd90d6c86b84e60a1a000d0806c606d7874fc5df410010baa9d4442b7017e839821d3a09a90af782eaa2ef90d8c8680035b135a8310817e4197c86350c9d1a7d174f0cff4e6d8d0686438bfb859b87180397474ce269a2bda0baa86160e6b833dc3a3e0bbe4e8c81b191b1e868006838367c1b4e06d506db018b139c299de451f023e83b141755185c05ee02f682bdd38f67306080084924493217550caa8bbe4363236391b1e868003410341c1a5c06b606cf8369c0daa0d2f034a836d815ee8af643162157039c28ccf030d018640cd006690cef2193938aa8a8e0543028f8106c041c025301271168e05a404ab0257d115c047146eba1bb11b7e06e1037a01c60128c85c1089982c3cd8c41955197c9a9e466f828f80c70193a0d000d0706cf836d8e5dc17550caa9cc9462b018840bf205fa057b21ad90d708680034201b641b5e71ca3982056c15ed0682068381b501b5c064e4d2d929f835b235bd0d000d07036c81b44265e18b20a4072be108c103a08e486ec437721b840dc80718039302c3d167c1752080085d5467b8725d175c1c984e4e217e80bf20650436b236bd0d040684035a01ae00af08619020c8562831621b451a0e0dae242b123d362905d5432aa720839108cae0e4702ef9353c19b20d8d05d542f6819450daa8680067f949482eaa1955197c99de434001b18dcec17550db292201b6d102b48b5849185df2470c35b419550d6c86b8434001a100db20daf065f2337c3274481c327417550caa8c2e02f6832f918fe193a0c440c4738c3040043162367d0d000cff035e01039108c1632377e32fa23ae70320baa8af749aa0af6820022bdd389e883609a106c685df2188465f4175515ee8af642b1217e82388359e080085d5457ba2bd9207a083605df211b10bf40d1e4944862c8e0e210d8387c8680069384b68e1d41ad81b3e19de081e9b1482eaa19550d8c1c2a057ba35bd0d708d07034201b441b5e062c43282194519be05f93441040042eaa49fc106c0bbe423621a351a3c8d070343035bc1b4c0af642fd062c82eaa19552a9215420328a18b1199e05ed353d06d546d721a001a0e06c6036c81b44374418b2124c85d642da023d837f485ea07b7233dc37fe0946453f06ea5120c6fee0dec8dc6023e040c037541f26080285d64df2a1310098a04c603cf017981e2c914046e301bc80e180e660248a23e837768486053d028bd35fe325a37c29b8746e301c9496741005124c865644a3253780de886f5437b237bd1b7e06e106e301b980de00e47070381ce8092285d445d3a11f00b8004164dd7210b808581bc30333229fc19dc5ef20bac865646138185427c417551b6c8d0706c7914d820021e310f1c8cf7051f010e4341c04e044dfa132809a809a70a11840e878b033dc206007ad4a90950e8248a1bc91b8c65de0a3a1942172e174a177c86210c5905d5432aa311c0c440cbe46170bbe826a0bbe849326e1c128c86f446f7a36fc0dcc0e47039d01751371c2e9e174e93251c8f1b380cad085e0b2505d64dc2065684932399d3704452a080286e2037915b88318818c8653424990e68873646e301b980e4a0de705d3a12c8248c1959191c067504db84fa830c8cbe8200a24990dd006f006ff8391c1cce049142ea22e9d096414de04a321bd50dec86e106e301cc836b409d6421001059206005a002428193065341005107c0b7f08ab04014493236f80de8041644a321208092286f246e301c400e4a0555425a0ba78493214d0368409d7438021b840e4840ce129c249a2362325e0bac8656433322e58340a8c4e031410c1857f859182e0016800ccc8676194d103246e301b880de40491447b067fcbd5c12c04a3415d4189e164a124c894e34e104014238a5354937436fc1bae5eae124c849144a785ead0cac86ee489721b900cda46961b7c06f4202108fa0f790aae0557857888e20d9f8d4f062c8cd58155526c88711445f01b90d3cc391d20406b36359a19af42ea2375d20706ab61cdc873a46df81b981bae0e4706f79028832b229fc0cea067604f7a2e9d216e381a0d000d07036301b440c588c2f284d0b660fd90b660fd10b660fb505d54d62a6ba82eac175533d2860906070bbe873721ce10e748dbf06e301b981bae06e206f797b88200a17590cac84620238a375d0ddc8dbf0372038180e2c0e360737039dc0e22072608049ac284c78c378723a1c991b7e06e4037a01bb8bdc42b18990c391c2ea419450ca08c6e238106664d5fa2ad8d54424990cac866645cb029fc0c501aa845d3268150aaa84fa48f986a9834988aff428b012a8931446c8513424990cac8b870336866ac4a342e580c502c9a080285d64262013141e2c84620238a542827c417550caa9a93065f21b651b6c8680068381b541b1e154a0ca105d5432aa188419be0bbe4d2c86508a4a0265827041328207419550d4a06d9065f2189014ec279e201205d445d3a17008a0c19550d8c06d9342507264d3c21b90117e06ee08e30e474393236fc0dc806ee0238a11c908c24be60950168108e50926447b025190de88dbf0991a391cce6c11c925d48dd74242022fc1b7e0dce25e50e4f46df872a8200a227c08a24bea147c19422676195623681b1a124c8e6e439c21ce91b7e0dc603730375c0dc40def0238a5930808c11880cac9a394238a17201bae86ee46df81b901c6c0e6e073b81c98164e9009033322e9d0b540a7f0cf106564231011c51bae8dbf0398839b81cee0c9708048199914fe5f320924865545278a06824923ffc171e895704af054a86ab868810c80289a1d1e85210e8d05d5432aa1b180db267ce0caa869d469fa1a000d0806c6036c836bcd09431b8be042c5c313467a465f42e9d216e1bd213f6137a0caa869d469fa1a000d0806d906d781945340419420cac8e6e073b99a7831b187d8a5ba172894a41bb9225c86e402e011a582eaa19550d2a8696468381a181b1e06dc08fa8bbe82eaa1b550dac8680034101b181aac0bbe46370a0f82eaa19450ca08c6e063f0bbe832b21c400e70197c0aab066642a005558cbb065583348655832aa19c419cc065048e0862c866f066686b3054a832b238790e248dbf0373039b81c9c066642e005d4849324588128c8a7e08ab14f18cdb0401866f862c8249219551a2e06b006cf8235d08d8854a4316212b819cc43320caa86a5036c9762836c8cbe8238a11c9117c4aaa0db292800c59053c0a9508bf255504014238a5354117c105a14fc046002aaa53b4238c19e033341bd11bde8dbf03730391c0e74130a0cad06554cc89492832aa656032f2180404fd863853034998b075f2524913fe078a426f21a750d0006a5036c85d04950c24990cac8598059783c9d0f2a8b6e0cbf025190de88def46df81b9898645644172e4b120a6a199a2f6485b430f909fb0cba98e1823292ee836a94a48200a249931d418ff020b236f90dc48dbf06e30391c0dec073804a324024259c865645b7012341e4e8598059703af90f2a8b97023082e9925dc85c202a006668200a2499093a19464804a39b90e708dbf06e301bc00dc4194744fd8137931c098ea0c7f841682da182c8c96227dc326418e14c9aa2db81e4e859802ca83af92d0489ff034001e290d1406a5062b9249832b24f8429a860b2080298e14c75063fc082c891e28cf191a03c5213f02f64891e0200a195931c298ea0c7f810590dc498fd494a2371819de0738096e90e68c7e0645c0b6862c2080289fb0c82a2db81e4e98e14c75063fc0b300b2e020b23af90f2a8dbe4231011441b7e0dd708e118e14200a63a831fe04164c1a98fd843b821e8c74463c449341005124c847e0c0f86349091a09fb0c70a639831d4041646df21b891b7e0dc6070f043990954155610fc087b0793a166075f429b814f4078d4288a49406abc13790caa869d469f234fd0d000d07034201b640da20daf0316219450ca08cdf240f05b40c62060c8319489fa03c4214d0306a1556124c847a078ba5f3c317c094f0aab0e1e4388236fc1b8c0dbe0379182c832aa29b814f4078d4c40a14450d0006ac46cf81b540d04062c432821b6891941959092286f04378a1bc91b7e06e106e301c181c2c0e6e073b01c400e4a189d453301555311e8a7f21650926432b23c5d140e17cf0c47a2a580954053602e9219990cec1864028c078d832b2155514dc0a7f053d019990f1a8b870c40a1a000daa0651430b0319c337419551aae06d902892190065f424990a401855078ba5f3c30b804914378236fc0de80706070b01cc4128c8a07053f019550b44186403c6a14612a4c863e066f1241832aa32182a1c86d543400355c0db2143f0a2504014493211f8303e159004a325f9837b41005124c984d423f0607c2b200946496c86f6849321959092286f04379236fc1b8c06f4037c039b80e20094644ab029f80aaa8532053381e210ccc8cde02e6012d508c015601d7d0a6e053d055f83c6c60c0300860aa124c849d09f086078080298190923040148a0237180dc406f20248a607c082c88f7078ba28f8c0641210bf7c1bc91b8c10e648191760847b180d823c811e8082c8f17451f17ed8200a16c8296e0479082d0575026c0119021846010bffc100522808dc6037101bc80922847c0bf684168493240250e7486e606f797a58bf205fad2fea0f17451f016d022808dc6037905fb4248c16d022808dc603790406c0922878d428e811f80908563e0b685fa20aaa8a670ccd040148a0237180dc440fe080285ad08a0237180dc406f2038a01245207e840144932120810bc0946437a22d781b7e0f27472382be9167e17520c6c178f4bdf065185cb067882eb2195909f284f8454b029fc09b0066645eba170897841a0834f419450a1286d643410d568200a10b8085813ea0d64152a080289264238a11c9117c046025eb078a4ba4a5e912012873a4373037bcbd3c100508e28472421612f3847b024992b82251a124c86564bc4225580a74178c047b025190de88def46df81b981bae0e47039d01751174e97904597845c83cac5a6875f428f80c6c0a5e141f092645b703c9d0b305a820b680492432aa5d842ed2049c44a3845011b8c06f20248a11f811de1772065f25d050d4a8d4e43400341c0d5406ad2ed906d9436d21a000d0406aa0356042780f1a901b2e150655434a21a590d040686035301b702e8232fa2eba568e1d7c8b86059787958249228f80c6c0a5e0507a1aa90d000d2706ab81271128e114046e301bc80922847e0ba5a29bc288c1e3508f840c22c4c16650b5285b112e8086d14683834f8b3fc189085341249124c865543162410c0c40156003c425bb02de08680069701aa81b2e05b40b7e825190de886f5437b237b91bde8dbf0370837180dc806e60378037fc1c8e0e370371037f81c5c073a0248a271c11de16ff065f24330186e86da436e216000d040686057f81a980d2c1016424e24b68115c5c1e1e2e8a3e02970a0e8200a17510b2485be042f01299082c852c29c1065646671142824921955128e049c434b21a180db80cbe43348333c11de047a02850f178249224990caa96e20cad04924493219550cac8542054302a1c09e016d043400349c0db2049c465f2251c199c061904a321e550de88def46df81b981c8e073a033322e5816fe2e9a0caa8d17035501b5411ac90cc466781945141e05ad078ba14c8afac1249124c8ebe4b5b02519128e049c4693a1a510d000682034e834580d4c57220caa86f446df8375c2d048680034501a940db21287453b032f90c34061903c421e5508a411ca092489264493814e82d2c0ebe4b42825190de88dbf06eb811c5115c04f14b4186a5832aa116812de04f14352a1a990d00068203440345c1b3e06da046b2410c197c861a030c844d875f259f90d00069d2cff06ee495605d4829004de832aa19590d4a06d9080b213c9115c06200312032f9199c047146eba1bb91b7e06e4038b038d81cdc0726033322e58164c8ba645c30aff824922499153e1009473721ce10e72873a46df837180dc806e606eb837fc0dc40dfe06f78271c128c89470b1a812710a741647075f2100508e28472445f8113820b4195525b4045a0278a1a950d4c868003410345c1b3e06da046b2410c111e0616065f2275c0c341e220caa8d27434b21a000d0c0d9f036e0410c0c2c0cbe430d018640f108795445389d78200a249912ac049d0ae5a16b42c309009473721ce11b7e0dc6037801b88adc412490caa95d04af6a367d0da086d2434001a080d080d27035281b641aac0d66024e24b682c000f17451f014b8141e95f0431b11c28ad1057d4202c95f04457014740f1a8a7b04830406d1b8c4bba14dc0a6f02aaa1e35259a1c420caa854a4a3784f2882182e5c2bd00f174ac5957b851f057850d0006aa0a7c214b011de283a09248655469381b64093892da065f214b80c6c0a0f46ab21a08258886b104830152914de1e361d7c846105cb811c526402e9e2b8215b30ae30ebe8943a2a1826f416d008c20b970ac5811f0a82c100520128e6e439c236fc1b8c06f00371016d009228482207f04014248a1208803412490b68159746cfa1b450da48680068381a101a4e06d906d703598093892da0acf823e878bc14b00a6415530f110655451f014b80ca2865042a5218d80ce232fa172e158b0abd83c5d147c12c4423f024180f1a950e4643046cc513c24990cac84b102a0012450de086f246df837181cdc07250333217002e945439190c13db0dab040142eb2410c0c2c0b970ab001e210a640555470f2387d1b7e06e106df037380dfc0e36072781c00138e04ea426681338082c8bd742410231c8f5c12490caa861a065f21b650db8868003430351c0d2c049c444b0297c274412491b3e86d0434001a081a4e06a4024e22258807417e45df410010daa8dae46d7a1a001a0e06842a33040046cfa1b451b4c8680068381a1819fe0d2706b783478a8ac32f9217a2efa084c235e25b4235e0baa8cff4342a1a000d0c06b60364815e10bdc2efa1b3e922313cd0482046304b582eb224180a308a2e43020c96836aa36bd0d000684067f81b180d7010a226d30cff069381a340d70040e485104b6815ec884e11af06d548f80dae828e83218328411c509f290dc1baf14d5444f01bb12138275e0802847146eba36fc1b7c06f8020b2120825ac1ab127a486820340945a85af0ece8493245011b8c06f20248a12c809620ba742aaa39390dcc1c4a0e2286e40ddd05d642bf2539c0be22f5e0bac8afa45ff857e82492349c28e2845a093914ce08030daf0ca3092646df21b891b7e0dc6072381bd827b817520bec30fa113c11ca0de086f24827236fc1b8c0e6e27d1083e021004e9832b21bd10dea8dbf0370838781c8e070e02aaa2e9d19de1506124c8dbe4371236fc1b8c0dd7037b011c908a0251a295a1956124c8656437124a511b8c05c9037b01ce021cc92dd128d09bf434ea34fd294086800342029d80db20daf252b0ccf0ca3086f021a04c70a4a41a751a7e8680034201a840d4a06c606d78138409e48651491290898200221bca0543af90a001e221cf485001d0d040042eaa2ab8155e07da421c940e82eaa19550c5c0c5e03e4233dc0c180520053781344193c91b327cf0a6f02688518508d0145a4340a34190d040d07035301a8894741a840d4a4a3a0c480530197d075d428007718249219550a4c0cf70a9509264371237180dec073809f5094689e9026fd0d3a868006a781408190c144a08008432021a840e89d6140b89ba9379837821bc91bce8dbf06e301b981c9e0e6e039281cd89cc4100109248cff069384d242074175526f204e04316226fd17bc0bf6177d0539197d0e26438a21c551b7e0dc603720393c1cdc0725039a93988306857982cc07da8693a1a550d000d07034e8363c26f213820800840e485224e6c67fc42c467fc18885df412942a542fd83164175519fe8685434001a180d3a06c9027022f785df41a150d0c06c9229b05d5468ba1a00185e475a20b8103a0990044909a384e083948bd7830681660224215e628124fc20868103a0802892642eb21959130e04c605b7811e8128c86f4437aa37bd1b7e06e1037301bc00e100e4706ef01ce80922850d45d3a243918ec4c62080288f727c70400467f84f2d108e103a0cac9294499c10e682eaa195518bc06300a25041645b7824990dc48dc6037b043990950251a2364144a278a860d1ded0dbf1c4d13d403b0227f83b0c27fc0a001e8a1aae86ac434001a080d3a0d8e09bc89bf86a78355c0a041446277010020ed889ff0f6d04004249211d008ea0ee743aea27fc0ee484d10537826fd2372144624461a761b1c86c84364a1a080d080686035601aa40d0a0502020721200288c1005124c847a04a321bd10dea86f646f7a36fc0dc20dc6037301c201c2e06e2039d04e4080341a00112c4d060850103a0bac85b602ea22e9d2608860e060f0bd7831e0bd78200a17590cac89870262013180a1a8a2f463b133c8693a1a550d000d07034e834189c0434fc137e840042eaa2698213012c3177d0618177d05d543041340834301b245df41a18364c19550d8c8d8f43400341c1b3e0db6082192a1884c013810990103a0baa934c057ba2bd90bdc4d360aaa8e1e4388a36fc0dc812f90377047282b6840e8341036185a74100115ee8af649a8a2afc0ada40da0bdc05fa177d0abf081d05d5457ba2bd9157c056c177d05d543050303c5df422bc24e431d8337434f9236a11b2137e8cbe491f069d83400345c236430585df41ce00ccc8725254f06480ccd06a5036c8405465f42e1c8a0c24990cac894644b38173011bc866642e10456832aa19e884541b651b6c8680068381a7423b684c809c106800dbb0dbf071b059184932452432b42dfc2c244ab0377440c915f48dc60e291245253d0dbf06eb81188238c17243334249916dc0afa471321c551b7e06e4037a037980922847a25b90e47039d045cc5d3c195914ce050c033321920653419590ca88ca7466b019d833341555142e28ba0d0006d9254306e60e5312ca082d04014493236f80de8041642270946841f0416826c815d4218431e80c3819ba124c86f6037d045384a341005124c847246eba36fc1b7c06f4037c0105908f20946453d82418925c2e1c333424184a342e1887344b6024943718803c12e412de1272124c901b46e301bd80e4a073804a324024172e2e9e1b8c406e0de08dbf1c2d092646df21b891b7e0dc606eb9013882704918936040e86838d3e849321b8925288dc605cb81bd821cc85c1128d0428137f0b6602b30afa881d06d582d8815c00b5887214391236fc0dc20e47073790488372072685c311a9844f841682ea242e033342e585d3c36fc737419550d4206d90270a186865f434f82704333c31c410010baa86554207218448ff431fc328430d82ccc1001215e103a240e19461b7c86e246df837181c8e0738209104e1202d123e197d041642b90afa881c105683430da682f686518278a13c90c4a11720caa86240844a42f465f41a006cfc17b82eac100521cc8dc6037101059113e047246eba1bb91b7e06e4073701c98872411c508e48461244908bf082d06e2082d099709c1069d09c104004427010a0278c213822e425190aaa90ff0de90636197d04014493249511b7e0dd70239211c5113e0461045f82519082c86f646e306e289270926835ca1a180d4013820d00069d09bd06f4037c02519172e0461096b049244f3213c9095c1172243819560d0033fe197c8c7e0ce90650465f21b550d001b660caa8d9f4368a1a001a0e06d906d7032f918fc19420baa86110cab0cdf197d0cbe434306dc853b018900baa89e74352a1a990d000682036a836388fbc17b42eac11444a341a00352c18940b2a18b20d000d07036a8363c8fbc33fd1a0c8680068381b541b6c482a2428481a0c8219420caa8692469321a000d0c06d9036c120a8249212e012dc12720ca08651463f0333c65f417550d2491c442eaa34990d0c05ed036c065182eaa33fd0d0a8680034301b540d92065142f68bbe831a0cbe86838d8f82eb242d1189c46ea0d000d07036301b640da242960bac8575021823018593c17590bea4772080285d642b202b1c082c8bd742ba010c10c002bee17dc19ba08008d06069f04260207416608e741b185df418348e7417590ac8057e457d246fc17fe2f5e20dc107d08432345d1a3c8680034301b180db20da6214b0bbe434006c6853b0cbe88a60dae83208bbe82eb215f915f485f102c705868603867888d9069d8270234fd0d0836be1a0e1a360d001b560daa86801aaf05d64603818042c8419590c5442da0c3c19ba1a0e0d3e137f06ee489721b900b8407260ba9040148ca22e1821cc85d446e301c990dc406f2037201bb808f20416443b82379085812460802892648c5221dc10f604164371245a81b8c06f6128d092648be84138174e84914723a1c991b7e06e4037a01bb8128c84b011bd0926432b245c4128c86f446f7a36fc0dcc0e47039d017510b844506124c8967025902379092286ed46e306f2832b236f90dc48dbf06e30391c0e7010fb21cd0656437a237bd1b7e06e6070f0391c0e74055542ea22e9d0b84441e124c84b40883215550b84071242ea21b9872742e5c25ac30bc5df4341c368c391d2070251a128c86f446f7a36fc0dcc0e47039d02e9d172c199a124c8656437b01c400e4a0738087322519174e84b402e6015550cda199a08a004510f5109d742ea2425c380424990cac8dd74377236fc0dc806f4073701c98128c866642e60ba7857b226fd0d7286860d41040142eb21564156c07dc45c30175121a01616124c8656487f01751174e85c20883025190de88def46df81b981c3c073a02aaa33bc333424990cac85cc025a019990aaa8e6e46df8e1e8879092686e30725887c092685d3a17080b98199a0dda06f60392811c1128c8967174f0e474393239391b7e06e4037301bd00ddc071204a3211c112cc15560e4a0738080485d482eb21ca00e680bd7465322ff832a437fd1b7e381a08008492420721271109c096f11af0400424921104088411aa208632fa212e1c620db28680034e89be824921955197c86d9436e21a000d0c0d97034b030dd112e127217ae89c704eba17d8274c363d1a0e36da0aa8100942e8a39b91b7e391e0cd430fe0dc238fe172c0c4e164f0cce0ccd0680034e89bf82eaa19550c2241f60baa86554308906e82eb217c40be8195214ec13ca2086425208009005092504004433103b84ef89bf82c08afe853781474288c1b84380410010814075a212904d2137f06e10e490dbf06df041682eaa1955211c86120844a30b865f417550caa862c4308833d865f417550caa861220bd04004249241c8081c845804330235d20a404b9093905d5432aa33fd1a0c868543400341c0d0c0d9f06db01b24831c1249086c10500829049c82eaa19551a4e8695434b21a001a0e068606cf8363c0db81043065f233d8185c062c46230bbe85cb894682362106827042e9d0ba88b9705c309468493225dc12f4251a0de8251a12de045a11af04b90224046c837821bc91b7e0dc6073701c9420122e9e09248655424c8126865f419e80c4818b209228485023e041685bf85d4821b0158057bc10d820741a00361422dc207436fc37a42ef9081c86c943430685825405d4839c04024815c10050dc406f2020b21210248c1bb40dec07250239211c5124c8ba742ea2259c0952251a14f6251a1b7e36fa0a40060c09c10a5e051b854a8200a1b880de4049142421006827e04f1853b0189027a41bd808e28461128d0946422f041684fd04e882dc01f440fec07f9080086568200a1b8811ee105a081c849c46832341c34ac33e80cfc199a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17203 21298 == neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17203 21298 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b74 : f 74 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 109, 113, 121, 149, 153, 168, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 149/2=74 by decide, show 149%2=1 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b74 : CertH5.Sinz.extAssign p w 74 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (74 : Nat) = CertH5.slot 9 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (9, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 9 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b60 b74 b76 b84 b96 b103 b104 b106
