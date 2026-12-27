import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 101715094462601)) (.fork (leaf 101715094446217) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550627475))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 21442960056323))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524477583) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 130572843752768134553338000)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 100617327796375) (leaf 135801968418967)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 1646665) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107132035271) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 130306960662733)) (.fork (leaf 121510062301325) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 122609573945543)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 113813078204559))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594038632592) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 134704470319301))) (.fork (leaf 117112149942421) (.fork (leaf 134705007239381) (leaf 121510599237781)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804116164807))) (.fork (leaf 118211661586583) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 119311307448473)))) (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (leaf 15772475619)) (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295513)) (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768221) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4276599) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4596271) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4489649))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4522455) (leaf 4538839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16730b4585f2c2b0208c90b9885c442fa20c0b05058582c2ae60b730bb9828ac111616ab04e2878242c6a172506a249f2619ca33c91ea88b622679308010bc485fac10360a1b0f3982dcc11e6080b06a58262c3ee60bd10be8828e445120d21046485c442b012cc9860087a84126e09691bf887bbc44921e73040582f442fa216510588886c4168e08c70eed878ec2bb60cc70483899242b821e410f9087f3419fd26499b588575274930c010ef087b843c812249860085fac6c12166f1ea88b6242f1e1de10f70879042bb61ddb05a3886c4162217d105728ac227b13087104c44b62619ca2b0905e885f442ca20b1110d882d1c3bb60cc7184485d743b3a082d067f48a263f1215d50554835441052161f06228ea4261130cdd0af5877ac16e617730ba587a6c72112b09866e8282c3c160b73047985d2c13363909849c834e43d4616a30b7e8b8262f7a0a3c9b04c30042fc209e105f085e3c3c8215db0eed82d1c43620b110be88582c2ee61deb17f8c5fb411b937f18600821e44ae23af10b378278417c21e410aed8776c2d760b4710d887e2410a21f29047a87d324de30b9d06694ebc6100217891ea88fdc43ce616730b458356c7062099b0479883c63c1632709fb8c337410160d4b064d85f443d4616a305a1879e4147a16fd0f1c495c6100217890bf58206c14361e7305b9823cc1016098b0fb98c9c617a217d10f888324444a134718400833742ce617eb06ad8e0c42d360b730ba5834e412721fe9040c856043cb20a3c96d8c24b4126d35b18b4a823224b6327c105c44e6c610ba086894d8c7fd43f9931b185fa87f32436308f506664fac615ea1e409758c30a4105136b18f7c87cd415f13ab18f8c856e255631ea30b5182d0c3e8623309658c20041a96174b0f3982dcc2ce60a0b0ac08254417a137318b0589cc6652208dc9d98c79cc2fd60d5b1c1848cc619ba08530fe18208c4a630a3d06698206c62630b730bad484c62d66175c9f18c5e2414d216690464498c62d16098b0ac5879cc16e608f3064d8206c11b63831866e8214c3d4616a305a187d0c6fa30a3d0be18334a77a30ba90bce4af462f3a175c99e8c5a6c16e6174a9ee8c79cc1a960d389ae8c25a4126d25d18be8824da73a317211b404a74619ba08ab0b55893443ce61773040c85fac3d360a3d0fe185a8a79a308950bf4858d449a308ab0555879cc16e617eb0ba58f5442c71375197c885a6a4ea316350ab9832aa56a30bf5067f4cd463ce608aa91a8cb48411553d51866e85c0c6fc135518aea856e43d720a450bec4c5462ae6156a90a8c7bac13d61e730ab9859ac2ad6178d04a64c946184215809128c23243ca215809628cbd842fd534518bae8767411d9385185488593250a315d505ca832a240a315eb0ec98be4616e6165a9bc8c788c3cba3691059682d3414da096d0eb6821a43cca170504e84a64611863e810b4882a6c5d233ca10fbc4da46139a1ecd04344ea46492215d49548c7a6c652317730ef548a462cb63c9185b9857aa592316390b10834e249231f950b7c4e2463bb608469448c7ec43f8130918b398560241231d890b50856ec3bb61f3a9388c316457813b119e908316a562315bb0fdd8776c3c760a6706338fe824a230801066e8596414b20a3d0ac08b84614363611847987dca4c230801066e856042ce61f730f39823cc19e60d4b050d85d84147a0819069c4ff863b6217b11f804df8619060a3c93f0c2e2477c31fb10f204af866dc20aa299f0c7e243b120b890b78856c4105125e18f78820a273c309391170858e263c315a51e108764a7dc30c9b040c8f4826dc31e73064d49b863be20a1d0ec44ab8617420a610ac048b862e8215809e70c230c45423e809a70c20ec2c0d24e1856e8788c2d7a1f830b138776c194d2f618f3987baa6ec30a99064c8ed862d7a16d90f204cd862ec6352091b0c5aac3d4617730f4d4d58619ba1e690bf6858d411560aab0b55879cc16e617730bf58596c3d360a3d0ec98b18619fa16a29a30c576c3fb61ddb041d8219c3cce3fa198d085e4a5f4331a10fc94de862f1a1e4c93d0c2a642d793ba1866e8572c2fd60a3d0fbe823f4120935a18bce87d724b431e9b0b1a85dcc2d5531a18aea8314c14e60c7305e94da864e0209269350c5e74147a2ca106754ca8614e21fc09150ce8842ef13ca18ab987b2a594315730ff54d28619320a991b904e28618ba08689450c204c147930a1860082b743e3208991b90c79044e4316bd1d90c58ec3c760b269990c239416c635209e90c28f45a431e730bf54d486172625218ae28296c5243157305154c4862ce61e7306794f8862df609b89710c776c2df536218ebc87a8c74431ecb1510c55cc153532218f51888863b7a0b929e10c58ac58431e73062d4d08616c60a3c9210c7e242baa087b0683820a42daa0c8497e0c57c43b1137c18b1389f063bb615ba9de0c5f6c160d2bc18fe18cf062d460905064d879cc2b9535c18eed821ea4b831d891ce0c2bc4105129c19760826e263831ddb0b138bb027d8316d90b5e4bb0615ba0b830ac185af275830cdd051e833f43b261e9304728238a698338c10b5149306193616a29c60c3374191a088d0eba82bf414792f418fac826e26e831ddb0aed49d0619ba0d030f81828f266830b3b0fe048d062f120853068e85d726a831d8905c487bc41762082898a0c5e2419ba08530b5187a8c58820bbd051e85f0c2eba0d1d0bce4b10619ba1f0d057e877d270831789042987d4c11a608c89fc0c5e2410fe0cdf046449e0615ba157d0acc4ae062baa09650ef282f943e3e1daf0b4185fa41a712981856e8760c130616bc9f40c58b411861ea29b40c78b43d061f0c9d40c5e242e2e0857046448a0615ba15bb0edd8776c2fb61627059d85af42bea1fc09f80c790410521fdb1380c20ec14f53b0185b98262a56030add0692858943cfa17450b5e85a1c14760d269480c2b742bb60c3b0b1d8776c14761e3b0f4385a1c164e17450b5e879f43c493401840085e242ce6168b0ac0822fc1191) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadd043d829ec3cf61ddb041d878ec10ce092704b38ea52572b3595056e4ce5610e60bd291cac595416093d958aea859142dad35958b7d877ec3bb61e3b0b138591c2d7a16f50ac64da562b723a19047c4ea562d7a2a9598d08c052652b3565066948a563bb61dc69e4ac20342d792c958bc887f0410da0acc9c4ac2b742d7a2fa51c0a8589a7e2b08830581828f26e2b3d5117088ab62762b22390ac64ac567a2a0c52998ac5dcc2c161dd09e8ac589c124e1ddb041d8219c3cce31a105e98284c2f252e15856e821ec14f621e50eed820ec2df609270adc826e411323ec09c0ac776c3eb23e20980ac584c2f252015854e834ca7fcb22910fae4bf963b121e6513f2c97942b753be5844c856e257cb1eeb0bae4cf963d3617731ef2c77ac2eb92de586098264a6bcb22210661497963bb615869cf2c5d64197129e5841182d541a0921e58600821ec14f61ddb041d85bec3fb620249972c29a42cd21e691a00879cc19e61fab05b085c3261cb0d5b0669483967c621f5c9fb2c32cc3eb92f6586a18e9926ecb085305c2828d43eba0cb311b2c308c19a6171b1ab2c55cc16b5256586a28271272cb0c9b0f4d879cc2ee6168b0ef58d9967c6208dc9332cdf1410f53a65844187a8a54cb0a351f188b1942d453c658f3987c2a58cb36e10b454d1965ec21f5c9232c34242e120a210ac04c1963ce608cb0ae58ce925f4b0add185085af42b722e210b134ce963b72090491d2c214c119615cb06ad876e419a6082304824c6962f1a1e730b354fa9619ba1eeb04f5879cc2ae617eb0ab5828f41a86094c9652c56e4137208d918504e2964e821f030bf5879cc1356096b0f758293411ba09ed0bba4cc9617b61f6d0bed82f1a5a4b315104f54d4962bb61fdb0b1d8776c10761e3b04338799c164e32249312c9d042fda2a2597ac85faa644b0add06298d18463421613050987e4c2d7a0ce305e94809675621e409fe2c79042d3216bc9be2c776c10cd27c58aea829142c8a156e99e2cd714106d23c58aea82f943dca1f0e9ae2c5f843ead25c5936285602738b08530f75877ac3ce6177306ad87a6c788926c58b2687d042fa12ac5866e828f43fd60c930ab98276c3d6524c58bea87754174928c5840085f441252160905a0823826e8b0ae1050083382768b15d50bac823541372384505424b51610020cdd05818220c147a17eb050d879cc11e6080b0fb98774417a20d411122c76842b013c4585518b1162e860cd29a22c202c17a124458f4a875e2708b2e2106834a1163f1215d505b482ca417112f858aea8b3247fb20b11190282594156a09350b9a8e6145672178e9cc2c30042baa0be504f2877943fca166f0f2f8267c2d0635d1047a878744c0a1ddb0aed833ec1a0e3d050ec0830343d1a0c470bed823ec140e32b90ecc833e27a0b0c010f2082f642f220a850f778587c112a16550fcc8a7442c6926058f118211c194e22989902cace4580a178e9e02cf6e42fa12c05860087e242baa0a1d1e7c87bbc2f221f9112fc835a41052087b053d8776c107608470fed8a7e43c8125f99a7c8c7e453f30c0d167c4c7e618021f890f208576c3fb61ddb041d856ec14f622f992f08762279f308791dbc4b3e611ea1e8c9a7cc30043f12084705238776c147615db043d85eec4b821e409dbcc7e242baa297910dc834a41ad2085104148d7042d752979860087e242baa0af50ee082e4458f20d690414821ec3bb60847143c4b1e6171217bb051d8291c50f32b510f464c1e655b220798b39875cc3ee61e7305b9823cc1936175b050d8e0c27b730c210ee84b6e61002167306ad8560470620c2114ec486e611ea1e1d195c85f6c3b760c47115c87a32657326390fc448ae618021f890ec482e2419420b290f20821442bb61ddb0b5d4bce6171a0b89139cc291c76730a3b0bdd4ace63cd239391e9c48ce67db21f5c9e9ccbfc43bd617730b058974272730937149cca3642ce621398f3987bac5fe12e3984238dd043c8126398f5d85d1c10a21f290fa6488e6181a1e409e1cc7bac3bd61e730bb985fac1ab61e9b1074480e655c208009feccd7446632379913ac49f667602081a9decc20041042158106a08d4a43ba12dd98fe18208c147a094306694a7663ba2099b04798782a7db31789042985a2c1ab626f104644ab66100215a104308560279b30ccd05c685d1c49b317db06234e36673821e40946cc20043f4209a10ac04fd662ce62f598f398dd663dd608dc93acc200411ea0ccd05a385d1c3bb617db0aed821ec3b760c47192c85e3c5fe209370f7587e8413421e7318484c9663f1215d50f0e87a3450b2245986b482da41051285986008762417120ca11df04be66156616349bccc57543c460ab50b9a823d4199a1747046385f6c3c760c4705538241c2df209370f778f2642f1e0be50ff28787445331f8305c64f26610021fa104d0856042ce61d730fb9879cc16e608f3064d85d6c143620e8958cc32cc19a5331999f4886c2463308c9045885c225a3315f10606823b24a3317db0edd4e4663fa6173306694c466100215ed0b8482c24196215710ac04e866140e2a198bed87bea64331d8d180c87f3278331f2d05564b0663dd61e730bf58f5446111281985b98222a603338910663480663dd61deb17f4c79cc2ee617eb06ad87a6c706133e985a385d1c118e1ddb0bed878ec2bb6087b06838331c3b760907049b8b5a43dde2571167482f442ca23d689674c202c3c161e7304798356c133620e993a08e0c27ed30af5064c831c43f8127698600856e413720c9911b4c33643c813d6998d8833fa5ad3264905f48aaa42f1e3da90b3782b942f1215d519e48f5441a722b0906a585d2c17a217d10f3982dcc2ca222890b4582aac11921e290b88858d459620a550b0f831143d093da9860087e242baa16450f8c82f942df23a910f20822d410520af10f0e8762255530c010fc4857544f92166f0b2285c643e3216f91d488267c3c821f15041487d9410420aa91c94879cc10160bd11a94c594453620cfe9c94c20042f12) (ReplayFast.packedGroup 6 0x237d1ffe8577458323fbd0b4d82dcc2e96165b069c821f42eba1f3304c94a00e3ef60c070ecc827e27ffb08010bc48337410a632dd12f6823a419d216e90f80879cc1a721df3058585a2c2f16162b05a585d2c2ae60b73068d8282c1556169b0b1a87a8c2d460cc30b99832cc104609790b4a856942fa208c90ba8823c42f51237d840085e2419ba0d0104ee8f7b47f7a0a9b0b4d87a6c1336157305b985dcc11e615f30ba585aac3c160d390b1a85f5c2fa21e29053c856427f7b085317dec5a8c6f7b0cb30bae49ef6100208531fae8d0f4547a0b730eb985d2c1036085b0b2d834e412721f69189e834042fae2f3d0f5185a8c18661635045585aac3ce61773058d8582c18460a0505e84bcf615361e9b04cd855cc2ee608f30af985aac3c1616350be887a54132a1590989ec200419ba0a3d0b0c821f42b020a5916f24a8f610a60aab0b4d858d418661ea29a1ec337410a63cdd17ee8233c185e15dd146e4bf7619ba2c1911a08cb744bba1e7306a58326c1a7217bd0f514977619ba08530bf58356c19a637d51dc682aac2f7a0b730ba5834e265bb0cdd1e90897b279bb0cdd042982d7c117e09dd146ec334c4bda20dd8f398356a7ebb0853112e8ee7416be08bf1d2e8334c1ab60b5b0f39855cc10160d4b064d85c6c127216a306118281417a217d69d2ec5d0c3d463635181a4897610020cdd0429823a4119e0c2f069c8352c2e961e7305b98356c2d363f1c9dcec337458322341114e828f41a861ea3064d82a6c2d361e730ab982dcc2cd6156b0ba585e341a720c7d052648a7610a617eb040d879cc16e608ab064d85d6c6faa3f1d962287a8a5e3b08010bc48264c6c1a0c5b052d8596c3cb61e730ab982dcc2ee616730b45859ac1636156b068d82aac2d361f4b1c2085e342d460d39049c8308c180a08590b1a856042cf21e2904e08593419853bed84008342c145629ac91f6c2ea42eb93ded84f5877ac779a282c92f6c352c1156091b064d834e42c6a1ea30b3c8330a4ddb0c010fc482e243b121fb105d887bc42be23f009276c30043f121627049382c9c3bb6083b0f1d856ec14f6163b05c4876243de215f11736820a24adb08f5192c4e5b615e20cd104344c5b6184616a290b6c30047fc21f889736c56c43c81366d8523876324cdb0b4505324e9b62f1236ad1c568582c7d5a16349636c34842b01346d847585bac3ce6177306a58326c113635ac97d6c7bac2bd61deb0f3982dcc2ee60b1b0ba587a6c6b5b09390b5183014184529ad8ae2877142d8216b09f56c5dcc17523de49b56c20042f1233f505e8876a43ca2175d0ac087bac495b1e730b394e2b62f1216ab0f5585dcc11e6160b05f582f44765b1da90bae4acb62d2a16349996c5e846ea9232d8f398f4b611d6179c9696c55cc19d6179c9296c2d042b01392d840085d041231312d8ae2877142d8209189716c2004127217410b1c4e8b610021581058c8ab32445b15a50ed2829643ee1342d8b8c8e792485b0cab0b558a0b62ae61773068d87a6c19861ea29be6c5fb47fca15929de6c57ac3bd60beb05b985dcc11e6174b0f4d87aac1a721ea30b3c858d27d9b1ddb0bfd4bb362f720a849b66c2c842b0126cd8b5087902759b1f710ed24ab36592208009966c79cc2d1522cd8af887902799b0a9313a0828cc2fd61e73066d4a3367e2a0cdc9866c3424419b08dd1fa6cf24411152f4d8bf685b941a121f0b0445879cc16e617eb0b4d8f1326a9b09090b8482d9419e1294d8f9882712629b0c130ac9485362f12085304198798c12c6163504d888932649b0b651626489363d520d089e26c9d043d452c4d840085e2419ba0ce90b748233c185e08c90f2a875c41349278d8f398d002771b37d51ea888d82671b0c010aea82b74148a15b904dc823643eb23fc498c6c7bd43c81218d8fc4821ec19f615870ee3820a43fe21e650b7682034181a1dd89a46c21ec1051248d84a085602711b1d710ed24a236138609f89846c221c2b0e0b4506324bc3618020be104f087902761b0c010add85eec42aa1ddb051d85bd42bb615fb0523856342b720c0d0b4c879026c1b1683057287a8c6ea209929906c576c3fb63c0d8eed820ec2b760a7b1dfa89b82501b0c01056e87bd42dea1e410b5e82c4c71a93bf58fc4891642ba933f5844885f4247eb15d5056e8f3d41ad21ef1133a876242dc60ae30add87eec562a1ddb0f1d85af414ce0c67154a4f3d63f1215d5056e8cdd42dc60ae3122a8ac54105216bd05b482ec42c262b1105c44cdd63f1215d5133a876d416d237b492bac359472eb08950b1a4a5d62fb60c7a98bac77b415063e75846e8aa443d4536758fcc88e524ceb3bb517e08b1d254eb08990b5e4c9d614b208590faa4f1d6152a1634963ac30046a4a3bb513f04e1d66c6a094c943acbd04594930758b4882de240eb0be50b41876ba5f6b1e550b1a4ded63f26266504144eed62b761fbb0eed878ec14ce0c6717d04d6d655b20bd092dac57545c2a2ab505d882da4171217bb10aa828ec113226d4955ac7e242baa30b50414857c43eb20c0d0468835a4412130b58fc4857545c2a2ca50414857ec1ad21ef11e2a4ccd62f621e99069282e246a6b251904c3494d63dce17e10ff34a4d62e6e17e10f5b484d62c8e1e3b0efd4b8d62fc20ad69b1acc544153526358bd887902746b0853064d82a6c3ce6157306ad82b6c14660cd29c1acb4844e812835840685632606b0801066e87ed418ea0a4c9beac5e2410a60c15050a858d267ab0801052682b0412992dd58f4a858d26bab1f63054a8771273ab0add0b1387c9c2d7a080d0f014bb562c8a15b69b6acd3543df526d58afd856e275ab15d505228d15265ab0c010af085b843c812cd58b8c82ae269ab17db04c3493564f8226e09c6ac7b6413e22fe4986ac20041a7216390b108dd562cc2158093aac20041a7209390f2c859642b020c19068f4d55618021f890b18878c42b121f3690aac2b742b7617bb0eed828ec2c4e15fb0b5e8236413713c55851d85eec3b1134558bac826e248ab))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x969041b4da6e7fd63a1b04a18946c7ad5329b840085e2419ba1d8b06a5822ac3dd616391566858d42eba16fd0ac082ea4147a0b4106a08206c12520b731a8dc262c1191251b866e859cc3ee61e7304798352c143616390b7e828f2743708531775879cc60360cd30bad82dcc3ae63d6a9c0dc264c194a0bc4980dc214c40370cb315f24ffae19ba08530bde8b7ac1986091b0f3985fac1ab637d096f5c214c3fa60cdd1a75828f419fa36eb0f398bbae2ce63d6a9b75c316c132526eb860087e242bb6087b05bd8790472da08289a75c286c11e61f731eb54a3ae10260993062d8596c3ce60b73047589d2a76d70c9b0f39859cc45a63d6b956c820da5ad71e3f06b085f5a4ad70801066e8214c57561fb5043a82d7c13ba1e3f1b4087eac10d60c6b0f39855cc16e6168b04758346c2bd6169b1f1887a8c198627ab85298aa2c54792bab866e8214c58323093199587a8c2d4634ab0b6e8ed2c2dfa1e73049c85a2c11d60b4b0ab98346c198609531f188bf2a69570cdd18a58d02c2f7a0d3906a5879cc2d1632cb0534859a43bda3f809995c326c2d361e9b0f3982dcc2ee616730b4585d2c18d616ab069c824e458560a690b348fe04461621cb1cc14b0ae6faa201314158af2c106d282b8400833742bfa1e591a654bf2e19ba1ea30b518a32c41152bcb866e8c52c681621cb0f518cb2c2f7a3e31069c8f84c2d1521cb864d85a6c3ce60b730b3985d2c18d6220a9965c214c3d4616a31bde8944a69971581041b827046d0128cb8be185bf42eba09390ba582dcc4e973a73151e4ed2e19ba0d4b064d88d2e127216fd0b514b52e19ba3e31153285a2c2dfa2f1298a5c214c14a60953182587a8c1936169b0f3982dcc2ce617eb0bcd85d2c2cb60d39189e824e260970cdd04298250c18660a3d0bf587fac10360a1b0f39855cc16e608f30ec58352c11561f2b04c587dcc1a7209391f188ea2e642616349545ce9cc2eb9328b866e8214c3d4616a3104585b744a26175305598c40a4117085312168d02c198637d50be18246c661720dd066948c2e10020cdd064d85a6c3ce60b730b3985a2c2e960c6b1fc08c354127215fd0f2c8cb4c6d01220b986a8ffcc12712c0b845f8afca68170cdd051e8e60c2fd61ea30f398fc4a7fe70801066e8586418fa39d10ac04afce47e631f311a048fce12d216369ef9c5e2410a621f3068e822fc1aba31f39c49858da43e70cdd18e98cdcc16be09dd19798abce12d217d69979ce5cc11ba3cf384f58a0b43bd534f3846e8e59413d61ea30ab98346c19853f7391fa8a604124e24ed041d829ec77e9337384298c1cc14a6095315398e5ca4ae739650f514e5ce10a608dd1cb2857ac3d460b730fe98596c17253a739de885e2254e70a691f1885a2c3d161e730ab987bac19d628738bce8357260e708531de9896cc54ca3e310b458562c3ce608f30f758236c19a60cb306ae496ce5eb208530ef982c2c2d16178b0b2585f2c2c5617eb06ad8334c10021789066e8214c11ba396504f5857ac17d62c191c4987a8c2d46157305b9823cc1966173305598208c2f860a2b059585bcc2e961eab051e858d42f7a1dbd1566858e42ec2175105ac82d0440660849064a82514445920338bc4823242b2a17a9045282f1277a71789042983054142a29d316e9c58d46ba71eab047982fac11b929d384b48775a63a734d319a98237412d21dd714a949b4e191a088d0b908cb4e138215809169cccb410013cd392d085a8a59a72f91151e4d34e10020cdd0fda821d416be0b0d1fa9c7eac18d61e7305b985a2c2bd6366499a9cb0642cc223929ea9c337412360c9b062d8d7943d452953866e8f8c454ca168b04c5879cc16e60d4b04d587eac19361d73040d8c3543d4617bd051e85bf415fa2e2d17c9c7dd4161937938429832cc3e6616a31ba88764a472708010f758b0643ce6269292c9c57543b2a1de50f4c858924327096905ab4fa4e3b5208c89749c9bb44e721e8c9349c5e8461213a938f7182df2552715d5056e8314c7a26158506228590c2f7138938f758ec4c5831309384058b48456113f13848d8330a5e271e7306a5824e24e270bf50f464ec4e3ce61673156c4cc4e1a5a0b8c9189c776c180d3d13867d8341c17b209849289c33742f7a0943069c897747c271e7306a54b84e3d6209289b09c33744a6208529d09c2c247e9a1f5c9909c20042f12175d05d48232464ea15810b608330412512013840085f4417a20cc1163649f8e3b1233e104f88790267c71789066e8214c48c60a150eea8bd8c69c6169b0f4d8e60c16e617730ba5877ac1a7223410bde821f442623a349a71c5e2410a616a305598beb468da234112b14bd8e100217890429822fc110239630b5182acc5f5a346d12b1cef442eb939638bc48326c2d36099b0f3982dcc11e61df30ba58782c127217d705e8856a4100a1f509231c200419ba085313de82d4c2ea60b3305298c40c189a34a31f408230c19360a9b0b4d87a6c3ce6157305b985dcc2ad6174b0b55834e42c6a08e9053c8d1c43f6a0c750f264d28e10020cdd182185ed43f6a0875061e82a5c3ebe0cbf0f5f856fc1a02088104ee85dbc58860d39049c82fa47b860c9b054d85a6c3d36099b0f39855cc16e6177304798592c1896165b0b558782c16321635064a85b14680217d705e88354416b21fe304c94f70e3f1215d504298314c3d4616a30f2185ccc196608230bf78311447060b7305258252c12560c6b058c82d646d021e3f0ef08e9242fae15db0fed8776c107616bb0add8301c14f61e671dfa82f4c10aa09f90588831442fa20b290b05826242ee609710b5587694118a16349621c214c2e960b730af585a6c5f79304384298ca0c730616a306598f60c1a72174b05b988e0e2bd6175c9ec1c200419ba08e9160c85d7273070801066e8326c2d361e7305b985fac2e960a3d0474834e265071789066e8350c3d460c9b054d85a6c3d361e730ab982dcc2ee6166b0595855ac2e9616ab0bc6834e42c6a0c7d050c879343c5215949881c337410a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb10f4e832a25a5f08010bc4859cc2d162ad91849884be2fa22fcf05e84b8be7aa217eb040d8286c3ce60b7304798202c13161f73066b8e0be100217891b8a8d6d42fa22fcf99fa82a4444a127cf8626820742d0636ce99e7cecb42f1123cf9d248c4ea7b9f2f850696833fa6b9f17d112e7c5fac3ce6080a94e7c33743c7e3f811f67c9f6414792ecf8f6185be26d9f08010fc4833747be62c0b1dcd8243411ea3c5b123b82ddc139e1ebf04408277417ba17d704b48b23c3d423a490aed82f6c3fb61ddb0bed820ec12f6177b053d8efd4609e17d105e882c442ca23e0f0414857543de2173f19f182174126a08689827c214c10160c0b05058582c3c161e730ab982dcc2ee608f30b258346c2e96165b0b558266c12721ea30b518330c18661fd30b1a8301416b216a504c94b23e4c1e3b0f1dfa821ec14f61ddb041d834ec108e1fdb04938843a761f24ed1376856ec3b7617bb0eed85f6c147615db059d8291c421f313b0b9f4f83e2baa1f9505d88a5da4c1f15d5055a85ad4126a173504f2877942f3e1f1f1a7b8790c72ee17910fc889bdc2e7d37f7860087e2418a615db043d82dec14ce1e41041482f4c2be208d11c504c7de10a60cd306618356c3ce6091a937bc7e241a5a0bf50f468211c3bb6087b179b4d3de10a61ea3064d87a6c3ce6177306ad85aac7aee0a5304aa858d467ca0c951f6c4f5de10a60cd3054a8258c7469397790bb85cfa52ef169d06544c5de3afa1de290bbc34b417ea1e8d04238311c3bb617db043d82dec2ff60a070ba389cda48ef39370634825a47c62168b0f398352c3dd60c9b0f518790c568e1ea10bab8335c3f1215d5049b828dc1a5a273b055a824d42e6a0bf50f468211c188e1ddb0bed821ec16f617fb050385d1c4e6e17910fc88bcde4dd63737842e820a24e6f1f890b7c85b343f72169d0414821743de225378b68821a2726f0c010fc48214c512e0c410b18878c41a6217f70bc0857247dae1ea1160c8c24c2eae23d70f5185a8c2eba0cb312898822c60963b4b0f39823ac5f9523d7864d85a6c3ce60b730b3985d2c53af0d391009824e243af16c30b5e4fb5e15ba0c531dcb856242b761dbb0bdd8776c2fb60a3b04dd833ec2ff60d070ee38589c14ce0a070ae38291c2d4e0a6d0b3682a7417a62857069683534169a1ed10bab8e24c2eba1d9d0476833b4101a17b30ed98344c17b216bd1549875f470af1fb913244a15e15ba1e230f4682e343ffa29810f3e87e0a772f15d5056e82ad42d6a17350ff2877943d121dbb0bdd85f6c14760a070ae382e9c148e0a6d0b3682a743bc61e7d0ebe85b0c171a0b4d04fc4a25e6a8e1e730679827cc1016090b0ec58352c185608ab0f758246c19360c5b0f5185a8c3c860bc315a387a847f8e2417156c825cc3ae6157305b9833ac1316175b1acd4905e10020cdd049b89d9c53360cc30bad87af42f7a1dbd05b9858e4559a1d730ac082504168230e71d9d8af9418020add0ece8264c49da26ed05f185af42b76080d0eed8576c3b8e1e410af885bb261cf15d504f2877942bae381b04eb49d9e180217890fc48575410a617d304a1830cc3fa6175d0b1a8767414aa0ba91b5382ad42d6a1eb50b9a827943bca15d704eb8264c17c616a50f928b8b42c721dc50bb082fa4166216b10410830a4434e1ddb0add8301c3d1209f90f7885e447e0121a786298299c2ece33949b53c200418021789066e8a09c147a081b050d82dcc11e6098b0fb98232465360be90ba0826442ec20929041082cc45c4e0b890add876ec3bb617db0aed82cec3c8217910fe04b89e180215d5045a826d477ea087b053d8776c10760c070fed8b0ea704f17910f204a09e19ba0cfd04c94809e6b823bf49fe3c300415ba1ee904f4857a419ae17890aea8337455b215a104b9875cc3ee6157305b9823cc17e6175b050d8a66c547a09430bae8295417520a3d0fe18353c3ea20c450542877441a0e0b110eed8301c15f12b47866e8ed2c1a72314b0bde8d02a6a8f0801060085e242baa0add0b3985a2c11d617eb06ad89a1c3dd209e90af48335c71262ad918498d6d42fa21651058885d743b5208c9061485c442b020d2104a8824e41a9e174b06228908416e61ddb0b4d8301c3d461e43057c49a1e10a62c7b160c8c24c63f6093713bd8fdec74920bdb0fed85f6c10761d870f338d01c19a6328b054d85a6c3d36157305b985dcc3b36174b0b2d85aac1a7233e5066e8214c3e6616b319f18264c2c6a16dd0b628238a680f15d5066e8314c2fa6314b05e985b745f96169b05b985d2c127217990b2c831642bae1ed7046a877c41a261e6498fdc20042f1208531ada85f442eba1da9046485c443c5215810690824e42e960b730555858d42d663a729fbdc24dc4ef63b3b179d49dee2baa0cdd0429827943bca15d704eb8a9ec147a314b050c82d8c19a60d390ff187d2c132617730f2d4a9ee19ba16dd17e58cf444ea92c7b842987a8455b2243b05298575419ba0853049b8ecec6d761ea30b5187f4c12860a37051e833f44376373b04f28a3ac2bad21bb8bae857ac16e6225a9b5dc5a6c16e6165b0aea833745e7609e50ef28575c13ae0a9504b18e8d41326094314504bcee146e373b869689cee17ea2e929d9dcefd410f60a7b0eed820ec1a7608470fed8249c146e313b860082b741a5a1e8d05c685fd43fea16bd0f20855f42f222890961dc79042f2209f8921dc575415ba085306298334c16660937166d876d4116a3bf5043d829ec3cf61ddb041d878ec108e0d6704938259c17a61ec3054e834cc3dc616bd196dc20343d1a3cdb8696828da59b715d504298e56c2d461e9b0bb985aac67ca3ed90b59828dc2c6a0bf50696832545d261de504eb4d56e17ea255b869687a3272b70cdd042985f0c2e660cb3051e88e0c16e633e50f51876f444b7165b04c94f16e10a60b5f04a985d4c53a637d50455890b43ce625dd1bcdc59cc55b21dd69dcdc95ac5ad63b6b0f5185a8c3bda219a9acdc214c7c6227ab14cdc214c60360cd290cdc337c6d36) (ReplayFast.packedGroup 6 0x5d20a6d0c5a8c2eba55a18429832cc2f3945a18b39825cc3ae61e730ab982dcc19360ceb04c585d6c6b3616a2b750c5f44c1420a290f149ac8457a146a1847a828dc1a5a7180b550c28b42c5a0a373540830dac5431789042992f042e115ca1840082c242e1209211c1f552865e1a0ad6b250d8284161228190505562865c6a68a199e28243a91433a490fab5c286f48216833f9058286125a0bd0a050c24b4106d7f21aee09ef04125a0a830f4b878fc2b9e1f770bf69f482b6431e7315f25ac8610021e090b1a8248412aa0cf0a190cd38413f17d21bc909748611ba1eeb0ef5879cc2ee616730b059a882f243373105e885f44c2421eeb12569b882c24317890fae876a4b0423f80b710c20042f121eeb0af5879cc16e6168b044594882d4430bd10be888334617d52219fc0988862d521e511c1f82422b843085306698308c5dfe39c50ac85908610461f50a210c57ac11b97821969687faab0432f590b455a0862f121eeb0af5877ac3ce60b730bb982c2c1116160b0be8828a46a9967c1921f87d728f830d5106115ef061a6e08d729e0820da9783162925a082d72a7831e2d05f685f5cfb832a25146657706a38217af0f37826bc18de1fe70f5b8313c3b5e1e2d044194d0415ad51c1a0e082a0c2cfd41c1af6082a0c67895ec1840085e24125a6ac1064082a0410221e971ae78a332d58372c1054187ddae58362c12960c2a0c2b9d62c1ba6090b06117e087f11a08b14451994cc1844194d02e9830a830f1f9ba044e821f03068185a4c2fd61feb0f39855cc101608ab0f75833ac17a217d119e785e2410a629cf0f1485d74968316350b5985e72a683178916a28a3342fd61feb040d895c43ce6157305b98202c3dd6091b064d833ac131617d11d9685e2410a608c9054885d74767e179d3320c2a8c14a60cc2bd20c29a42cd21e6904b49c10411ae0d37047382d5c8882081b05b98262c2c6e1dd71f1851106d08233c50beb8a332d08317af0ed78a332e0830c830b8187a0c2cfe1e970ae787ddc539d4f81abc082a0c3cfd578184869ee04b702084ebdc0c5a0cfe015b818bc482cdc2fda2741228085fac10360a1b0f3982dcc11e6080b0f858262c3ee60bd10be88c2fc7d25498186969aa02e3030bf50b4654606403208dcb0c0c57543b2a17190f1257a063be23d88b740ca8944e814e818fc28c4faed031763055882e4c2e12095b047982a2ad5030bf5047a85a32e50317cd2940c76742eb962818ba28964a85030d2d05fa87632b9030c010fc4857542c220911040b8785c182e16450b8c876546d29708184cb85f84102d608184db85f8411ed7f0184b785f843cfd6f018ec482e243de215f110b659c0614ce1e6704b38776c10761e3b0add87f6c3cf64301860087e243b120b890bd8876c471b1550199e28b8d42f5d45018bf58206c3ce60b730f758262c41c95101866e826f42b7a1d78bf00c577c73be1edeb700c7ec4176234f8bb00c7d0c146556018b4a832442af14601840085e2419ba16810f40820c418620a3d06848f1942fd55c018f34825a46b8a1e8eba00c31ec2cf617db051d82c1c100e2eccb400c5bc442d948018bfd8341c5d9950018aea8314c3b6a0b351dfa831ec3cf617db0f1d87d9c12ce33949effc56ec2f761ddb051d8576c2bf6276898ffc598c147921ff841182d543d652eff8fa1891126dff0cdd042987a8c2d4609430fe982374147a15eb067e82dcc70fd28ff94bf8e59410a61ea30b518350c7b3e17c306698356c2eb61e7305b98566c18b6081b1d604a5fe2e86257298bfc20743d1d217f850e87d5a7cff0cdd042985fac1ab608dd1c188334c2bd63cf30b9982dcc3b7a387f8b2d87a4a50ff231306834c1fe2c3a0c1d0f474fefe11ba39650f75827ac2bd61ea30b51879cc2ae60b730eb585fac1ab615ab0fb5831ac3e5a0801066e8214c71823d3f051e85f0c19a617430fe9832b42d5a1ec105ba4c2fe100217890b88828a42b02092104844ecfe2f1208530659876a42f393d3f866e82ef43b7a0cac929fc3234177a1ea2949fc2bf41119313f960c82372427f085306ad88e9416aa0cd2931fc5c642c493a3f8f3985a2c1191323f8536823d415ed3c3f8bc482a446d5a08c8921fc76a417a1383f846085602507f0a3b1b364c0fe2f123119118c4ff7e3dd615eb0ef5879cc16e617730bf5831ac3d3634c096efc77ac467135df8eed87a1a4bbf178d1a374e77e11ea331294efc20042f122571126f8e0c41ab6175b046d879cc16e608f30405875cc2b163270926fc20042f120c9b04cd879cc11e616730b45883c24ebf1789064d87a6c13361e730bb9823cc2d1616ab0f05858d42fa21e550648823225cbf0801064d8c67c3ce60c610ed08c24244bf0cdd0b5182bf4111a245f86358e17e792208dc942fc31844489305f939887a6a40bf08530f5185a8c5eca17431ecf85f0c19a620dd1bac4f67e19ba0853051e8d84c2fd60cb31a324c67e10021789064d8266c3ce608f30b3985a2c3c16212e914fc2b742fc235550add876ec2f761ddb0bed828ec2c4e15c70afd8291c2cda15b904dc856343afa16030b5e4d47e3fb227ce928fc314413f1391f857282394136e1fb70bf085c646aaa261f9a9a85892743f0bc106284a87e18020add0f74827a42bd216b705678273c2f9e162f069782e0459de3def1ea88206c16e62e2f04c58f8c27bdf0cdd042989dbc7c622a650b458262c2b161e7305b9823cc1936081b046d87a8c45df0d430ba18df4259df15d5045a826d416d23bf5043d8776c2d760c070628823e24edf0cdd04298f6bc16220cd71697879cc10160c9b0be887a8c2d462ad906a185d0c3ae61f7305b9823cc2eb60a1b1be84f1be559a15809637ce1d43d45346f866e8214c675e0d430ba1828f419a617c30b5182a6c2ae6156b0b264cebe3d4636350f264f6be735e0c9b0f398b4bc19ad39af8fc48575418a61ea30b518790c1a86174305e188cc44c920d4f06038781c188a1ddb051d821ec1a0e0a670ebd82a143c6a16d50f6a820a417a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea3064d82a6c3d361e730ab985dcc2d16172b06ad82e2c2d56175d26c48294c132a3a8aa6c4c337410a60cd30f9985acc2c6a0c9504c9821f411c571898400833742f7a0a3d1da585bf43cb21e730b51856042cd63471054d83304138216c10ab982e2c2ad60d1b3e44c24a4132a43a106615322615d66f50ba44c214c1a963b4b069c9a22419663d82b444c214c60960cd2b844c200419ba08e90674830bc3c720d4b0ba5879cc16e6168b0505857aca6115b098bae9ac262f123ed905d48a8f2a61317893a8482124e1a17d09842987d0c2d2a2f9906695d4262f1208c9046b85e24f2133b2d30505642610020cdd3904823a419d25d910f1c5042612a61753057290822dc131f911f075382610f60a7b0eed820ec2b761fdb1d2485622d413234105728b062e4130ae5189f54826e01208dcb104cefd4b4614209866e8df5411560aab0b55879cc16e617730bf5897742e961e9b11a5828f2e0130cdd27f89ffc2c0131dbb0bed8571affe3225f051e57fc672ca16a2b7f8c23749fe30cdd0af5877ac16e61773063587a6c4a7d6bf1866e8f67c147a16a31b7085faa87e31e73065989302bbe30cdd042987f74107a09a30ad18768c17461f5304698255c3fee0c0f0f97828fc3b7e0bff0fff87b743bba165306a99a3c4a6e17af18b458262c3ce60b730eb98202c1a9629d6a178c9b4c10017cf19d9c89b82b9e30801044585d2c2e120b09069c824e42d8236ccac78dd2448ea168f1857297dc413260c5b0f39859cc55b20d36afb8c34dc5e3a0993062d8596c3ce60b73058d8282c2d3660a123e085a8aa6e315d50f37928c43f1e0be532b885f842cfe1ded2698595c69a621eed27389f9c477ea0a7b041d8249c5d821ded0b3f5f9c63bda167f3738c93b45d814e71b85887e242baa1ded04f6859fc4dda24ed0add876ec2f761ddb0bed828ec2bb6087b0abd857ec148e338d0f0f93ac41a6a1f350b22834dc13de7eb1064d85a6c13361e7305b9823cc2d16165b0f058264c2eca08e504af8567c3be2087122d88e10418520c910414877442ca27a912448516c63f120aa906a8820a43ba20b110b48832a42d3a0b7ebf58cfa0416fe39df057f53ac6180217890adc826e417d217992e988567c11ca0993062d8296c3ce615730b158342c145615c505e2877542c5216b10ad28250446d2095eb858c5754136a3bf5043d829ec5c2a1ddb041d827bc2df61fdb0493856e413720be92e988567c112a08e512908264afa6308e51a90574c618023761056e534c68d221e92ba98c58842b0155318400994c63c421df4a298c30043f122ec10f0e8589c124e0b270eed820ec3c7615bb053d858ec77ea08290ec482e2415e23be0ad18c9f8c18016a31942f82002946316e52a6893742a4633b3f0bae588c67eb228d8a118c5e24906208c90b458262c3ce60b73040587c2c3ae658318be897284c14148318bc493f443eba3a130ef585aa42ee6160b305053f462f1209a90ed499282cfa31eeb0af5879cc16e60bab06359cf463bea088ca9e8c79cc2ae61eeb064d833ac9ea21f5ca6e8c20042f1217ed04c98df3418b6165b04ad879cc16e608f30b3985a2c119615cb058d82aac2d360a8b1c2085a8c3d460ba904d4876a418461635058483424168215810b108781418f21db8aa68c5e2410927491069b5e34666a21634ac68c2a743cd968d18b998764a91a30ce50b1c5c3461a96174b0f3982dcc11d615eb37a8c5a6c9b414f51aad085a8aeea3166b0bc655d4615ba09370b5e51d46f2a20b65069b94d42d6a308990f8c8ed82e6a316830b1c54d4611ae08530bf68bfc43dd64e510f398e5942fd60d5b131296642f2a308533e288354c82a14951860087e242c620d31191f505462fda16e5046b823749ca308530f75857ac3bd61e7305b985dcc2fd6165b0f4d89d043b2617330b515f146af221fd9069b8214c2fda16e51cb293644100209010f80823743dd615eb0f3982dcc161616f30445833c43ec20b08abc8c200419ba7e910b7285fb472ca6d910474833a4189e43918b41858e4bb23385f0ba55b64610a64d9197f887bac3ce617eb06ad89d04b32336ff06695a6467c261638a4c8c7face323157306758e9cac3231e7320c8c23acab417e91866e8214c2b461da33b48c5fb42dca15932348ce17c2cb57a91842e82bfab52309b9056c833647f8972919490827aaa5230d5b0bad879cc16e60c2b0fe58959299231dad05765d2462dca5710aa48c300416720cd90692879c43c81689185618805291231f89043d82dec10d20828a048c7e242baa087b0ac3820a419aa1e64ab88c20042f120cdd31d085da411d20ce9057485ba417ce0ab70667824bc165e172f0f80857742fba66110f30828e41a96174b0fa5879cc16e617730585823ac14160aab0af58322cdd416611862793d842fda39650aea8214cdbc208dd0f75827ac2bd61deb05f59a0843ce6157305b985dcc11e61ea1058d8356c3d960adb0b2d8582c3d560cd32b00826542c9e16350b229af843d465be18fe982e4ad7c309032c3052f862df61efb0eed85f6c110e09870ba298602dbc316a305518240c11ba15d5042987bac13d615eb05f59a0843ce6157305b9823cc3d42179b06ad87b2c1456088b0b2d87aac19a6560104ca87f4c2c9e16350ae28564c2c8a0b4f060987a942bca17190eca82c941a1215b905989c3862df61efb0eed85f6c110e09870ba2898fa9ec30853052985fb4f2c208dd3db0c27ac2bd61deb05f5855cc16e61773047982e2c3d960d1b0ecd8596c3d361eab2b009c982f2c317890eea858a411ba30cd0f75879cc1616162b067887f8c2b494e61846e857ac3bd60b730bb98222c2c1617092530c28a42fa172618429858d4156608b305518330c2b260a91049487cc4116208e2a230c281c3f720cf8ac30c575412460c230519857e42c0a165504b1877443e9e0b4f058887b942e321d950adc8da542df63ecd0fdc5ce86192216950bbc58e8652726da0a1d0c5e342c997da1848c87f12bb430bf905dc5b6862fda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98505f182f0c3d6550798bc487d743b520ba90f02828744dc23b0d04a755ee62f12080b0f7599f02f773178924189d2441192168b0f45879cc2ae61f0b0b85833c416114db98bc485fac10361e7305b98202c1156098b3050858d42b5208c8b0dcd7484846141b9840085e24102216570be88973c4e8156b98541878facd73312d040051ae6173a08c8bd5cc5e2410a60c15050a858543c2a0d170b8b829dc119e0b5f041f8254c2ea60b1f0472954e4ee720a830b418337c135e5e990bf08223cb8021dd704229dfa2ee7355e93d9c87f648e734de9316c5ece6135e5e990f50937a419ba5dd904478775c2fc20969066f8df543bda49d8aa9cc240c9bd27239289c82e143f0a1def0bac826baa2736dd92eec8223cfbb209af0bac877bcc8722ec10b138f034124d7a398f3982dcc2ce64a39901c973c2e47315d5256c82cd411aa1def05c29b764bbb2088f3bec990e619be1ded0eeb9596412d237d52c4c822ac15561e7305b9859cc18d66c6921785df66fbb209af17608589c124e0b270eed820ec3c7615bb053d858ececb17dd98fec98b62bbb31e6937f45b7663d4255d92eac96b62abb30cdd066f877b43bae09691bea9276611560aab0b55879cc16e617730bcd831ac2cb61e9b04468764c2d460afd060956b66135e29d3325452b6699b209af0fc298b6653a637d53254822ac3ce6379aa66cda364abd2739926ac831a477ea6fe904475a366bab20cdf0ef69f564111e1dd7196a825a4108a0bdb061d8df542fb60a3b05558761c2d0e0b7305a28596c18ca0be30ec95f5663cd24198aeaccbb0476422f0ca6acd57a4e7325859065c82fa4acb22ec10b1382c9c3bb61e3b0add858ececb2088f0f3485fb48fd176598f0e968c2acb30cdf0eeb877b412d2336119908df5411560cab055585aac3ce6157305b985dcc2fd61d9b0b2d87a6c758216a2ac2cc2b743c4616fb05fd8776c127608870ac38589c611a1ea705a28bb042ffa08650bc187af46ac21df104475ce6615ba1e23043d831ec14f61ddb0bed820ec2df60ca70ec382a1c124e0cb905a28bb042afa0c650bfe85e0a83331dd704229e862bd336ee9240c8337c3c5a43190bcc833642eb21def05c298a64111e1e69340c58a6677ea1dd704b49dc64b1320b1ea64cc300415ba16990be085af46f821688ac4cc77b4150608e51bea822ac15561e7305b9903a42cb60b6305c95dc6618023dff38b485bec3bb615db0f20877b49fd2088f0bd89f862863309b90b7d857ec3bb60a3b0aed85eeca8321dd704b482114bc321ded27f48223c3be208710b445f8663be21688af0cc2c7cf432088f2d1887bb411ca35d31bea5e86617da09610fb28df5411560aab0b55879cc16e617730b398222c2c165830aa0cc31a477ea1dd7044782114d0330bed27f452066bbd2088f0f34937a4abd26fe8bff4c790417e20828b7f4c5fb49fd347e93bf4c5b944e8223511bea51fa619ba16e51bea8d584155616ab05b985dcc2cb61e9b1910577a677ea75e926f4c24b43bad75e9b2f4957a6108a1dd6b2f4d47a42bb61ddb0b7d9c5a4163e29d33974547a683d261e9be78857ea83d32769058f8a74c9ed16ee9860082b7410f60a7b0eed820ec2df61fdb049396a442b7172e9856e93da42bb6163b0eed878ec2df60b271d6a826e43bde1799056c85af43d7a40e90f39822ac11ca37d4a074c33742fd63ba115e0828f29ed30cdd04728df5411560cab0b55879cc2ae617730bf5828ac3d3627410b5182874b46217bb051d857ec2b723ad505f4877bc2b8a1fc31a105c5a615ba15b904dc89da415320ad913905b9a618021f890b78827c410521e4105c88fda2b4d30c010fc485ec411121db10f20820a419b20cd137245b1a6d4621dd6a634c20042baa0a450b228775c3bde1d6f0be8982843e2209510ac0581a62baa0cdd0522859143bde1d6f0fe182d0c147967a9a6d48fefc51fe37590f3985facdb527da90b7287fb462fd7da9be548e5946dfd6da9982f948229b5308530f2988d043dd609eb0af5877ac3ce6157305b985dcc2fd61d9b0b2d87a6c2d4608ad2b545daa62dca1d92ab54c7fb410fe4ff11d605eaa62dca0b92ad54c287462fd6aa984298dbfc7cfe0cd306a185f0cd7e17ca984298237478723d5327288cc2aa9531fd93254c5e2410a659090f76942a43e9208cf2084542a6e1126a0932a495ca415ca2c1918499cd243c6d572985729b4a2ce531ddb068387a12f6531e430b7c56ca62fb60bdab594c9f944dc14b2999f28ecc457c95329866e8b76410a5432999f287a8afa5308090f6c87992da531789160c8c24cf592774904649a4a4a19159298be185a8ad25351290bc49e4243fad5129b414998a4e6920b370673830dc2fda09ed1b6787d5acc5308012ae48ed2c3ce616730b3585e342eba3ed9358485d0c16e62c6f0ba5834e412720cc10f2c85602f0530d3d1ee7875fad0531f890aea8314c122a0d150b8a82f5c47ae17d1305085a8c3d460b110b288354417861e4305f7831142df2287f0f4250f2613321fc0bee4c30047e021f88b6e4c5fb413cd4dc98b1a82b14132555c9866e8c52c773a175505ce8ca0c147a3d831ee885faac3930c010aed8771c3c8215f1057653b261a720939050c830644a2146c98bf68263af593085327248d1c41a721e73040c8326c769616a30f518fa043e8648c8ba64c214c14a62a3d1dce82dcc18b2174b049c523266c260ab3196e54326e69216d6b064c347c10321fe9128857d263c9e08ad1a8f8a87aee93168b0ac5879cc11e60c9b046d85a8ce9121ea2b9a4c5e24f5e260a11d9682322fa9317ed0f07575262baa08b51dfa858946bbe087ab2a4c5e2410920ae53224565262baa0b351dfa831ec14f617db041d8761c150e266cb724c7fd42d414e4986a585d2cac931e7305b985fac1ab6169b1c185a9262fb61d86a524c2b7418a61627053385af412260bd2ae24c20ec3ccd6c49866e8330c147a2d21048d59126583208ad04299322416e61d730ba58206c1736165b069c824e4e312) (ReplayFast.packedGroup 6 0x5a850b7d87d143bb615950bfd8341c10f209790bdc877442ca20c84bcaac5e243baa17553db082322e2ab1f890aea8214c1786173305598208c2b4a16350fe78253c3e9e08d50bac9bba475aa5a850b7d87d143bb60d0724008261410f216d1175885652c8ab0b550482511568f2a6854bc2ac2e14104616a2b42adfe5480aa17890b7298e543b254055b8ca8214aff2b4e950b51821143ec14f95848199e52ef2b08d704b09b252cf2b659535ca51e5611ae096139e856e562f0a2efeb5cac5e242dca1d933eca98e561826511519265f65610a60a530b9985a8c1146178506615965611ae0853042285a8c52fe0cd338cac5ccced5151958f9985e72c32b553105865065610020cdd0fda821d416194e958b7298a52ed2b0bf5051b55a562f1208492c7851a56100217893510982842fa26221046454a56b1e208c8b14acc17c8d227c95a24a96c54d92b1789046b821149062749126e25125610020cdd061e83404110217d7042298256906208dd0f759a0844f196f158fc285a0c2d457715860087634171a0c0d18c65ec56426a0cb8ad8ac337410a608dd0f75879cc2fd60d5b13a09645411460b930ede87f4cca2b0a3d0bf18334af22b084530dc564564e821d92b48ac7f643f0a3d5132545445610924114b08ac7e14c8294115846b82114e9215e158bc4828a412994e158400835043e821e4cb30ac29ec5c2a083b04938bb02d42b3dff38b49bba42df637412180508561aaa6814be0ac5bec3fb6092717608ce32e82b094504d2550563c5a64158f41952a2882b0b4104d85e05613725d310adc5a0561aa20d04a40ac3004641a6f791370580561a821590a00ac20042f120cdd05408204418220a3d12e7877428fcb0cdd045f88d0458a20a3ca5f2c3004f94a1eed0bf6827b419260a933cf28785c2d5e0c9f0b879bba481f179e584299f19491ca4ea52b7282254152a0cd306ad879cc1216084b06159b592adcb178915f2879cc2d1617cb0bf5823241a8a27411df682a5c3b5e56b90547855ccddd23bf51376832ac761a163506aa85fba91cb1789042994594112a0a951f6c879cc1016090b0425830ac12360c9b36b282e74196608c905518262cf98a0cc305b98cfd4b2c96d6584008214c19a636130bad8340416e659658b58824643f96716586a282f12a2cb17893932999943ce617cb1e9683514175227511df6599962f1208ab0b1a82ea4119271910f455c99610a60a530b599e3447db17c658bc48214c10920c9522d291e942d6616350455832ac155616ab0f39855cc16e617730bf582e2c18960a2b0b798582cfb4a2740a3d2c33747a5a1e7306798202c3b16084b061589a84fb4b08010bc483404110228c5051483244fb4145a5a7528af943ce617cb06ad835142eba09eb0ab98312c14560adb3c9253a96b64217eb0f6d89d04152e1daf2b5c82a3cddd23bf513768ec3443fe17eebe52c20042f12622504249489411021f1f064a924943eba1eeb04f5857ac3bd60beb0f39855cc16e617730479877cc161617cb06ad8312c14560adb04458582c3d560d450b1a9e49416aa1f510678982843ba25ec5051483422f24b085306698258cd449492584298dd643ce617cb06ad83514944a0cd3046e8258c13d615730625828ac15b66a25bb0099ae2944b08530b598b74aa44b5c25066e5889619ba6c250f8f97096544a0a3cb612c2004eb8a4bc5228087d744e821eeb0ef582a5c1a0208810ed795ae43ce6177337748d0042c164831305082a3c1aa23bf50bf7987a475a94bc58bc498f14e88a4dc4b1e2c5e24152a3ed90f3995ee49b8b582104645d7161002178934629f31411926ac5054a97b147db20b9d0f398d84c19e678c4af62c20048a021f5d13a0857ac1a02088105b985bcc11c16ac5840083374b28a744506809140414797cc5840085a2c13161e7305b9833cc103627413c62c3404110208e0b462c5e2410a61fa104d09b514119234010f458562c3ce61573047987c2c11561eeb062d85c2c3f3608db0fae9cfe42c6a16b320228334ada8b5945054a97e143b5e27411b0982e748a01594584299d1143eba1eeb04f5877ac17d61e730ab985dcc11e617cb058d8356c18960a2b0f4d87aac1a8a1635260285d541aaa091906698308c3e860aa2ba22c5e2417520b9d0b1a822ac15561e7305b985e6c7db2165b2022c304c12c61592afc2c5e243baa0895054a98e147db209a90f3987c2c10960d09048c83314dbf163858aea914043eba27410f75857ac3ce60b730b258222c1ab223a50bf7823542eb23ad50b7d8776c110e1587184682d1417c608651be6825c43d8a0d08ad42c20042f120cdd04298260411d20ce9057485ba42bce0be7045b830bc165e09010f80857742fba0c4f05a79bba4150608e50ae7923e496f264f9357c910143eba1eeb04f582fac3ce61573047985a2c2b960d5b0f6d828ac3d5608c9260287754152a0cd334829d8146f9969058aea8214c17c6173304828253c11aa17591d6a8b884611976058aea8224c3d661fed041187f3c129e0bf5046a85d6475aa16fb15ca8776c1626308ca602c214c2c6a15c50baa92fe2880b178904299b7e41192168b0f458562c3ce61573047987c2c185608ab062d85c2c11b673f90b1a857142d664bf984b18334ae7f30853054a8334c19e21f332efcddbe41a116df98bc48214c175209a905ce95be419a63ed905ad879cc2ae61f0b04558316c3f360d090b1a8304cedf31ec50ac955be6152a09630b1a8571452420caab57cc5e242c1e08e11dfa833cc2de61e7305b985a2c2b9615eb283c82322c9f3178904249984411c2385f0b79523e618021eed0bf68583c81f33bf513768c834def31df10bdd828ec2bf609b90adc8336415b24c990f2052de62f127bb90b078efd4b2f20c95046e827ac3bd615730bb9828ac2c164a6104e2565e62f1215d52c1082324af721e730ae582c6c1ab61edb283c827ac3bd615730bb9857cc3d96160b0be8982842ca20d510ed4856a4129e5c21046a85d6475aa16fb0eed8341c611a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd670f3382c9c4dda16bd0f5a877942efa1d9939b687ca496db1e9d14465cdb619ba0c53065482c44df5a1e430ba18350c147a36130bf582ccc3fc61e7305e98316c1a660a6304c9585b618020cdd056e87a242b761dbb0eed85f6c2bb61f3b0ee38589c2af61e413b9685af410420ca90bbe82c44df5a174306a1828f46c2617eb0f39833cc1a960c9b0bb08b8b4f0aa17990f6b97eb615a216a0b7d6c7a8c675e31a5064d55eb610020c010aea82b743c4615b50f9a82ad4f76a26ed12769b2d42b1a15bb0edd855d42dea1ef50eed85f6c2d7a15db0ee38299c2b4e0b670bbe87904104215f12b9685b5c188a1ed73b96992b43c8609c30f5185f4c19360a9b3c9a879cc2ae615810b35855ac2f1a4e14b256c2b7418a640ad0ae687e7441220bd30501932441a6540ad8629823b42dda1dad0f099e0d2ee5b09ad1a2855cb610023e8104618984419360d410f399dd44675d532da72485fa4559a6d2cbe96d39242fd21638b696c20047d0208c30bf4822544c220a9b06a08ba42d25b17c71a28524b6678a0bd7066b8339c10020c010aea82cdc3eae17570feb828dc17ca0bf52fe6826d47b2a26ed103c8fa04118615bb0bdd8326c3bb60a3b0f398576c148e166b0ac685e342aea1ef519d7879043d2208210ac057f36fb9a3bf5127689bb42b761dbb0bdd8776c2fb60a3b0aed823ec2bf60a4727669a732fb9b087b053d8b8543bb6083b0fbd85bec108e1fdb04939a7362b7209b90ac6974c42dea1ef505cc5fb362fda5f4caf66c589c3bf64ecd860082b7413726b510adc51b362d161e8b0f39855cc13e6080b064d833aceeea52310b5157336bc9a1788b666c27cc10167774ba66c59cc3ae61f730f3982dcc11e60c9b0bad8286ca19b1ea330ba85a8a819b08ab17f485aaabe9b5d9128ba94604dc6a16d7066b85d5cd69a1ecf317a5ad36e69a0be7317a5cd36100215d5066e9d5342c8a62f50474833a4b019754dabc698bd410020cdd0474833a4199e0a2f04978583c91a20c4f372682372bc9b08493a485b9362f121eeb04f5857ac3bd60beb0f39855cc16e61773047985a2c2b96162b05d585e6c1ab61edb0af98342c14560b2b068d85bcc11160c6b0b2d8582c3d361eab3dea8235ce9aa08493bc6c76a4eee9578d840083374c5ea08e9067485ba4199e0a2f0497857742fba0bcf24069603411ae7f0d0f508cb542bb61fdb0eed820ec180e1ffb3246857e43f7208dd0bc487bac13d61deb1e79879cc2ae617730b45857cc2c161e9b2e0685f443d460a2905888790ce81a26490b8c82d3ac91b0853046e87bac3bd63cf30f3985dcc14a60b1b0f4d8c5b2fe1b081d2a868237410a615eb0ef58f3cc16e617730b2d87a6c3d460c330fe99f4c417260b4f0bb285c643e9e69f51cf255436129e305f0aea8214c3d4678550f218c7dc18661fd3046e9f4c42bd60b4f05b9876542e32165b05c985d943e9e69f5065c833645c4e47f50ec49a00417115c0d8bc4823241aa27774ba06c214c18661fd3046e9ca442f89580d862782b942c71480d8aea8259417ca1639062750036180215db0683879043eb20984bbfac5e942c4957f585c49802414d947f58600856ec3b761ddb0bed8576c2ff60a070f2087ee42f2208f8b6fac2394cd694df5856e8314c18865ef4b2fac2a7c2d3e45311cef567d612ca66b4b4fac5bec2bf61ddb051d8576c10f617bb310457bd6148616433c1453bd618020add0aed8589c3e4e1e410b5e8bb04141a16d90f0154bd65eb21df2b17ac337410a608dd1cb287bac2bd61ea30b51879cc16e617eb06ad8596c6dfe34f30669876f42e661e92bfbac20043ba217d1061087d42eeeb7575040055dd61aca0d44b3bac20042f1273750ac085ac414523c04b9bac2004140208c13cba87742faeb0c9b0f4d879cc2ee62ddebabac7744c02a0bd0b2bac7a84a95268a0bcbac20042b02175124bac2d04118217d0a8bad79d411b96175866e88bbc10a57e75a3da87a8abceb0cdd042987bac3bd61e730bb985fac1ab61e9b0f5188bbc2d4572758f0687902a4eb08530b39875cc3ce60b730f758326c2eb6175d0f5185a8c2e862b18ac3ac27b4d0eb08dd1cb287bac3d4616a30f3985fac1ab66aa8b7dace59440bd4fb58eed856c4691957b586009aed415b947b5a99485a8af76b0a471d9c9dad2d76b157d0be087662e76b0969061a8f8c42d16098b0ac5879cc16e608f3064d8206c11b659b4bcdada6d410a559b5a4da82b5ad36b5be11ea9526d67aa238310456830dc836b0b371b6785b5abd6b0cdd069c8b52c5c1176b5b70082e22ad6b1ef13ee459ad6544a7da8a35ac75cc10366734ad5ac214c18b60a5b0f39855cc1ab60adb3e5ac334cb96b1e953b005b2d618020add05c6876343dea16f50bfa87fd46e4168b585f2896d2916b0b6314505c2d618020add0f74827a4105e17cf0b5c884d473bd77358b3985facce6b3d51229a51cd62fda2741068187c0c3eba081b1b0982dcc131677d4be9ac2fb4fb815d358f7699ea2da6b085315f28cf943ce678551872514d6407264a8bc9ac214c2ce61d730f3982dcc1936175b261a504d6144621a6bf1ac5b942b255e35a71a8214adc6b58212c1a538d62d16158b0f39823cc193608db261a568d6e46a08dcb51ac7fe43ba14a3586a887742e46b08530f75877ac3ce6177306ad87a6c986b785506695d0d6180215db0f9d89b32886b0b673c1ac34cc17a55835846e87bac2bd61deb0f3982dcc2ee6167304458582c51b24694bbeac5e24173a5294b3ead88c4f22947d5ba4882322f7ab08010aea83374130208e9067482ba42dd20be70b97824043e0215dd0bee93e5488aa5ed52d6a87614148a08d73a6a8253c83ab0d5506a887812bdab15d504b287b942bca1f4f05a78c934192a294cad6ac214cc9aa0a53316a94b56108a08d6b16ac5b942f1274d5042488534649a314cba6ac5e24822a08c8b26ac575410a60cd30b728235cef2a6c95042287a84e2aa645505518253cf2aa1eb30b1a87f8c3e9e5695046a85d6475aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad727918275abe477bb523505bc8e3fb24f23aa549b974836957238fc48575415ba0c533121879f42afa0ad72a5482b94c4460c3720da9b97413ae1de533809bc042b761dbb0eed85f6c10f608870bb38261c10520d25049287bc4196a1e350bca85d1417a60c5d0689821cc91224091044288632c4470c4d2f3a9b08c146d5c23afce995d2d847080106008575415ba08530f2e87d5c2eae0cd70feb820dc166e0bf5325e96c0c3b0209410f7a87ec4c4860ad72a549490c8286163d0f5e879f42afa167d0ec182b94c9860ab5049a85cd43bca09e504eb8575cdcba25110b6b92b0c3bb60d3b0add8271c104e565d0f44879b4162209710ace949d42eba17d33fee52b0e3f12087b0bfd820a43de2085d0f44922443b7616d10bed91182c9871f890aea8314c3cba26ed0add876ec17761ddb0bed820ec10f60cfb04438561c3b8e17a7059d87aec2b8e0c270fc3820a4acba1e6d0f788217414a2159d0b768215415a61633199a85c4c168a0cd5043282ed4912217050eec5050e3f120add26c18fdcc4dda24e10add85ff43bb6087b0ee3820a43de2085d0b765490ee5064242b121d19742ba94243866e82b743fb254a926c18fdcc4dda0ae51270856ec3b76177d040185ff43bb617db0ac382cec8f060be90fe0876442dae3ee11f4051e0e2baa50dd3bae8575c3d4616a30ef8879942e860d431198823543dad4d838aea8337412ca1fe50ef28279449c209d70aeb85df4a1ba0839050c828f42fd61feb114e879cc2ae609550ff1822ac18b61e2b26e485692e50715d5056e879f42afa167d05c182b5ca9520ae5344185f6c3b7626ed055a9820ad1071f89059d8571cf4ba565cb041c57542e6a1de504f28275c2bae6e5d2b0e85b5c2e761d91219056c0e18021f890aea82b74acfa0bb121fe879f42afa167d04be82e0c15ae54a905729a80c4dda1e89055a85cd43bca09e50af88275c2bae1e410aed8776c180e09c70f3687ca413f266bcb501c200418021f890629856ec3b761ddb0bed8576c2ff61e4706638771c14ce0a070ae3879043f1a1e6d0410857c43e521e9d293a85d7417a615810ece87d041a8216ed37d6876cc11860c2d0b6b82b4470ad43fd86008575415ba0c53297e893b44dda2ec10b5e856ec15ae08030bfe8776ca9520ae50aed87cec3b8e0a670f20857c42d4216ed0fce8573417a6273b062a855d4c2d952fd8aea82594156a1eb5049a85cd417ca1fe50ef28279415ae595d04eb8575ca952177d299685b5cd2fa6b7d0eed821ec14ce795d208e876ec2fb6157b05b39cdb2d6fb0c010fc4856ec12f61f7b06038269c1ace1e890ecc939f42be21f290f209cdb4b8921fdab4bec200419ba1f41286e82864147a17750bf5879cc13554e7d8f1192db41951567d8aea83374f5da63bd2cf68776c2d7615bb0fbd8301c18a226ed0f4482594156a173505f287f943bca57b5056b9657413ae54a90bbe94cb42dae09f90f2187a8c19360a9b0f39855cc2cd617eb0ab585e34147a4e15050c9dd72c77b15d5056e858f42afa167d05c18760c15ae54a9057291af43bb616bb0add8301c18a226ed055a85cd43bca09e504fc8275c2bae66bda12e85b5a8d7b0c010fc4857542bb6087b05bd8771c2f4e1e4104148217472da16ed04ea833542e2564bd86008575415ba1e23059a822d42d6a09b505b48efd47ee64531043d831ec14f60ad70eed85f6c107654a90572834ec2d760c070f438211c138e08270653822ec3b0e0bc70fed82a1c9dba1f830f5e879f42afa167d04be908f43c820c513d768208413f24e090b6b821c4e4ba0b4504eb85e6410ca532d0b2c8575a847b080104298797412821fb10fe0938243cda0b1104b8877c42b3a15d7293a85d742fa625113feec56043c4261dd040994f742d460cb3066982d6c2ae61e2b06758e9cc174953dd864d82a6c3ce615730b15859ac2fd61e1b06ad8fb641716156b126285e343bfa61752f0a824a2c3bb0cdd0429828f46c2643f10bf553b7619ba0add0bbe8200c2ffa4b5d04a087ec49c1209710ef885d142bae50dd05f4820e42c4a09d7050c828f43fd6229d0ab9825543fc61e2b05d25437619ba775d0f518350c147a251134c885faaeebb0801064d85a6c3ce60b730b3985d2c78dd4b5d860087904f5da4e09057685bb42d420bad0ae687a32eabb15d50ef282e544c3e0b88bcaec576cd439595d856e8314c3c461f8312708329c3f4608630eed98722dcbb0801103c9d4c4fa59565dad2e82b72ccbb0c210bd45197617ca6e70bd2ec7ca43cd95a5d8abe825f43f814a5da7ce820dae4bb08012724881e473c1425dbe9685964a6595c5d856e834ec138e1fc10ebe859b2c8bb1f8905ed87f6c2fb6083b0bbd829ec73620828b02ec30042bb672752cf657e763d4254a92a8053e76925a479d0f50952a4b141479d866b8339c17ae0b3706008575415ba1f57056b85d5c3fae0a372a549b2742d6a0b691dfa821ec18f60a7b0eed85f6c107615bb0423822ec178e1fdb04939b2d417ea158d0b7a87bd42d7a1e413d7685624175a0aed04768280c2b9a16a0b64ec7e242baa0add057282fd4af5a7c1d0ac68211c188e0a473dda8776c2fb60a3b0f5a824d42e6a1de504f28576c10f61627053382cec2af617bb04eb8575cd43a09410fd887a243de208292b0e85af42efa411d0654876442dae4e490bf48ab344c21411d862987a742eba0bd30ece8784c8269561d8f5e89444fa5a16d70ec890f22d43b0c010fc4879042be21e8905d88bcdaf83b15750b7a87bd4c03a16d71f408230c19360a9b0f39855cc2cd6156b0bc682932c03b0801060085754b5da7aed2cf68776c2d7615bb062887a244dda087105d685cd45006692d0f21828ec3d466fad061d8326c1a821e410f3982084612159ed860087e2415ba15db0f9d821ec3b8e16270f20820a42d7a0cd1042e85a84140616ecbd76c57c4ad695aed860087e242baa0add0f1182ec43f2a616d0af8877c43c8215d70aed87f6c2c761ddb041d878ec2b76097b0fbd8301c134e) (ReplayFast.packedGroup 6 0x15932345cb0842d157a8b860082e245e7215bb0bdd82bd43bb60a3b0aed8291c3c821ff50ec65d22e15ca7350aa45c230c60e9648b9f1885a2c1316158b0f3982dcc11e60c9b040d8236cf7e57f0b8b1696c4abe170add040185ff43cc9770ba185828daae1715d538b487cd4ea157b0b86008d28415b96b0b8f0e9eed417126cb518e0856ea8617217f05c482fd4c486283f0bdd5d42eefea1eb8aa85c78b48141650b841182d0c1945790b8bc48214c2caa1f9939f99702c3ce616730ae585f2c2c560d5b28f98251483e6174b05b982aac2c6a16950f4a8232419a616a9041182c12b8170d4b04558326cd7e61638aa05c5e242c6a0c95054a823247db217a8a405c214c2fd25af312ba82ee412aa5b9506695bfce3caa2574a7f9c26a4b9e577f39d1f8352aafe70939069c85fa4c1917bf38b1692bcc54c96bf38b1a87a5487e573f38fcc9b7caa7e71e35047c58fce108e4980a1f9c20642cf2233106515b7ce2d161e8b04c5879cc2ae60b7306a5878ac3ae61fcb04a2907caa3e717cb0b159d05283e70801049c8b8b4134a22d305109e44aade7087105c48d4d412497af38b9882322b5e716550fcc8f34295e761750f515cbce7aa20ce527408286c6c222038ae79dddccf47254f2a679c5b4410ba4890aa79c57ac16b964f384008242c3e1608ab062d82c241a12163505a0826c4152a1ec51b0987c0c172577738f7582d72aee7092d0beb59dce9ba61e690ff69bcccf2a608ad0b72942cc3b5e17d736b98bd6468016d73846e85e243dd609eb0af5877ac17d61e730ab982dcc2ee608f305858232c1ab60c4b0f65828ac2ad61d9b056d8222c2cb6160b0f559b2ccd3660d090598828a43e6216290b26877443e3e0d190b1a834fc11ea7db30bcf981cc2ede5da12b00581ce2baa0add0b22876542e3271690b7d87bec3bf61ddb0bed878ec2c4e09870b23834942b1a43b38af18f252fb6715d50592859542fde0bb90522958042ede1d9538708a1d2d3670853067882c94b9661f1f068c99acc2c6a099506698238c3fc61592b359c57542caa1ea50bf782ee4fc6a0a452b008298c2ede4be1143a572ce192a68b2b659c57542bca1ee50f8f85e7c3e620c9506849a2ce2c6a172504aa9e492a16717890beb879849cc24dc50bc45bcce2f1208493ca9822b42baa0853046e87bac13d615eb0ef582fac3ce6157305b985dcc11e6178b0b25858ac2f360d5b068582cac3b36088b0b2d8582c3d361eab0b7285f5c90621e610ed79af4c19a63ed90baa858d4b86615e50f7287c7c2f3e1d710ff1977e2b8671789201985aa43ae21dd10bcf960cc3e8a6d44ac19c214c2b2a08e304bc9f8d42e660aa2a019c34242f5209b106a887d14112a0cc513e282564134a4be50bcf5af4e10a60a5310a69f8d418261d710f2a8342478ea09b0a6e9c2a3cc5a642d30ec28abcc2baa16830ed7829142c8a17d70bf785dbc11ba5ed38f75857ac3bd61e7305b985dcc2de6160b047085f44c1420c9106a88d002c5a720750aea50b4e55e616830ed797d4c143a74d3a40a9534ebf9a26ed0606820342b7617bb1d868776c14760cfb0afd85f6413715f539dfa85f5c10f60a7b170a9bba4108a1ddb041d85dbc2f3e16fb0fed8249c2b7209b919c6974c42fde1f1f0b2a8d74c4ae94553848695ae2f2a708450beb5654e12d232e4b4a9c30049d9a15fb051d85eeccca5415386008589c164e1ddb0f1d856ec2c76665385c4876243f6222ccad29c8fb42f116a538bc496a4c1191725386008589c164e1ddb0f1d8211c2c763eb10f465d14e2baa1fd7049b82cdc2dae405304b282f94b0ea0ad71a8f99e4a80a7587505d882e243b7617db0abd9b824cf270c372f3a93a4af7271789100c898c4119240cd066b9f24c3fae0837049b82cdcb0ea0bb13dda82e242b761dbb0bdd8776c2fb60a3b0aed8589c2b8e16a73b49830dc9d276223252e5da4e2d3a08f50f368f36ca1267714ad49caac41aaa0c9b0b1a879cc3d2a3ed919f25f24e2baa09650ef282794e92715d704eb822545f694493866b9224af12716f104325624e17ea63130f465224e19ce175730495424e5d822856b049c78dce625409386008576c3b8e2d190f2053c4e4dc21df12b89c56ec452a08eca389c27c42de27dc8ad89da04c51fd6b138f398232a96272a210b515cc4e17ae4912a989c7bc411d963138fc48211c148e1ddb051d821ec2f7622f8aa89c59ac2fd60d5b12ef5e44e10021581189085d82922715d50feb820dc126e0b373e71876d4166a08b50b5a8efd410f60c7b053d879ec3bb617db041d878ec2b761e8704238271c1ace1d870fed82a1c124e096735f19128c9025681384f6945d290270c37060082b7411ea77150ac682034181a16bd0f2087ec42b120b6d2e2e82d3414d96be3856e8314c5d820ad72a5493d8cb0ea0ae5061b906d411ea32db0b5e87af43cfa157d344882f4c16666ee304a087ec4dcba0d2504eb5bb8e18027aed0f209382410420871392e8275c168a179904328575c2cb276a31a7b5f38e2baa75633bb19890c15ae4f63061b961d411ea40e304b28779413ae6f2304a093a8a81c724ed2ba88203479b62e92a7b1d61d4c4457763a25185754186e5875047a9758c12ca0be50ef282b5c13ae6f2304a095a8abac724ed3dda8a0d4aea17563856e858f418021f89056e8314c115a16f526519ebb4ad4662430f3e859f43b066223056b830dc15ca41b5043c93924cf4657230f448b8b42b761dbb0bcc8776c2fb615db0f9d821ec3b8e0a670ae38790410521e6d060685a84153a1fa9046882f4c2dda1ed7068987e642bad67a3860087e2410e209d73e9685e649d4626ed0add876ec3bb617db0aed87cec10f61e470ee387aec2e8e1e41041482144181a16a1235e87ea4109a08ed0ad682b329d476aa30aea5da8e3e863612ab51c575489460c37395189bb4d5470935137b828dae5470c010add85eec3bb60a3b0aed8291c76294ca384a087ec4ae4658a32251c3134bcea4f9cac51c5754186e5f2304b282f943bca))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bf5201d5adeed0f60c4d24bd9f9ec77ea1fd7043d8776c108e1f3f12ad824fc3bda453b317a5e5ee11da0aed05d98597292f715d505f2967d4b0ea1ded296d5f9eeecf61ded049f949ec3e7d767bbb2598bd42eca20190fcf87d743be21d9d2b8987622a4f71f8912ad834b4188e0a47318985f6c147617470bdd82e24508a172904665a1ee3f1215d5062982cfce99a5e753fed97f6c82761f3f049f82f94de7672bb0eed821ec110e1dc70533900ec3b760bbb0bdd85f6c10760a3b0ae382e9c3f0e0a470ac69aaec17620a6d0b3687a741152175d05e98778c3b3a1f6d2789826cc2f66174505da85ce4eab96abb8fc48dcdc927572bb8add8271c104e403b0ec482e244dc20c7b04b882ec410e21f9f0bed8227c2eca0bc70fd3930ecbc760b330b8994a043ed96f3b8aea8efd416d2087b063d8776c2fb609c7041382f1c3f4e528106298797411da1f6d0ef887c242e260a6d0569856728a7729df103c9a8c2b277092d0feb5a4ee12d21fd6a49dc7e2410f61dc72989820a282770baf156c992a2bc770cdd04298334c453a0d5b05ad879cc2ae60c9b0f15833ac3d4616a306a1828f42dfa0cfd154582e92987708530f2e8294c2fa61743054a856743d463a350531831b2a0773c3f0be8580ee6f7a0852a01dcd5043f117fdb8ef69fc2abfb77ddb06049b76ccfb60b572e1159f6e3f1215d505ab9124c15921ec904e4830a416d27b933a295f76e3eae0b573f665b76e3f1216e70b649708c892565db845797d228bb70cdd042987a8c19360a9b0b4d879cc2ae60b730b358356c2b56156b0b2d85e3419a60a4d19ea87ccc2eea1fbd04c95cb6e2e862c6ea96dda7ac15ca729b366d9f7aab9b70b693dc95b36e2f120cdd04299496c3d4616a306598239c82b60b572e1187d5c89260c2929ad830cc3fa609432135879cc11560c5b0b1a8264c17520cfd1f6782322a6b70cdd04298334ce7963ed905ad85b743b7a17bd0f39855cc1a960c5b0b8d87e6ce9162de50fcc8308a82b70cdd042987d0c16860cd330ee8356c19fa16fd0f399f4b42b360c5b04718264aa4b70c9b054d85a6c3d361e730ab982dcc2ee616730b4585e2c2f96162b047585fac2f360c4b0b0d85bcc2e96165b0b558239c2f120cdd04299da6c1492084905ce82ea413521da932548fb642c6a540b0419830cc3d2a094504c99266c745a0a3d04fe8b8b293370801066e85b745bca41f3052c820e42ec21f41053e5da6e10a6179d052982d5c7db25c2306149124c3ead729b840085e242baa0cdd04299f7ac8fd645eb0fe8830c4146216e7065b859dc3aee09f70f008312414920cf70fbb85cdc11ea641b064d82a6c2d361e9b04cd879cc2ae60b730bb9823cc3be608cb0b15823ac2be60b2b0ecd85d2c2cb616ab0f0585e742dee0a530b5987ccc17ea0d2d0b1a876941326087704f2877c4f83608950bdb8238c10e2087d2704834e477ea1ea117495f06e2b221db90aca9fdd416c6271130ee5906e3d4616a333f5906443ce609f32ad0833ac2dd615730bb987fac16b61ff329948e0c4bbd567ebb0c88202a8fd717890b249fa2c10161e0b0f39823cc11d6099b27a85f7ae67ca6deaaef5c5644fee96deb866e8214c3d4616a326d596aaa8bd764a91c499168455b169eb8fc48575415ba0c530f11829bc2cde09b704b7856bc175e0a4f040b87f9c3d6e090f0bd787ebc15ae08f538b5825942eca08e50f5785abc3be2087127048efd4131215bb0edd82eec3bb617db041d8561c3b8e16270533855ec2b8e1f070fc39e5ac17a60ad50689965ac3cca0c5d0ad9820a4172a6e090b4e82ed43cda1e450af1827642d79796b84f196342b2d70d130b7682fd410dd716b866e8214c9d560a5336d59c1ac18661fd304a1991ac2d46426b0f39822ac18b6163504c9833f493220a3ca135c337411d617eb051e833f474e62cd304c9591ae19361e9b0f3985dcc11d616ab31d55c1ae10a61ea3064d82a6c3d36099b0f39855cc2ee608f30b45823ac2be60adb0b558782c8756083331d5ce9cc2c6943ab9d1a972d4132a5b2ab6d5d0ca49b570cdd042987f4c1286175d0f75857ac3bd61e7305b985dcc2fd6165b0f4d828f458c20992a755c337410a65d2b0f5185a8cb9565aab8bae87bac40321e731e798356c3b7a5fcb0669572ae2f120cdd0429832cc19a60d5b05ad8236c3ce615730479827cc101608ab0acd8316c19d6158b39958264c19fa61dd05a192cacb65717893bc682322965708492ad05ccae19ba1dbd39e58238c74e63974ae95c20042f120cdd04298326c1536169b0f4d8266c3ce6157305b985dcc11e61df305858592c119615cb0be5858ac1ab61d9b0b2d85aac3bd61e0b066985d742d660b9d065987ccc7db2163504c985a54192a1e290edc8238c128a17d10ee89fdd42dba0c211d669a62abf9708530b99886ea9f97085304058282c3ce60b7306ad8596c19a6173304c95cf2e19866c4918fb8346c2f864b12aee5c5a8c55627d093fba82d6c2ae60bf2a2e5c214c2d0627410f8185a4c15261fe7063787adc2fd61feb040d879cc2ae60b7304f98202c3b1608ab04d5825ac3dd6091b064d8336c19d6098b0f3585d6cd69658cb06695932e9c2a33f4a265c5dc43ca217a8ac65c20042f1208530bae85acc173a0cb30b1a82324154616950f14858a4f91217750fa085f4415ad6b4b84298294cfa96174331a5c5e3467aa38a4bea5c5e242eba5cb5056b85e74679e08493bba5152e115a6e8131259d92c15ca1fe70f5b9a1d2c29762f51bac879cc2fd60d5b1cb28e0c2ec9708dd042987bac3bd64e510f3985dcc2fd60d5b0f4d96642c4970cdd04298794c46820c6f0f75827ac2bd61deb0572879cc2ae60b730bb985fac3b36165b0f4d82e4cbf171ea30b5193e2e3b7a3ac0bbc5c20043e060d0313a08ee843fd60a1b0f39855cc11e6080b042585b2c3c961dcb0fb9931a4d31609230bbc875e41a820d18b4c5c2004120a0d05069083562c3171ea3303485a8afd1708010bc48204418221dd0bb45c30d47c62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5f0bef820fc187e4de93bab9f35cb9ae5d592eec8223c143a45fabe6bd335cb9af0cdf366bc77b49ead4cd7ac6b8775c12d25dd9044785f84a6ad58d7aeec8223c2fc20a1d2fe682fd413bd40d7866e822b49f160b92b7abc32c43ec14f5785419515aeeaf15d505f297764111d4757845582aac3ce66b5785b985fac2cb65914a9abc5754136a0a450b22877bc3ade41570b1a85d9411ca778b058f8277c10e26b0b069685b7cc2af16911e705055e11560cab0b55879cc2ae617730bf587b2c3d36618b28808ee82d4af17891512829a42cd2096904739315af8af1789064b875dc11914c5785ab82322e8af401504735515e2f12736704b2820d4186a7f970ba49415ae0af08e30f495415e8ece1f5d23f58239aff2f08010bc49dc5c3fa208310618825241a9216e7065b859dc3aee09f705fb87804149259970b9b9d65cf32e4496bacbc5a6c16e6088b04849e65e12c20b56accbc2b943d6e61970f508c17c892d6197a8ba833dca92e305f0aea87a8c168615b70bb2823942c8a08770bdb8207410e21df134fa876542e321589065c85d6419b247f4aa4bc22b4d9ce58e6a24bc337410a61ea30b518817c9dce5f170b6e93fc47eca69e6af8bc3374d7e246e7149f5dc5e19ba40172a8b88d048fca1eeb0af5877ac3ce60b730bb9859cc18d61e9b0b5182bf4cbce088caa8bc5e24822e51170f248775cd462167329e8825caa22f518137da98bd2822f7a17370b945d4c5e96e178bc48337410a61e490ba99885ca82d7a178bc48214ca3021e490ba99d05cc42f0c9b0f4d879cc2ee608eb0ef58d682e82f0cdd2a0bc5a8caece1f5d0f75857ac3ce60b730bf5831ac527e0a3ca00bc33742dba6ff13bf382d0c7ce977e7982f833743d462f6505de9b79cc5ea6c690b39825cc3ce615730fd585eacc3296de791a087bac3ce6167332f3da8c42c6d45e79ba09a54af3cf0cdd34538214ad3cf0cdd042993b9c19a6361306ad82ef43ce61fab064653b9ed9ce0943046e8ff7cd1cd46e7866e8214c3f560c6b0f3982dcc2fd60d5b0b4d828f4b2520cd2b673c7eac18d61e7305b9857ac2d36776706ae5639e11ba68e78f75827ac3bd61e730ab985dcc2fd615ab0f4d9471c2d457767847593d42aecf08dd119687baa8ecf1deb0bb98582cfd1608e6a5b3c25a411cd7367840085e2419ba1f13045694f1c834e0811050882d242e92160105809b19c3b260c5b052d8596c3cb61e730ab982dcc2ee617eb058d8356c2b5615eb0b4d829ac3d4616a32994985d4a38e16dd06118de4c1ab96c67866e8214cc74e0c9b054d85a6c3ce6157305b982eac2fd60d5b0ad5855ac3b360c6b0b2d82e4cf18e47a73e938334a8f4f0cdd042987f4c2cc6094d051e87dd4c9f563a7866e8214c3d4616a30b99833f4f34e1fd304a18ec44172579a784298334c6c260d5b17b282d0c3ce63d52a0d3c337410a66a270ec982e4c924e72a73b258254c6faa08ab06559d89c2d5572a7840085e2419ba08530534825a49a4e09490b809c29c3d4616a30fe9876f4d14f1733067e8d84ae14f0cdd04298326c1536169b0f4d879cc2ae60b730bb982eac11d617eb06ad8766c18d61deb3c638a1cc14a67d278bf18238c3f7a51faa693c775c7c62648b0b45898c43ce639653cda87a8a924f1789066e8214c1a3a1e5306ae87bac13d61deb3b13c79cc2ae617730bf58766c3d365f8ab513c5e2410a60c5b052d8596c3cb61e730ab982dcc2ee6168b05d585fac1ab615ab0555857ac2d360a6b0f5185a8c978e096927e3834741ab94fc78eeb8200419ba61751f1887804a38e16dd336352f1e6faa23413b2554f1e3b0a0b850bc287e14108a0a350fea820d4e18e163704738775c16ae08371bac879ccbd8d51c7866e828f43eea0afd058657b1e175617eb06ad96b1c8d221d92b363c2ef4161a5531064656b1e10020cdd32639108416e60c6b0b2d82e4c9a8e0a3d0fde82c34ca620c8cb263de31c8d220b92bc63c337410a6096305b199452e18f2a252fa35431e10020b7105848588413495f478b1b91a44968d4f47943a884d42b195747840085e2410620c31068485cdad68f392d0b8452d1e3b260b9305f18298c17ae0cd70bab9e51c15ad4d47866e85b742fc60cfd28039d21af28f1e37059b87f5c19ba0add2f838339cf10e09373d2387a84a9425d591ae28239c3bae6306bd23c20042baa0cdd04299ffecfb0e6387047382d5c3dae16d704eb9821c11aa175904b182d8c164a308d051e8776c2efa17e3067e856ec2df60cd31370832e42eb61f5705f48c28416e64e952948820843ae6252cb1c3d221c164a7ab8bec3c30043f1215d50f6b85b5c2e321d953343823542eb20cb90b7d87bec3bb617db0aed8561c130e1e650692879c42ce27fe8b343c300415ba4be1065c8a1d410061f5917608a4042c4e1e410eed879c43d0e2b00ba43c214c11c60cd3106e8566af10f15d50af287b94c10d4887866e82c7c916a0b9eb043c337413ae48b50aeb57c1e2baa16b50673824dc3bae08e7066e82b74fc0e1ea12a50975646b8a630785ab87b5c2dae15db0b1d8c17cf92a1ddb0f1d833f42df60b27051e87af416c616bd04eb8236459a97e07866e8214cfff63bf505ab87d5ca80e16dd0b31876f4d80e1e7306ad8334c2e661f3304518aa443eb96c078f758326c6eca08a2aa03c337410a60a3d0bf1833f4a00e0cd3109c8356aa00f08530fe98e59411457ffb843d829eccc2a1ddb041d9f0542add67fb850e85f848bf669f51d6a5afee1002174106a0855e2a7f73745040058fee18a61667221a5f7ee198e0ac70eed85f6c2b760c7b1dfa876228bf7624317608da8477e969fb85ad855cce3f70ceb2ad0547ee3bea0b0cb0fdc78f49be941fb8ee5833ac2e363b3f277dc7814184576fb860082b742f6a0a750b3a879d412ea0abd064b875dc3d9e09bf05df824f4167a593b227d821143fad64fb8f7e82c3289f71f13040e9a4ec2baa6b7b048185a0c15060baf049f82f942b1a0847052395dee3bb60a3b043d85eecb6f7) (ReplayFast.packedGroup 6 0x157305b9823cc2f16166b0bcd856ac2ad60adb0b2d8782c2f1a64cb220f5907edc9e16f6a20fc20042f120cdd18cf8560414421621061087744152208c92d2985ea47db20b9d052685dd42dba1663051985f54152a51f316f258fbe916e29dea1f7dba04a2e97def840085e24e9de08310618833dca5de76ef30f7907bce3de49ef8b729d92ae3df173739e793bbac3df6e8120f7c5fb42e6e73cf214085bda9ddf39df0b7b5dbbe19ba1eed0f0e85cdc2dca2f4d3b25826f41a064600a977c7a84526a42ef8b7285fb42e12764b1c1a87c2ae9df47cf3f66905bac9df0c0106068203461422fa50adc85b0c2df61efb0eed85f6c2bb61e47059d85d1c2e4e1e4104268b25416f95b6fba699adbe180215d5056e826d477ea087b063d829ecddd27dcd0eed85f6c107616fb057d87f6c124e338d04dc82a842c0617d8a0b7d29bcdf5e35c52337974d4a7f60cf32b2485bca8cdf15d50fab9824c18525cdaa537d8bd43dda786f0bf09cf3c2baa546f0b22823bc85020ceeaa37db93c19de2e152aa75e1be2baa098f0ac78343c2c8a5faf17868576cff5f1ddb31f957ebe909e784eb7d7ca77c819a2631103c87a843fda0801060085e243f125caf04c79e13c108e0c470b238776c2fb61e3b0aed87cec10f61627059d877ec671a0b0f15588326c1536099b0f39855cc11e61df30bf587b2c3c166e2f047285d942e1e1f0f299b82c4419221f1135eb572be10021789066e968bc55620c9b054d8266c3ce615730479877cc2f1615cb0bf58356c3d961e0b371782f542faa08e50bb2960bcf76a26ed0add8776c2bb61f3b3b8a9f8bca66e0c910f8885744119215810510858842f520b051f6c82e74a6521fc318ff8e8d2fc5f0a5f06968317adc5f7acf3529538be108e16470eed878ec2bb6162733e7568bee85e3bf5043d829ec3bb6083b0b7d8211c3fb6092719c69b03ae85f15d53dda9b03c148a67fb2a69560be2baa09b51dfa82da410f60a7b0eed820ec2df608470fed8249cf02a65f4b3e7c77ec671947cfb927830242fc255cf3ba752f3e73be73cf84238809cf76963cf8add85eec3bb60a3b0aed8589c2bf6338caae7c9d04787217eb040d8286c3ce60b7304798202c3b160cdb04c585d6c3ee65aa924679733c4ae166cf8bc49a33cf59f08010bc4821242d2a0c913fba858d43ba20bf93eeb5733e100258cf0b4a832443ba20c210ac082d04125158cf8bc49a33e819e08c8a467c5754ea9e09b52f91830da819f08530bae82374173a0a933e5a5dd3e4e821f030bf587fac10361e730ab982dcc3dd6091b064d833ac1316794f1eca96aa4ea9f76952fe65553e77ea74d2b2a7c5d748a9f514f04295e53e2f12085320a7821242eba514f8bce95684cc81414f8bc482324bc9f33cf36665b93e17ea5fcca727c200492ea16b0ab27c5f14aeea1fc4a327c359417497a4f840087d04158217d0a527c34d41371724faa278bc342bb61ddb042389894131e158f0ff692602a89f1fed2c278e0d41935784fba078263ab09f598f13129fe3a909f08470b238776c3c7615db2f665fe3e3eae1789042989d043e0617eb040d879cc16e609f3040587bac1236098b0bad9963c19a6301b11c182a8c173a35b106615963e3d2a09952d9585d72b31f27410f8185fac10361e7305b98202c2d9608ab04c585d6c4c4a098f0fab8563c73be084706238591c3bb617db0f1d8576c10f616270533855ec16ce1dfb19c682c3cc21e670f2766856e413720d0f05f4974c43e865b950b8782a8c2ff208e50b1a59c3e2f121f890aea826d43e6a1645068787d0c1546710f046482aa41aa20d550414877442c6a169d058882394195216710b875c43e19226a3539d05843e2baa085306298334c46620b3305aa82a8c17a616350f2182a7411ca17650b8787c3ce2d2179504f1856d41a656c0f860f8e77c103d740f9cef8563aa81f17890634829a42cd21e6904b4830d46b8a4ff705ab8232413160b73040d89d029fef0b570bc482324c916168b1318879cc7b2a0c9b062d87a8c3eae79b50f769d34abbef090305c18560c5d825d590b138789c124e0b270eed85f6c10761e3b069d85bec180e1e8704238269c158e0a7b0ffd8251c2c7665d7297b879a412d21f56a97bd73dc2e6e16e50bf69d92ab9ef7ecd0ff687d5cbbae09ed243b8775417aa6dd70bc483134e99a5e750fc68563c17ea6c77245b969dc86ee1e730b3585fac1ab6178d28669694c11920a91396d974aa86ef085304058242c10960c2b064d8566c18b61ea30b5185d0c1a860ab311989e79c725a0cd304c982d6c11c6157305f999dd4138a52910b92978eab4ef168b04c58562c3ce60b7304798326c103608db28665b1de633e3a6d0bae85a8c3b3a0bc333f5830b42ca20bd0a43bc5754de6e1f152c5b8343c2c8a6dd706269d334bcea1f8d0ac782fd4e36e1e7304058326c3d4616a30f2182f0cdb6e69b705e85b6de100269b70ee882c441a8209f90ac082084614169b78b2894a04185971b7840085a2c2fd60d5b28668266c633e08f30f059aadc3ba25513061087d042b016ab78400830042f121f890588878a41a8208c90ac082aa4104208290f208c2843dea32a0ac5bca77cdbae48b784008fa041186169137d68326c3e827136b79bc5754ce6e1645259b8343ace6f6137259b8343c3b726b13241b52cde53be653736eb54cde18022db90ee8825042ca21e4106068202419b216a0b29bc20047d02169114c88326c2e8271378f3985fac5b716137ac1b91b24dc6e615706875b8de2baa1e23241b879cc2fd60d5b286687a6c2ee616ab0b1a823942eca170f0f8785c643b2a0cb90bac952443f7209e304e1833e2b06f08f51aad8563a906f15d504558326c2c6a1ea3047285d943c86170f0f8785c643b2a0cb9067c85d643f716bd78464856041552082104148fda43c817dd7b5fd8c942bbaf5b1336ebc563c131e0d2d047a89c4acbaf0c092d54917eaf3af468b1f185675e17624530b4ebc5e2410a60815060a828543c2a1717053b8233c159e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d562a0834d49029c541c0a085fd415b208f504c68211c3bb615db04438561db4828640d8a0c57543ef616fb04dc87ae42c8a0b98c0a0c300415ba320d7d2082bd419ea1e410b5e8336413e21e27069385f6c14761d870b43a1906168a0864fd20f6904d652d240ed20c30043f1208890b78827c4171a1e4127da8211ba48324d506008221c168a0865066c8ef83f88316e50fabbb10411ca09d6f620f31042eca15d6e620c575415ba868138b4b8a04136a15b5069a87cd5b70215db05ed87f6c2c761ddb0bed820ec3c7615bb04bd8211c1ace1d8704538799c164eef810b5e833d43c3a0b8cf7c0c314c2fea0ad933df826343b1a1eb905e982bd5f7021689538091c4bf7030889041282193b7030c0160c08776c2b761e870423b56042fea0ad904c6876343d720af50f20827c42d12082504328761c170e17db051d831ec15765a68eac0c2b750b02dc810b4489e84ea158581860082b742f621db10f2091c4c3fea0cd904c687ae419ea08250b5e82194d4921e26e0c0c300415ba15870b13bda042d7a0a990f5c9dc2c19b22634fb40c300415b21eb9064c8790413e2c6818589879930d0316fb0f7d857ecd3ea1ddb0bed828ec2bb61f3b043d82cec2f763bf5770078a062baa716904dab92043d720a252185772062c4e092705938776c10761e3b069d856ec14f6163b57007920618020add056c833653102b881857a833d46e419881856eb22042bc616bce440c589c3c4e092705938776c2fb6083b0f1d834ec2b760847045d829ec2c766e6905c6969a42d118f018fc4820943f4a16a10668820a54e03099d065485d341a65fb018bf58206c14361e7305b9823cc3e16098b0fb98c0fb66030853052985f4d38021fd30fa1830cc1a463d95061b828dc2dae507f7c8073406f55245ff062d8256c16e61e7304798262c2ce60a8b181f7e4065c2a484f6700a84042df615fb0eed828ec11ea15db0bdd85b9464b21f56d080c56e413721719044c8275c97be0d650aeb7b806b4d2ae01b73485a239c03d2010faba18042df615fb0eed828ec2bb617bb12b6618062b7209b9143a822642f321ed725ef8575c2caa16351832822aba403e2010f7690a03c40345ff05b982aac15d615eb0b1a8e9cc16b99c01a5df85fb42dca507f5a00828dbe803092719c66d006fbfe15d75800b2004bbfe6bbf4200c211c2c8e1ddb0f1d8576c2c4e1dfb3c0a72006953e3d950b2a8b75360030cdd045582aac3ce60b730bf58596c8bfe59150b318a2829fff0add0b7d87bece8fe1ddb0bed879c4110e162704c385d142d7a15e304925f7fec3fe5dff84eb82a5412c645ff05b985b6c146545ff840d8596c4e827aa8b4ffd6ad4b96a7aa91c1a8336ac3ff0c010aea830dc11ea54ff043c983fc153215e3367f9c5a43d721f35066c90bfc3ce2607f0f2050bfe1a4a0987126c9aefad9ff1dfb0f1d8591cd77d54ff9eca85b5ce2d217190f7d9d1fc2fb61e710bc88cd02c1ff15d533bf8776c2df6716904da834d43e6a537eb3bfc2b7418a616270f938299c2d7a67bf05e954dfe18021f89056e8314c3c460d3b0f438211c168e09a71cef826342b8617f50ffa85af4f6161e27049382c9c2fb6083b0f1d85dec14f61e670b1d82f4c3c821e710fe083494ae160b910bd6820a43e9a0a5d0ee6821a2e8ff0c010b7d877ec3bb61e3b0aed8591c3c821ff504c6541fe5e1a607f8aed901fe3bb6084735df57efe100217890b3985a2cf5e61580b3dfc5fd414460ad904898780ad77f1fed355052efe6b8a1fed21df54efe11ca1765068f50efe186e1f5725e7828dadb7f1e630519536fe909e39debadfc20042f125df72a079f7bc189a43ef0f769517c827e1ea1178682f6c3fb617db041d82b1c128e1e670fc69aafc106252eeb55fc314c2fda1f5718cf942fc2fa6174305e982a8c3d460bc30ac789d0417ea1f9d0bf5830b43ce616511a22542fe10a6673f055187a8c4e821f030bf59b4fc3ce6201ab39fc350cd67e6d3f13a09f4fad67f17eb040d879cc16e6080b04c5940eafa7f08532f3a8bef2da7f085306698d84c1ab60d030f39969dc1016503ab49fc5f4410160c0b0f39855cca53d413fa36f822b4c87e17ed0b9b87d5cac7f08010b4898fbc4e8217eb040d895c43ce60b7306798202c12d61e6b0ee885e341842543fb26582382c87f15d53fef859142fda17372fef87d5ce99a5e752d3b9387affbf17ed068757f7e909e53df143a856e42e3217ed058785c3ccd3e0a951e6652f7e19b20ad917d254f7e2df61ddb0aed85fb410020c010ac789d0417ea1f570bf58206c1436158d0f3982dcc11e61ef50405825ac3cd61f730f2085e34104264cb0ac051b7e2f1215d504618350c2e86635f0bf685cdc1a1e1645242789d041a0617eb0ff58206c6c261e730ab982dcc12d61dcb04c58332c3cd61db90bc68563c17ea1f570ac6855d42dea1ef52b2f82c3c53ca0d511c2882322c6bf17ed0aea833741a1e158f05fa85914909e158d0b7a87bd4acbe0b0f119885a8c19361e730bf5884fc147a17990bbe8ae541371565f86008a1d4712a16fb046c8588c3bb639d50aed8791c198e1e410fc682b44185a176d3a1a5517e181217e1222fc20042f1208ad3e4f9067c11860d430ba18248c853e6e1f354f89d041a0617eb0ff58206c143636130f39855cc16e608f305aa8202c12d61dcb04c58332c3cd61f731562876e42f1a0b9d322a8341411920d21054889712833f27410bf58206c3ce60b7304b5879acc695669f93a087c0c2fd6233115f05aa7e7b2a5b6ea54fc5754148a1ed6a94fc59ac2ad637a0a14fdd27c2ba97c9fba66979d4b4ee649f2fed5d27ed6de2ed53a695927e1002511f2a8f9b47c9c3e0d430ba188cc42d460c9b054d85a6c1336319f0f39855cc16e608f30b35884fc2ad616f30f0585e342c4208e104489e93c2c996d1f8aea856dc2c8a641eaa8fc230c2d2263ef37d685bdc2aea0bf539e785632a23f15d5370f98fbc176e0a45320f5b87e4f8a546ea70fc7a8c19360a9b0b4d8266c3ce6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4910ff7b724416221dd1389b8202bb9230add0f1187f04acba0b390bc182ff4e801b4918b2a8acb4d4a59491840085e243f1226ed0add876ec3bb617db043d82ded47c20b3b0abd8571c174e09410fd8827d42b020c215d88adc4410520aa9042e82325aac20c910ff7b0d843ba1b711862982e442d3a28512b2e832a43cda1e330ef16ec463f121df10f788217c10520c2905c885a747f02285137f98327bc62315d50b229542d71c2d4e1041bae7843f7e0c010aea82b743c46e811059a822d477ea0b69043d831ec2cf61ddb0bed828ec1a7615bb0b7d8301c2d8e09c70653822ec15f60ac704038351d14221e413d76ab3843c1a15890ff787ee410e2c361064f82395f4220b390401833e42cfa1782fd08c5a84e7321651042f8774469ee0b113d946284618020add0f11879743b021f190fd8b7384197215890bdf87e342e5a08030ef8979d4e99a5a77270f85e0c2fb21e430f3e825f419f2166d0f8282db42ada0bccf408c20043f120add0f1189bb42b761dbb0bdd8776c2fb60a3b043d82dec1676157b0afd85a9d8bc217bf3a66969dd47c209410f8c87ec42b020cb906108200c2f061e7d04be95974d1060b110414877443de2085d61b0b55843fdda3e18400830043c8208210f06857c42b020d4152f0830a47f02e5e10ff787d6415a27434f2f0f0d849469a5e1fcf082b738bc30c0160f082b73f3c3eee1302e6e78618020add0fdfb3d842f7eaee11376856ec3b761ddb0bed82cec2af6c1e1ee709b8243c827aed302e87835ddc3163d235e6bb86180215d5045a8efd416d2087b063d859ec3bb617db051d834ec180e08bb0403b73843c827aed5670878343fde1fb961b0982842fa21651058885a84167208f8ee70c7c642f2209f514486b38618021e413d76878343eb25facea70c576c3fb61ddb041d856ec14f63bf513766e3863d421f3919e28cb542bc215db05ed87f6c3bb617db041d825ec180e177b053d87fec77ea1fbf73b09b8242f7ecf61af3a8c67ce99a5a77285f85d0c9c3de7618fc4820a4f5da15d5042eb55843fde1fb961b0982842fa21651058894fccc8b9d3618f169b35b26c308293d7682175aac1c36184058782c3ce608f30bf58356c13367e74d6b0c34349981cd61bf3a87fac2ae671fb0bae755862baa16d5129b795865cbe74cd2d3b9a8c4a0766b3f040588374a199e961970a8efd4807624ed22f3856eb62c3545714668206c16e6098b352b70586121a75bf0516858b4125a0b577a30830d47c62095d7b30c5a2c1316158b0f3982dcc11e60c9b062d8206c11b68a60ed30c2004104629e5322a8348416a18a61866e8214cb22a274105c9b718419a617e30b99828f43b7a0ca2ee30c337410a616630fe9828f419fa0ca2fa30f3e845d825d590b138776c108e0c374230ee184146df8618bf6bbe8370c308f50ff68d56b30c30853443087f8c1026cda0c430c214c8eae1d93062d8596c3ce60b7306ad8334c12aa1635064a8fb64a9e5efa18fab885fc8bf5cfa1d980aae831f43080106ad85d6ca5221e7305b9878643e161d7312327ee862b360c5b0ec98564c3e0608e2d5d0c30dc146e507f7e20b88842baed1a104ebbf685634217ed0fab7f68610a6d5a158d08204c3fc61f5766d0c334c6c26175b05b1bb483ab436bbf04238591c3bb61e3b0aed8589c3bf6338d0f6b859548eae25751eca9213c2dadb1a18f0e92f3ba3431f4560d0646862f96162b04a28769383430add719085df42c7acea10f7685fb4919e1f56e750fc28480fe0cdd04298576c2c4ed8a1064c85c642daeb8a13c0a92a7c2caa82a1062d8596c3ce60b730bf58356c2d360a3d13a09942c19a582a18bc48764cb22a1f03059185fac3fd6081b1b09879cc2ae60b7304558276c131616350f5985a548d71b8a1847a9d1fbb1436cff0adc87ae4953e17990b2aab483e1430801066e8214c17c61fe306698d84c1ab60b5b0bad87c0c3ce6157305b987c2c19360c5b0f1585c6c3ae61fcb05c9825143b7a0ca335df87fb417860c23042392f3c3eae16550eed9431c491a4ef4f190c23d5b241a321842987f8c10260cd31b0985d6c1ac6ed2185b9917fb5a4385210f398316cb22a1feb060d855cc2ee61e2b0415ae4830a4317cb0b15ae486128a15a4ec90c2b75a2420a993d8585af43fea16271c4882633a24315d5056e93ffc2b721f355d10a98843fea098d04238311c3bb617db04438589c130e17450b5e8578c3c49a62186008d5443c825b29057d6e88618021d810f388d54419f60afb0eed85f6c3d0e0c870ba285893c443d9c141e0b608419b29d413d85b4d04180215d5056e9c5a43e6a0bf504c68211c3bb615db0b13879042d7a1e710af190bfbb04315d5056e8314dd7820a993d85b0f042d7a1ff50b138789c124e1ddb0bed820ec12f616fb04238359c11761d87053d8799c1372098d04da856d41a6a1f350f32821941a260c25478082f4bd7830add0f5c85bec3bf61ddb0f1d8589c2c8e16bd067ab7503878308093d8560f06180215d50bfa82b6411ea098d04238591c3bb61e3b0aed8561c3bf609b90f5c834d419321e410404b1a03b38309d756a087d5c2baa17ed6e60bbb042fea0ad9047a82634162608470b238776c3c76308d0efd9293bdd8392c1476082bd581818ec1856ea1b0419ea9d410b5e833642c4e1ddb58a061b062baa747f51a087fd419b2098d04dc8211c1a6a1ddb04438561d0c8192c18600825c41a1208f504049aefd29822e38ee60c7c2c15161e73047985fac1ab6095b13a0a8304f55194c18fc482b7416620bf535df87fb43fe2084706239c94c3bb617db0b5e821ec16761699041482e443f81a0c1bc638764b8183fd410aea8221c2b0e1627053382d15a682d741056c826e56e830d35043275d062baa0add062985af42d3215b9069a8299417ea0d1304c682f4c188e0ac30bed85c9c7525d3418efd878ec2c8edd40d1a0c30043c8215db7ea0c776c108edd4185fa826333a830c015c4082b735a8315d50604b5504136a6ee91dfa755068616) (ReplayFast.packedGroup 6 0xe9f10424b97c5abe2a2710bc48214c2c6a0833054a82d748bfe09a905b985a6c2eb6bdf105c9a29841a0617eb0f39993cb7be30801052d8256c2ae608f3068582a2c1a1244150584757c7c4e2e0f10b1a797c610a60a5305ceba3c579e254f30f3987f8cd6ade9f18bc48337410a608c965788294d79e209550ff1858d4192a16957dd0ab48416ba1e730659877cc2c9608cb0ae585fad23421db913a09645416e2da610b2d8256416e616dd0b4dbd8c41945caf18429a4dc416bafcf111968326c18b60b930ec99e085b8c1fcf1bc1089d0379e317890429aa3c41a061f0313a08d84c2fd6081b0f3982dcc1316e8f1046482d742d661f330b1a83255f741e8f185ce9ddcb51e3178944b8858d5cee20849707882e7416b9e0f18bc48337410a60cd306ad85d6c16ba1e7305b9826a43e1664f322ff834242dba1ec53a4379dc62f12085359b8832541192168b0f45879cc2ae60c5b3bb9833aca32a1d92d9b8c214dfae29371866982d6c2ae60ceb0bce82d73fae3085356b8879cdf7421f3305ae6b5c610021789042982c2c2d1608c90b1482d743e6676a904ad823cc15160d097f3885c23d2e308ab0555ab1c42d558971842987755c4e2be710b59822cced52165b05b9953cbfce30a2106786f9c62f12085306698356c16b6175b046d879cc2ae60b73047987c2c10960c5b0fcd917fc2b161d930464ac9c416c61f3147d09ad1ca521b271866e9d21c2dba0c12f138c5e2544e30ba905ae709c7a5628db14038b91c5c0e1dc718f75857ac3bd6ac718f3982dcc2ee617eb06ad8596c3d368a60f238c20042ec6dcc105589da0417260d09062d8296c14421e730ab987d842f960a2b0ba09c593c0e3edb15038c7f5c166ef460c038c5e2416460d030f8189d046c2617eb0ff58206c1836fb010f39855cc16e6177304d585dac3f1609db04c582dad8762f3b1046485d556761f3b184588f06367630b9d0f59bf6c411261f2d0f5670ec610021f4105ba7f6c610020cb10504999743ec1edb18aea857943dca0d1ec6d8c214c14a61e6334ff917fc16e60ccb05e582aac15d615eb0f8d85a6c3b720b5d7f588340c4e8217eb0ff5879cc2ae60c5b0fcd8304cfc69feb1840085e2419ba085305c9b340418b60a5b0f39855cc3ad615ab0fb587cb42f3a3a730656876a42c6a1f41061982dd43ec20ca30b6e858849df5d2b184008214d566288b105298798c8bfe0b93668082dcc18b60a5b0575857ac3ce6157305ae875ac3ed61f2d0bce8e9cc195a16ad0eb887d04156251f30b1087d83116308010429a8c8530c276a9062d8296c12b61e730ab9823cc2ce6168b0be5858ac3ad60d5b0fb582a2c128a0cd3181fb1e4412aa1f2d0b108e2343ec25fbf0fa082ab3566308530f918340c4e8217eb0ff58206c1836fb010f39855cc16e617730f85830ac2ed60c5b066d82fcc3c961dcb0f158332c2eb6082b05b5af8c4128a91310669a8c8412aaad211c46a0a84a18e09590edcb698322631e6336df877543e5a50c737ab85ab37c63176305588564c1a120aa51aeaa8c831c63f23163187d8c6198631f7068d85f8c2ae60a5b0ec9718c6115ac430c318c200419bad3610fda821d41a02088120ca9654c48bdf231866e8214c3fba083d04d18568c3b460ba30fa98234c2cae1ff70edf87ffc3bba0d530b3f878b415061ded29b89e75c3d25c431e728a7d4521a280d17368bbb4410a6d7d1061a8f8c42d16098b0ac5879cc16e608f3064d8316c103608db05c98764defa21e2d0f518e4642d45f7d18ae7878fd14c1d7d1c3e88573c3c7e7f0b2a859852b0fa31e2d2ec8a6f4469a6d360cde8c20042baa0cdd04c0823a419d20ae90f67824043e0215dd0beeab74412ca15e505a7a9944152abed0d6e8fd7442dca95d10b077d7474ca2bf9114bfbee432ba317d50472afb45f4a2fb917a28855e411ae0c913eba85a8c11ba09eb0af59c8d42ae60b7353c88346c3b36165b3eca9c15b7da3297f7dc887d0c6c41eed1ab5c94b044e82081b05b98262c7c62550b374079b463dda550b60688240cad7215d5066e877b42fda0c93068187c0c2d260a930ae7829fc3cfe093f0f47828f417cad4e10bf587fac1036e1517728879cc2ae60b730ff787dbc11560cdb04ed8262c2eb63e312e5a8214c19a6233105aa87acc2c6a0b9d0b4a8fe0321a30c2f045fb4d8410fdc0d1ffa8a03462ebe69d6ffa8ebd4412d21ded041b67d461002168177c86bd462baa1ded0bf68573c14fe1e7f049f878fc3d1e0be56a70bd945dca21f6f1318881e4819a466f14ef98fbc2f7e1fbf70a887fbc5562c361064d82a6c3ce615730ef985fac3d966e2f0bb28239410be0c9f34fa877c410e227690ac4826d42b761dbb0eed85f6d47c20b3b04a0827d419322db9058887f03c2a363cf13768efd410f60a7b0eed820ec2df6f400f728c57542c8ae960e728c20041902df90fb28c77b42b9e0a7f0f3f824fd1f21a651ad1a97fc50ca3b79104297e9462baa085305ea85f542eca08e5462887d3c169e164f0b2285c6538a2723519e087d7410460cd31ab2907eb38a3094f0bac832e4103a69f4c628c230c6c41f4518b6587b2c13961e730ab982dcc1756086b0ed5877d45f25d8518648b814330a308533eba85a8c11ba15eb391a82dcd4f22165b3468781462f1208491b9894bd4b46a7f74dfc8c7d0c62e9df918540b4d843d2def91840087a05a6c21f76c7c8c78fd7721f791922f906536f23a791065985ccc40a21f5cd3c8c8d9410a5c79184aa87f8c63c1fb91b5a68593b77235aa971c876e4619e616f30f79879cc16e617730bf58356c2d3693918f2da2983c723e3110fb79542c4c6240cd103cab6443d4229df19e26b64610020c010bc4857548cde29df31f785efc3f7ed4e14a4882cd4136a3bf505b4821ec18f61ddb0bed834ec2b760ca7045db6a443c82ace13d76820843fde15890ac0b0d84556208710f888326c15360c9f72f0879cc2ae608e50464877cc3d967aceed48c200412821fb104fa856042b120c210ef88217c2eca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce9057487b3c125e172f048087c042fbaffa90fe78235d08d20c0905f2b39a43dda73cf22fd82fd5dca2158d0b27855d4a91608c30b4887b2cd27e15730579823839cd315d55934ad1a412062ec12d1aa99442c4e094f0bea85d9411ca1ddb0522a31443e9e0b4f0b7d8d0b42c9db2698bc48214c14a617431cb282a8c11ba1eeb10a8879cc1522168b0ae582c6c119241d506116d1a6143a08dd04f5855cc3d96548b69e4611a62c1e17ed2e66b21a559919869a7a387bd42dea565ee434c214c14a617431cb282a8c11ba1eeb0f3982c6d9d920c22ffd4c2f3c1a5a1fceefd4c56343f1215d5056e9d34c49da26ed0406830341a6af428f3d4ed4a5f752f6094dc49852bf75315d50f76827b42fda8e097ed4b0ea5c752c16105f28563c1a5a098ef1d4c5bfc1a5a177ee1d4c2b75b7120c52fed4c575415ba0c530626b22a4bcea5a773a6697f6c9c3e63ef67b085d0c1a86a8a96c54af2a582c20c430b21833fc3dde0bf56a7085915f952e6a90b518326cba561e7305ea85d9411ca08cb0f2f8267c3b7269f56d5485c642c3e0cb90bcc8af03cd5323310be18587db5521e5f0bb2a7c23b5530c010aea9a7d42eb21df1046a832e4150a1f190b838790410760ad1065d85a83f95361dd0bae6f2a615ba0853062985e8c3f4608630631857bd2f921d9f0472974ac2d462331048fb7f25be120d5eec54c5e3c109e5df7236f6a2a781120852e454c240c1a061f030b4989d042fd61feb040d8286c3ce6157305b9823cc101608ab04b58326c3f16098b0f3587dcc2f1ada8906008575415ba0c5305f2a4ca488be1fa3043185bfc17ead4e139e7a64242b19932984008300419fe0bf56a709cf3c126e158d0aba87bd43c8208210ac0822442c99b5298400830042baa0cdd056e8788c2f6a1ebf0adf83404110209dd05ee85cfc1a5a0d3f0bebb08a43dda17ed054782fd48bf60be52fe69adbce79eee51127689bb5a9c215b50f9a829142b1a176f0add876ec2fde1ef50b7a8776c2fb65ed30f2085af43b8e0a670ad382d9c2be2772d0ee1992b3845315d556048a5fcb46a17ef0522ac824151e0be50f0eaff23e85315bb0edd82eec2f7672a30b5e8776c2fb6083b051d87ec42d3209bb043d82dec19f615870ae387b1c2bf622811aa882e443be2379104146ff268bf65b6eefe4da7d42eb21df11d6a85994151a17870576878ec3f8d97c9843885c64ba9256f2e3e4c575417ca15d50f0e823d4e79e0b8d1760914c4b3ae162705b4896c3a793ee510b2764f2610021789066e822b54a9209810474833a415d216e90f67824bc2e5e17dd0fe7a1d256e92090357a4a7d242c1ed9c9288aab323b39315d50ff69b2d4108e16470eed878ec2bb616270efd8235d6d92338d04a7b3b243ce616cb2dca8593c2c8a484ee764c5a2c2b9641d53a6a6db262baa15e50f7282d3c3e9e0a9504b195be42b8a1e5506158cb34e9a9aac9a427826342fea1ff518508be942b7216c30f7d9d1fc2fb61791059d85d1c2d9a1fad0fe06b326faea08dd0f75827ac2bd61deb05f5879cc2ae60b730bb9823cc2d1615cb0b1582eac2f360d5b0f6d8fb641a160a2b05958346c2de6088b06358596c2c161eab3dea67d262baa0be57ba46bd2612ca16e50b07bdd263c3aab48dba4f2d2452fea65104b285b95f4a2160ec3a4c57543dda17ed0b07917ec17caab49b9e79b2d3969315d505e7af52506921eed0bf68583c8bf60be558d060d26bb22d5497dc86f5262baa09650b72823942c1e0b4f58d0821c554124530eaa4ce5cd30a2d851046b6952619baa98944a48277417bab6090bf685b955812c9499cb9ae023129315d5066e8214d37127ecd30a587bb51c12e78904c785e3c2b1e084f0fab823d570c275bf04238311c12ca0ab50b9a85794478a1ddb0bed85c3c2bb6087b050385d1c69ee1e436424a7124147ae8490ff58206c14a64dab0ab982dcc19d6274ace24c30043f121ebd05a18343d489209f90b6687c642d3ab848d224c30043f1217910fc8ae1263c8208290bf898173d09361dd25949cf2b90931789066e8214c2dbaf78939e5898c4819a257537f98255411920cd306488356cba561e7304059772bef13085305298258c51d64daaf3c4c575415ba0c5305f2ad424eb7edb898421987eb37131f0313a0898942fd61feb040d8286c3ce6157305b9823cc101616cb045587bac12360c9b066d82fcc19d6098b0bad87dccdd0215d50b49a382533120937059b87d5c17ca75beccc4de53ccd9e2570d4c4ec8256c12f6090f76a3825b1120903068187c0c4e8216930bf587fac10360a1b0f39855cc16e608f30405822ac12d60c9b0fc58262c3cd61f730bc6a2a25b5131f57654485d0cc99638a4e544f0a246c258a898aea82f956a12545f067f82fd4e79e1d8ce144c20042f1215d50bc78213ceb7e15e511e285c3c12aa1f570b1a942fc192a08c905ce8ab1489960923270a85603b11308532f3a9d334b4ee5fdb67b09387c2e869b090bc78213ceb7ec08984b288f15fe135d2b0b51b7c266f7a9f09840085e2410a60cd32f1d8356c16b60a210f39855cc2b02080b0b85835043ee216a90ee866c26180215d5056e8314c17cab5093adf8310c14860cff05fab5384e79e1e8d0f7aa84243c820ad104508587cfbf6c3611dec6d42618020add062987e8c10c616ff39e782fd5a9c21e8d4c84c7bd4c3921e410eed857c42b760aed137682f1c52ea3bf4d084c300415ba0c530521833fc17ead4e10fe6879042be27dfac704ddbec2d1df609e50496c4b6c1315d50bda87afc2b7e173f054782f943c3a73cf365a914c4b3aeaa0985b49ac2b94130d030f81ab024dd01b2098bf685b95f812297f068187c0d58122624fe04f10241a061f035604b71c48e69ac098400833742f6a1fb5063a87afc2b7e0d010440a202388130cdd3f8582f75701308dd0ef59c8d42ee686510f4d85a8b1013090333b97c026145a162d049685f5c126edff1046b8575540e20be50fab77fc62fda16e5046b85e25b722dc716138ba5c5ecc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8650532a0ae614061dd8fe5cc7bb43bda09ed5a5c826dc3f0af4b9702ca1763e973162d425c6d2e71c12c7d90626858b50972e8b90bd7612e63f0a16832a549d33455b25fdaf45cc57550fb245cb2d3b9d334bcea5fdb67b098fbc9c3e2ad90f218350c2e86166f04b78243c195e086f05faa54e532720b35045a85ad4136a0b691dfab538410f60c7b053d859ec3bb617db041d828ec2d760c070ec382a1c100efd39511c87abbfa730c010ef8938243f6208710f2083144168a16f9043287b643f7195398eea82f5486ee5d2b0f3985a8c2fd60d5b30ba664e61002e639055788cc42d460c9b2e95879cc12ca176504658572c474a26ed0f57876e42f3216210add877c41a0a15810eed8594412827434f31cc7e242baaa2390f57827943be208d5411c893b5a9c226ed140687ec42b76d4390eed8332499e5a239842985d95fe11823986008575413ca1df16a7089bb43c8215bb056887b643bb67434ea1cc20043f1215d504a085604144216214fec87abc13ca1df139e789bb49c12158d0add876ec10521ddb0bed876442b0e0b3b2f859597449c19fd9866e85d94bc765d2b0ff185a8c174a17c30f158b2841479a7d98ff187acb8fb3bbd943ecc7e14108a0ad6ddece1764145a092d75ecc20dd17b20c36e5ecd6bccf2158bd9847a87e242baa1f57051ba1184e79e0847062385ad4126a17350eed85f6df3b215db043d855ecd43a1fb10f4487bc410520b9114bb617668b9652dafcecc5eec14760a473b4a87a33d3b31e6904b4828d47c62bf990b458262c2b161eed04ae879cc16e608f3064d8206c11b683690feb9ced43ead8ed9860087e243fb2b799052087f442c621e310498834c415ce0ab70f3b82ddc2bee17f706078283c2f0215c9516cb4d8411eda2d98aea824352cb21db70bc2a2d643dda17ed0f9b82f942b1215bb0edd85eec3bb617db051d833ec2b0e1dc705138589c14ce15c705d3857ec148e2ec1706ca1d6412d21756f06cc575415ba0c53057b92544850208f56dac82a756532229f0b368778c17a6080d069a875f46aa20d13053261d662c5a08c32b1f85d5bb6b30add2140823d5653243b30b3662d677f32a95904b285b942eca08e50f9b831dc3f6e08ad0aeab01643c3a0af71aaa823d42b761dbb0eed85f6c2b0e16270ae38bb042cda796b114f8578c1a6a4a4905326a567b8e2f659582c87cdc115ac0590f0e82bdc6aaa08f50add85eec3bb60a3b0b138291c5d820b8d051682373ecb315d505f2ac1643e6d96598aea821e42c8a08ad552c8259417ca1f370f3485fb560b1aa59856ea916568b21eed0bf68d5542b7617bb0eed828ec3b8e16270afd8bb042b7209b9044c85af41406080d05766d1677f32c059057b823d5d0b1a4598aea85b9411ca1f370fdb878743b2a391ef42ce41641206b0590f9b87874453db0598babb4166125a67d4c82ce8165c0b3092d0bab68166a78e62f4e02cc58b4dd0253c72d896fe66186a0a357b308f8c3df3315d50b8c876542c4a36d50adc6de6781321d8505c285e14108a0a354f4c828b42c5a1e2d0feb824dc166e16d70f6b820dc186e0a37047aa7665bb32c39997608589dfb331ddb0423ae183bb33aac926df67666180215d5049a85cd570c2084706238591c3bb617db0f1d8576c2c4e0a070efd8bb0593321e410568b866393330add0f8c85e442d7209f9046c8875bc3330c01056e87904801a1f590b118a9d42d719e99869b87f5d2932090d494c87bb42fdaaa990aeaaea64126e1f57059bbe184d169ba998aea87bbc2bdee09906876aa662baa161f048fb8264161db299862987974f2f592998beba7264185e23410f75879cc2fd627417c4c6726611ce0b570eeb8235c115aca0929e36d2663bda17ed0f4765267b1321ded0f1fb42638933092f69b0829fbf13308ad29e36e266fa6a5456ec4cc200419bad0990fda821d43c7e56b9122f82c33a13308d769b0820dbc13345fb05f296dbb81330c010aea8337415ba08530f11879751c62090d4a0c87f74134615a30ed187d4c11a616570ffb876fc3ffed4197a0c82f95fc321eed39e7917eddca2bfc96a709adbc13de15b50f9a9dc5449da26ed069b856ec3b760bbb04b48776c2fb6083b0ee38299c2b4e0b670f63a046416fe0b2d0b488230c17ea158d0f7a85bd43c8216bd0ee1857c4c95a21513b966046611eadfa8ff0cdda2cbbe20903069b87874e79e6b6f4b0c82dfc11eadfa963e46586611ba15d504f5857ac3bd6157305b985dcc3d96165b0b0587a6c2b2617d50bb28239412be159f34fa9a85475aa16450f0f827bc2d2208c30ee882a8c3ff21778fa0cc7e3c3cd27690ea0cc24b41a6d94198400ba7a567d2a019480cba064150280194c0cc24b411cde81984008575501a2a0e90f408203d77d2c160c80cc579c116ea0e8d00cc325c3aeea0e8c00cc5e242baae7e905a4b3fa417ca1e1d49f473fa63dce1e690bf6927bc1a061f033a2b79fa62baa80d150748203ceb7ebbe984b282f942bca17370bdb879a42fdadcc12ba36cfa618ae0bf7507464fa707d208e74068a67a541d183e98bc48575412d2b9e905a48795cfd16bfc904058782c148a1e7304798285c2fd60d5b04cd89d04fce9b9e9c068bf5a533d3080f3adf7a7a62f1215d5042983474163a0c2f045f82afc3dfe1dff0f29a73a412fe162d5d7487bb42fda1d8f22fd82f95dca20aef0461858dc12d2169111a08fa941a062c6edd74c35743dd609eb0af5877ac3ce6157305b985dcc2fd61d9b0b2d87a6c4e821ea30b51822b41a863ac0ce74f83a43efe0d2d0b1b825a446821eeb04f5857ac3bd61e730ab982dcc2ee617eb0ecd8596c3d3627410f5185a8da1d2c7c90ec7743a62fda16e5206b783a6125a1636d074e0345fad21e6904b4830d47c62168b04c58562c3ce60b7304798326c103608db5db4828b412bab609046bbd98376d3a3690beb824dc11aef6610f76a38243eae15d505f2b9e25c752c160d1b4c5f5c11ae836993a094333fad308010aea83375e01293c973d48260411d2) (ReplayFast.packedGroup 6 0x92d0f1b7a0963dda09ed0bf6877b43c6e09690496bf714e535e0258bc48214d1db297c5068e85e5c3dee0c2f045f857fc18de1f850572858dc12d2ddc4cbe2fb7141a2e0a77046782d7c107e09af0fc285a0c15ca4738d5e2ff7144e8217eb040d8286c3ce60b7304798202c13161f731c177f716c95274cd156c77716125a38930bae7b71619ba085354e28568c3b4616570ffb879bc3f0a168305728264c18b61e730b458f8c5a8325df0d4e2c200419ba80050bda87ed418ea0c3d044b855dc16ee1ebf0adf83404110209dd05ee876bc3f0a16830572b1b143c7e1e2d0ef68fd4c8329c6c58429ac0143dda09ed0bf682a3c2fae09690496bb51411eaf74547a2bc315298a0a530fa187a543d463a35064d82a6c12c61e730ab98d0041a160b8b06488b84b298b08535462879cc11d60d5b1a008334cab4216950b598f34b518b0c9b0b519a7ec5335f0c5e7a28cf942d461ea32d90a831610a61df306ad8d00419a67d09064899084662a16aae7a2c7d0c86518f459a8f85dbbee8b0aa90b9f87e242baa0d2d5c308211c188e0a4739e78776c2fb60a3b0b5a824d413ca1de5043d85d1c2f76795d0bcf87c7c105234f705c885a743c8616ccf6a2c34fc74ba173f0bc48575417eab585059a822d42d6a09b505b48efd41ad2d4e1043d831ec14f6167b0eed85f6c10760a3b0b5d856ec180e1d8705438201de70a084967c29b4d42fde5b21042985e2c2c560d5b0f6d8334c2eaac0450b99b31143d4633af1b0682a6c2d361e9b0ab982dcc2ee61d9b0ba585aac11c616350b62834e4e91615d10bcc85ea412e2a044e622c790c1186176f7e9c85e7c2eba09eb0af582fac2ae60b7304798766c2cb61eab04c9858d411c60ac50ed28569412e217995022fda142b11c045e00287acc2f3e0be30ef89f4a4b292216d0ac473e162f120b9d0ed48fb643ce6080b04b58326c3ba20a4d1f4085a8c16221e430bb7a9e442df215f90fdc7ce173b0a16a361c28e1457b0a619104b570e1668021e730f75ba0137b0b3851169285d733b0b0c9b054d879cc2ae634010ab58e1436b0b17890429bf8143ce61df30bc58232c2b96162b06ad87b6c19a60b3340c282124152238510ab5855cc18160a9b3c2a9fdd3030b34011f6c82aa42eaa86850f5182a6c2ae6156b05267da163f120bb10fd8820a4fb920c7b0568b80130d0b15d50f218230c2ede1db9488285fbc188afd050f5a824d42e6a09e50ef285e7c3e3ec0050ff182f0d9e0a1ddb0b5d856ec3ef60c070423b22142b1a9f050f4485d7412e215eb05f58769416e608f30b2d87aac9b91c885860087bd42dea2803062882ec43d1209710af885ea43c8293051de082f6b3e0b0bb12bda87ec44a3dcf058fc48314c10f60d070533820a417a60bb10f4ea4c142f5209710f44876ec2fb6157b31fd832a414c60b1127e587743260b17890b2885aa4130a179923277f41618021f890aea82b7418a641536a7089bb42b761dbb0eed85f6c10f60a670abd8571c10520bd305d887e543d3a0ca96082876442d7a1e410af8b8413220b0d5114f27841615a215d93a1a704162dea1ee30f367f8162baa08530405834ac1156096b0f758326c7d0216a30f5185dbc3c8638517402980ec19a6a79105ad87d6c2bf20d5506a8855cc2ee616350ee88772c15961f150aca82c443b721f450f0285e643f32179f04f2877c44dc215bb0edd8776c2fb617fb04438561c140e1fb905a2add042df1e8058bc48232410a65e351bdea9e43600b2af30beb824b59291e0058b5085f6c1175c00584aaa9f63000b0801066eb4be411d20ce9057485ba42bce08b7055b87b3c125e172f0bee8313c3f0a168305729d22c1a960b4b0ba587d2c3ce6157305b985dcc2d16179b06ad857cc3d960a2b0505857ac2d361e5b1f18bd7e411ba8df984968235bebf317890f7685fb42c1ef9f90b169c34410925b08fcfcc575410a608d7049687a8c2d460bc3457c8294c2fa65b95061987f4c547a2de50b27857142eba0993052a82c942caa0b4f0ece96cac17c6094f0ef2821c4185250011376856ec3b761ddb0bed8221c6fee0987314062be610a60cd3065988e0ba5f308010bc4bc3e410220c110ff3b39443f0a16830486a606511f21eed04f685fb5c9f20c4d25b3a1763c9f315977c7c92d9c3ba208e6fc7cc202c3c161e73047985fac1ab6099b2866623e696ce454af87cc20042f129bb90fe8830c414621d7705fb8203c3c020a490f5bbbe443f0a1683057282435df721eed04f685fb42e6e219375bc833dd0bb20a2d0496a2f63d6f30c4d0b16979d416aebd790f5185a8c2e8608530bae956841966329506756f5e619ba0c9b054d85a6c13361e730ab982dcc11e61df30465858ac2cd608eb0bf587b2c2b56156b0ba58782c2dee178d05fab79e4118616910ee89fdd43c9a1775063e858e43bf2548aef3cc56dc3b72ac790bae8575419ba0add042985e742d660a530f999176c3b4a0d43043b828f42eea09e5137085df44e22164d39e7893b43b7616bd05db82c442fb616f5411c82cec2b1a1fb12b2e6b1e62baa0853059a822d42d6a09b505b48efd5a9c2087b063d829ec2cf61ddb0bed820ec147616bb06038761c150e08070bae85e742d660a530f999176c3b4a1e437e9c821dbdf7321937ddc6bee619ba169b05b985d2c2cb60d39049c82e4c3b26087d04fe8e60bf773454b049682d5bb7731e69068466ee7d3b2f6b90bf685b95a0b287d96e38ba5c5ecc2d9b95cdca36e415ae8eb905b982bac2d36175b60dcbfae440718db98bc48232415ae8eb905b985a6c2eb6feb9101c93fcc1611b9b98b4182b5bb3731f0b044582a2c3ce60b73047985fac1ab6169b675c646e62ce61e73064dbfae383731789042498a83fd7316730fb9879cc11e60c5b050da29839d73095b453063ae63ae64a38fb5cff2e52d7208ad602c65ae755721fed69b08c5fb8d731ddb04bd61ae61a961f4b0f3985dcc2fd60d5b49c86aae71572cab9c3ec9152b15730a2d0f16824b42eae8e0975ec78ae615ba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157305b9823cde6c9a25594ef82e5c182e5c8106969260479b208470f2185b0c3d861ddb1a7b99dfc122d9455856e8314da0aa0cbd0ae9a615412ded8558b41952a330ab1fd9742ac7c4d16ca9fa50bf6877b4fe02084ee82ac5755652ac81551ca825dc3fbe8b650bf6877b413da1eed064782b7d952a0be50bf0a32543dbe08f55dca8bb042c4eac650aef6ee57722a60a104058782c3ce608f30bf58356c133627413f3ab6453c72b087177cc68e57072ac3958f76a2d93072b99950f89a2d953f4a15d50bf6877b413daa19505f2822e43e6eb49917868576c3bb60847464a8263c9302158ecccac22b43e268b654fd2bea55432ac19568caec6942fda17e105c7686562fdaca94e0cac7f65bd2afe958bf6877b5e529de958aeab0584e142b49914ef85b842bc232d50ef6b3d84fb9215db0fb7baa542f7dfa958bf6b1265952a9a958bf085e3bd52b0b69635c9b823952b1ded464aa1763e52b60810f9b6ca5618020add0f74827a42bd21de90b5b85b3c3c5ef6e50f76822b5a92ab1e5464af3d844e82a1150bf5752562baa17cf6f8ab6c54149e17ed0ef68783c3b9e0be5047a85f85c12a8895848189d044ae21e4f0b229c2d3c12b15d514ef820bc3c9e355b0b229ec53be2b0965578abbc57a6c21dced78ac243411ea17ed42ec823943c1e174f043885f84105e5d493aae834b4b125db158aea9a454583254a9064185fac10364db912b8879cc16e61f150f27827cc1016091b064d9b334131617d132c78330c2ca20d51058882a8c1a9e0bc3062285a1450fe08f8dc8ac354503c9d91585f7938bcfc01e91584f39c204b901c91584058582c3ce617731f6c8f793222b1f010beeb5993422b1e7304058dab3022b1fd955e27f8573c2a57735b0abdd933c2bae150bf682a3b5c2b1f134fd2877b42fc21e3edb0ac79a412d20c350beba9857582a1fd90f1b82f5c16ae3e310b458262c3ce60b7306a58326c3ae6081b1ea89922c3d465eb50f5088b4c19ce9fa50fab8c1fce769ac1585eb878dda6c2e4152a8087c4c19ce9fa4f20ac575413ce1f37042785e3c121e1e8f3450b01942fca9fa4e40ac300415ba17b5053a859d43cea16970ebb85ddc11be16bf349da2d943ddae9e50fecbe794127e93e53f6691ad4ee6a3d512b4a82dcc3ce60a1b04c5857ac11e67c570fb9880e43fae25717a326cf97e972d3e584f6a176327cba3e555e287f5b47cb0b3f0feb87cfc1a5a85e504818f5446e2a168d0bf58211c3ce61ddb040587bac198e0bd10b289ca030bcbd9e52a547e79617da61156cf2c5a3c3d4276faf4f2c2ebd23ca0c090ef6b4794127db1e5d6b0b9583a3cb17e14704647962fda168ef0f2c57542c8a3be4e0f2f416417ad81e58aef90a049c5e0beeef72e7e959eca17e14772b35955ec98ee5e6b28279bedcb0c010aea82b742c821ee904f4877a42fce16b70b67878bd11ca94e558b08773d9aca1e0f05f282875e9ca090304568a3fcdbea17cf041785d3c11ea0d2d043897524eaba5892fa72c7ae42df6577b0afd65396149ea0650f078335d578a98e5317a8c1e4a95198e59ea88dc544ae2b46532ed623963d42d0e57db28293ba1cbb1610ee78335c2fc21e0f0b7299f53fecb0845066b82f5c19ce1e377bb26bd96171ebb64e7b2c31fdeec98f658f419515beecb0cdd5db2b2ae417ba1daf0fc282b942d06c948fdb2fb194c951bb658fecb65943e26e0250f50a359516cb6e8176b27cd96101616cb045587bac12360c9b066d82fcc19d6098b6eb2c5d6c3ee69988f6b2c22b451fe614ae6b2c9894fd998d658400834041102e56522a9a18c3cacb1e3f0bf085f5c151e16e5304a6e5968aa6f790ecb2c5e14108a1f13701287a842fae91650456b016540b19165854185c8c9d2a33c4e0b2c200419ba09810bb4823a419d20be7045b8333c3e0217dd296ab599754cafa650627bf1943d42168332547e997f8ca9a650bf68583b34cb17e10ef68573b54cbbc650627bf1943d42e2650bf0b09942b9de2658b0785b94d929c265854199f4411b9fc658f89a7e9378cb1f8546fc82b948721ec6595128f54358cb1ddb04238d56b18cb3a5d79c27d197578a5e4eda32c320c7aa20c390bf587fac10360a1b2280879cc2ae60b7304798202c12360c9b2bdc833ac13161f731c179153b40cb72f33f66701963dce1d8f044782a3c2c1ec160cfd2c7e242baa0c537012824742e3a1f1d044e832743f2e09f70efb828bc3bbe0cbf0b5f827fc17fe17ff0b69ac695934a0a6f0ff6a96942fda0b8f05f2af694108a1e36ded2f4695ad4a176504728bb042cbe1e9f0b13877c410e21ddb0add856234b4b15d55fccba69417ca08ad602ca4c942afde9a585c785b956d49c9a58fc285a0c15ca8424d8d2f4d8418fdd1a5c2528240c2d0627410541829bc10360c7f05b98262c7c621fed6b5282e3c2fdab6a5e82c878dbad4b15d505f2823fc17ea9aa50eed9024c3deabc250ac666a962baa0add0add85bec108e158d0b7a87bd5b94a16bd6a52ac5041372087104da82e23b94b0c010f1382c9c2fb61e3b05e3858ec459a08ecea52c300415ba16d905018cc943c8184a58aeaa109414ded4257a12827b42fda1ded05c7831fc17ca1e3704b4824b5264a157f2d3bbe3e4e99a63ef2f3a9387ca07616ef047f85d0cba560d430b2282fd42d462331050fa88e42cbe1df10bac823b43b8e0bc70eed85f6c2df61e2714e064c962baa0add047aaf095f44aee250ac682034181a892504dabe4943bb61627204985af43f6216990536856e4543215c6fc92c2b742df609c70ed3856e418da7b0b18bb6249615ba41532bfa85af43f62409339518776c4dc216fb04e3a98843afa0c6cf712cbb0482a62ec105468589c3c4e1ddb0bed8271c178e0a6d0f84823b3f44b0c010f1187a34171a0c0d176082e0c2c4e0b270eed878ec168e09a70b1d823343e9a38270ae16f096108e0c470eed85f6c812615c70fd8829b3e84bbf994c129d92ba84b1eed5fcc9d92c3c5a1fed063f610963fb2e8255fcc9152d304b) (ReplayFast.packedGroup 6 0x6e2f4200823942e3dbf0d93a087c0c2d267cc50bf587fac10360a1b0f39855cc16e608f3040585b2c1156091b064d8336c17e60ceb6eb26ac361186563ee586c5e25e9ea0b6f2427b8e542e3e08e57d0682fbd1c1a27410f8182a4cf98a17eb0ff58206c18361e730ab982dcc2ee6080b04858212c1856096b0f758246c19361dcb06758332c3cd6082b1c96876e4f29e15df0bc682fd42b1a15751c28823249c9e42152b2782a5446618e0dbf00979d4b4ee74cd270f85d0c1a865d2b119885a8bf41bf4f5143a85bec13f61ddb041d8576c3d8e77155106834b411ea64ef27a3688363c461e5d7a7a82cb417ea9868ee06ffd9516c99c0d849682f5bd81b084505eb6b03610e2171ee606dfb347aa20a1b047987dcc4072dc7505eb69036ce520b46e206f71d42fad840d854b8273c3ebe9e156006660363e821774f406c5fb4b141a80d8af3b0593901b0801480682a059fd208450473640377fea1fd9655cb0036152e1577065fbdd937febcff5054b855dc197ebb650ed773fd799eac81569faa5fd42dce8b64cbfac20042f12f4f5655cacfd43fa208310618827dc101e17373adf82595b372dbb8d9fac7c4dbdc9d3f584cb87ddd9ec9e3f58486ab7d347eb1e69051a87b9c2d1e160f04478763c3c1eb614d6fae9bd5bdeaf9f552fab9bd4121e1daf0627ae2634beb176905678273d62c1f9f58fc2bc7d42ed21de7065b82b3c139ea0650f077c7d772ca0801066ea3d9411d20ce90af382f9c116e08cf488a77bd617da1ee70b9b82a3c3c1ee6f5048787e14a82a0d610fab79bd63fb2baf4d37ac30bc117e42c165ba8763b75ebe2f55a4c83375b9ea17b5061e8225c152e1577065fb6595fc29e2f5868b879dc2ebe1ddf0eeb82114d3addcf58400ab3d41902b160d67af059562c1ccf5842282d5dfec9f4f5856e8314c2e7a1f3d0ee98315c14ae092f0bef87bfc3ffe2db1647a82114126dc8f5db0a87c4d3f4a1ea161ba824db21eb085361ba85e5c10ae1ef70617858bc17be08bf0aff8794c46821eeb04f5857ac3bd61e730ab982dcc2ee617eb0ecd8596c3d366915063787c4d16e9cb7585f69515b16eb9fa5486889d042fc216a30f51b43a43b1dc375840085e257cea0c81054087f843bce0b170b2b82c042c927e8b04058282c2c161e0b0f3982dcc2ee608f305d5823ac2fd60c6b0ef58266dfcea1e970f89a7e9483722ff1129a82b946125fe7594668c5037ceb0cdd0429a29d43fba083d04698255c3fee0c0f0f97828fc17fe5df10b41879bc3e269fa5791885f843f1e17ed0b729e45314eb0801066eb71d4130217690474833a417ce08b704678333d2229dc75da3a829dc3cee0b5f0eefb615501a209aeda3ac20042f12edb50f4087f44106216e7065b859dc3aee09f705fb8203c2e020a49217785cddfb6a1fd977c885a0c15ca454b04f682434583230930f7682f442fa285d90b48a4ed416e6174b040d824e5976a1f510ef982fcc3ce61573064d82d6ca199cbb5866e8201418b274c91941828f3276b17f30b4d85d6c3ea2cd610b517f6d62baa1eb705f2b05853ea1edb5cc6ab7b552d6aceb562dabdb95cb6ad8550527796d62baa0be53ea4716d7902ac3950aeab7ad42fca0be545b2ad2642fda0c8f042785e3c3e6ea4354fd2975648d922f0d0aed9febc2b1ddeb5c5b285fb43bdaa43569f273ad7ed6aa9d5040b7dad62baa0be536e4a2d932d6b0c010fc4aa2d43f0208410f088344414ae0d5704568575415ba8b6536e485fb43bdaa4350f768265d33aa1d970bf0b34d453be0c1705cb8591417eab86106968211c2c8e1ddb0f1d8331c2c4e1dfb0fe68bb041372e1e5060185af3516bc395056e8314d8e6a08bd065e8274c2ba60a0f742a85e24a82a6915408a952a43cfe081b0bbf8240c9f0216ff05b992f3c131647d5042771cd71a6a09770b678237c3fbea9d50ad78575516ca17ed0ef6a90d4191e0adf0f6f85f859a6a29df05b78577c2c8ab86104238c704909dcd358b49a69531a6b17890fc48314c115a8a350b8e832743bee1e2f0b5f827fd346a5415348aa045418fe17eb040d895c42afe08ff0f3982dcc2dde08f506968202c131617d1046482c44c74208cd05c782d1c2e8e1f470eed85f6c107615db0b138311c2e7623cecd1ac29bc3e268b6568caa7e93146b0c010aea82b75106a1ee904f4bdb942fda1ded4cea8783c3b9e17e1521a85f3dc86a29df0f27820bc2c8a7b155c30790d7112a15d4d21ac5e24633eb035285f89d042e86081b1e6682dcc132a351ac41af20543e269034d81afe3e4b4ee503ac81ae2d953f4aa9d57f4aa7f558932166f0bf6a6a533fab15d5062985fb43bda99d560b087a3ce14232d50b708578453be15db05ed87f6c3edecf610fdf8776c2fb6083b0b2285efc12f60c070bbd82f1c14f61ffb0f338efd4dc127aed3ee4b9d8410ba30a16ab0858343fde1fb90b76b0d843c2617d105e982c4410aa2ececceae17648b96cf60d4eada455022a54a90bf587fac4ae20c830f39855cc3dd6091b064d833acca9dded58400833742f6a1fb5063a82a5c16ee09cf0faf832fc2b7e0d01044082f75fc2af7650ed787bb413dab55504b2857542fda16830547827943bca179f0f8fa5354192a8c65069f8d3dd1e8a2b8113af87d0c1a966f150f39a831329ab178904648d0043ce60d4b0f758ae0518ca46cccc6ac5e242baa0cdd04298314c1552084942aa85ed4152e0b7704e787d7c197e1ebf0adf82f75fc2af7650ed787bb56aaa09650b5a85cd43e269fa50bf6877b42d060a8f0f1f8279415123a490ef087b842f3e15db0fed9f7243caa1ddb041d89ef412f61e6705998294c17a61e9d065482c45922a17d0daaac7c4d3f4a17ed057285a0c67c60a8ec2aac30043f1294550fc0821042c220d1105e485f2414ae0d570aeaa2d942fda1ded04f687bb4db920997654a85f843fb20be5464a8765dccaa2ec10b13bf664172de655c32a8765c11eada54c32ac23942d2629df748a7695744aa9a5593a087c0c2fd61feb040d8286c3ce6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x815066787d7c17be0a3f69f29d92b9bdbdced040a82c5c2cee0ccf0faf82f7c147efced45c6824352dda092d487a87a8503da15af156cb1bb5022a3715103c98bd43dda09ed296d607b7b9da0815058b87c5c2cee0ccf0b6787d7c11be0bdf051f858fdcdd996ed85ebb73b3cddbd38d0f76b70338ddbdced040a82c5c2cee0ccf0faf82f7c147ecc0ce576f73b4102a0b170b3b8333c3ebe0bdf051f85a0d265ac7acfe76f73b412d20bd6ee76fd3b42c5e1f2f5396b753412d20cd6fa76c30043f1287ad042087f842c221e110488834442f9216e705f385c5c152e085704ab8355d4e5a0ce704b4824b521ea1ea165c682004121a8fad04f3a2d9413da1eed5636bb1b578da1fd968b68324c15261f03068189d042d267cc50bf587fac10360c1b0f39855cc16e6177306798202c1216084b0615826ac12d61eeb0fc58276c3cd6082b5f86aac342f1ae9151c96b15b5301a3850e2b6cea049c9e5a532b2782f14152a0d451b0982e743d6644cb0491950fba2dbc66d0ecb823d4172e0c537a7a8e77c17ea0d2d04238311c79b232190eed85f6c198e0a670ba385f356f5a08cce336c5754b4ee63ef3a66979d49c3e0c17748a85d0c1a8616450472974ac2d460bc311988585d44723b45048b6f1b6102e45cb7ee294b6bd8db09037a366b1b612caf6b57e968205be8db15d57a7a82e5ddf5a81152d3b98fbce99a5e7563969387c102e0c170f2185d0c5d8216454a9c8589c3bb615bb060385be43e2a08b50eca858d44dc253bef7d6fd3d43b2ec399296d63eb618126dc964066deb612661fb305e965eb63cd20c356196a98538f5b203967e661eb7175a0c970f6785d7c157e1dbf5396964ed90298badd1d6b8eb41a6e09690496aeab3c75b0845069b68eb7955a972d7756878b4125a8df90473858dc3bae0b575ad6879a43eadb5ad8f89a7e943d421e3768d6825942fae17577a7a82cdc3eae083741969528415ae15db2eac901fba35b17d75596b06b43fb2beace0d6c5d5c166edead041b6fab74c5a0836ef56fd3d582c20ad6f756e8fd5465afaad040083374130208e906748579c116e08cf0617a4453f55bdaad5d56eb4b521e9daad8b1b87d5c3bae17ed640672ab618121f134fd287a852e5a0801066eb52b4130208e906748579c116e08cf061787c042fba8df96b32825a411add4adfc568225c16be08bf2bb9ad8558819f8adec56adcb42c6dd8ade056878b4125a550b19e2954043bae0b570473878dd565ac32d5316702b7ee5a1dd705ab8239c3c6eab2d684cad8542fc2a62d171a7dcb612d290f4db96c25a4125a90f4cb96c21142c6ea72d851ab41338e5b08ab0b55879cc2ee617eb06ad87a6ca199ab2d8f8982b942dca9fa569b095405c829932d8eb98c4c52371a32d8f16b8fd3865b095d5fcc60cb62d06cfccfe96f34b54c5a1e370496b71d55a5b1ea17e32734b618021f890aea858443c22091106888339c125a81156e3a82e5c3b2e3715156c834b42ce61d730fb9881e43ce60b7304798305c1936175b050d85a8c3d467e7505e18790c2c2e0c4514cd8a8f411ea0a555206833334c5b15d50f89b4be42d061ea12a54828b42c5a092d061b828dc3fae0b370babb3f343eae48a155e6877842bb60bdb0fed85ad4126a09e50ef2832243bb617db041d8575c13ae097b0bbd829ec9d920d4b05a585d2c3ce6157305b98232c2b960d5b0f6582aac901616d70edcbb3343dae6e09322e87e642caa16510f0273f36100217ed475cb66e55f7286b905b985c2416120939069c85d6c2d820b217f5c85603579b1f57245087b843bc215db05ed87f6c1876163b0eed85f6c10760a3b0f1d856ec12f61f7b060387a1c108e0b470bbd82bec3b0e0bc7053d87fec2d0e0b271dfa885fdf99a08796f6682aac16e6174b049c834e417eac2cd0ff482065d59a25110aeb77b362f120bf535df89e05859aeacd0aebb2f643dae9acd061482ec5759a57f33a499dfcb759b15d505ca85893359b93610fc47ab363f120add0ef88262417620829042eb33342ddad561415c70b36168a5e810ba27f337e9ea16d77a6687ee5d99b1f893704a4d83999b15d5066a9e24be99b17890fc482b75e9ea08f537049aefc17ea7aed0414826241552085d0598821c42ddad56104768275c168a57b50bfe87b5c2b5a16bd0f5e85b0c2d9a0b1141a6a1d342c6a08ab0655879cc2ae6168b05c5824a41191874d8bc4857543e2a0c95054a833e411922331069a87a2cc8bae2b90ab9859442bae1dcb1b3a60d3614aa1655715c8575bba9b0c01056e85da43dd209e90ef48779c2fce0cb70b5b82b3c139e1e2f58a68293dde2a090d54a6824b419ada94dfb7287bb4fa920c0959f26c5362baa1fd9778a824353c9a096505f2b96d43c1ed059066b679362baaa64d0f278591419ae092d487abdb943d421eed5c26699362baa0cd70496a43d5edca1ea10f76ae134136a0a4506a79f52418123c39558685f3d7e1a08f5103c898c4819ac36115588326c15361e730ab9877cc3d96082f3717834b4b12608e505d89d5742e9db84d865c85bec2bf61ddb051d821ec2f7617ed2dbd8783ba09b1f8504228335c2eae1dd75fc6a37e55019bf8dd7c68225c3b5e577342066be3619ce08e77e32a1f643fae0b3705abb4265e9ea090d2a50975642bb61ddb0423ba034d77eff64e5c6fce35171bd361056f7ce37a6c209977e3274e363f121fd961c687725f8c9c38d8fc48314df8ca1fc9040a82454162a1715058b859dc199e1f5f05ef87b243da69c0d0600857543c46f4f56e06877b42fda09ed056f8323c17ae08456e3abea3417062ec10b139054c3bb609b50b5d8301c108e09a7534682dbd8d1a0c4d04e185be4743e0cf8d346eac358d1b1edf5c308577bf51b15d54a46826d4148a164505f782dbc7872ab0d5f8687b7c819a207913188aac586c20c9b054d879cc2ae61df30f658577cdc5e0d2d3d45823955819948dfa7ab2c347872ab0d5f869033440f226316c8abd3d45562c361064d82a6c3ce615730ef987b2cfc02) (ReplayFast.packedGroup 2 0xdced7606b73b4102a0b170b3b8333c2d9e1f5f046f82f7c147ecded04b2b007412d297ace00ec5755b9da0815058b859dc199e1f5f05ef828fd171a090d63f6856bc17ca0c8f0bf6b07938fdb1fd90b41b6fb42fdacaecedf6f73b4191e0a1d6e7682054162e1677066787d7c17be0a3f7a5ca7035b9da))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 78, 86, 92, 97, 106, 113, 121, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h78, h86, h92, h97, h106, h113, h121, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107
