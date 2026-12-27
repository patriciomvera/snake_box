import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 48930482233367))) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047)))) (.fork (.fork (leaf 56628540137479) (leaf 127550160291364786691915910)) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64324987412517) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 48933166964745) (leaf 48933166948361)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 61028331806791) (leaf 61029271347279))) (.fork (leaf 52232238784527) (.fork (leaf 61028331806735) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 46734814781461) (leaf 48933972254741))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 52232775720983)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415255) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 141302345490649))) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345441489)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456441))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615675) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4227361)))) (.fork (.fork (leaf 4292897) (leaf 4325665)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424121)) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 38387613732))) (.fork (leaf 38521847846) (.fork (leaf 38790381618) (leaf 39058980934)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 40267268206) (.fork (leaf 5374525) (leaf 5456447)))) (.fork (.fork (leaf 44834103871) (.fork (leaf 5538459) (leaf 5554845))) (.fork (leaf 46176444995) (.fork (leaf 5636775) (leaf 5718705))))) (.fork (.fork (.fork (leaf 47653020231) (leaf 5898951)) (.fork (leaf 5980881) (.fork (leaf 49800766029) (leaf 50606170703)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x54b23ffcb81e899a073f83adc1e1c0791479383cbada1c1261152c8fff2e02211a0127c073c075b03b691dbc0772b6870fff2deb2296c0e8a0e8e03b101e200f7007b907bf81f010f840f8603e281f18b7e6560c1eef0a9642bd0281c0cf00608052796f71acfa588b03df216c81ef4ce10189816f8869ac88fe65730d2f434d219f00d0006bc03663184854ba1de10b7409972bb436b0a72dc2a59b71685ae2de8a39fadbbc1265b79a84aa03a4db368200a1265152c8fff2ddb2105009500e7703b283b6d1dbe0ee62ddc215e80b7205ba03aca19e00a500a07030459ce8767a1826ac0d6cb4152c8fff2dd7a3e790fa407d5b6870a9647ff96e38b75286262da18fd6854b23ffcb74807e903e75b32854b36d64b6685b932dccb6e741dfd6cbeb65e8a9643f60281ed5f42a59238c5b1647dba1e050b736aba0b74560c03ec83edc0c115efe0c1807d007ed5b3782eb23ffcb6965b7b42f4817a80c18075403b801f401fb407ea6d9483bfdb65e58450fb55b7943c85b2d854b36dd51e2c0f2fb6555b7143b283b7c1dcd6cde1ffe5b6503f483f580f9c0f9e2d9481df9b65e0fff2bb8a11143ec41005b6b6882703a483ab8af42db5c43049671474bd6d0873dc2a59b6b08fa7b6870a9642eb36d3517ac062603f60281cb562860907dbb6716da64471ad8b56d083c0c2a591ffe0446073b839f80ea08ea603ab0281ed8b42a591ffe5b2943a481d941e2c0f9a03e721f401f4e0a07b5a35b32152d0754030457a1854b23e3ed9841820140f6ac6140f6c2e152c8a07b5750a9647e70281ed8dc281ed90447181ffe5b202d9096ad90c180ea7076fdb1f87e75b1b83ca564c87c381f440fd85abe0fd30fff074f81db00fca87e82d85a3a781dae0f1f07cd03e6c0fcc0fcf2d58a1824b55e2a5a0800db06420603c980f2d6ada0baa86506d6aa2ef8189c0c4f03aa81dc41f1c07d42d7d158307db42a590af406782d73216b80b7405b607dfa1e011f8e8528064ba1b291b34867c0341033dc1a3c068e18983dd8abb42219c35a00608064b21b291b34867c0341033dc1a3c068e2d6c011143c0558d41f8e8b37b11704006d68a10280ea56ada152e85d56d5ca2eec0edc0f8703e896af81dfc89972b0601f650b74576859dfa1b591b5c07340803b90eab0601f65b5685aae152d0609b56304006d5aa205c0c116ac60c116aca0b725617aed15ab0152d5aaab5570a4fb55b0678b4f50678b24f0a96433c59f6822f5aa7824ca12a81cff60de2e700a9647ff96a6108d00764076b83b691dbc560c076722cdcb38a5a74452707588200a12651ffe5a88420a012a01cee0eb7076da1dc0ac180ecf6ce281d65152c8a4eb3ed065147ff96a090cbc07ea459b5a7687ff969dd1d3c0f1f07cd81f950fd0560c07d7b64a5aee9649eb4ea18a0b4e90b36b3eb0fff2d34169750eb4078a03c8a3c9cac180f176ce281924b24e1dd208008fff020401d200ea08ea6032495830b24e56166ce28e7aad2da1d92cfb4100109308a96454ba3ffcb40285ae224291d900c9259f46cfb211a408d408d6046b81d841db48ede03b90201c0934588b0266016e80ed4876843ac2919961a642c5604622a7c0d948d964433819f019f60d3706b781af01b3606d20342834e80d6c089e248302a5d0baada0f03af213a80a0a1b8d12c209608b4141e28436f2369c0dd45a1a5a410cdfc2f0c2a5d0ca2d4d86d08229d80a780eba43302cc300cd8412a48c03afe0ca08c3b2717018894ef632be1b4c86d646d3836b80dbc446213ef81d79b3bc3aea1ffe59f643b083b691dbc07722b06167d1aed084452bbd07588324d9f282cd563483249584c1ffe59da455f01d940f740f9a03e721f401f4e59e442bd1679516cc1f2a165cc45a0f90d9c5059b9622c0ef4b9131f2f59db4365219f2aae4781832855830b3a48fff03b303e790fa407c96c93d857ace721db01f9c5927b2530fff2ce1a3b6d0ee00ecf459b967140eb2d82cb09f05ba0222d76887ff966f80fb407d86c93d58087ff966dda972598d477fa1fa90b7561160baa86506cce10afc8ec859a46cd323f190b6c58465a748489871fac5b62228160d88ee110b2b24e4e43b30d0fff03f503f5c0f8207e26c9381df90b7158de1ffe05ae2bb6166500fd40fd72b1b9649c3bf56648b0895da2088a598e2c9381e06c20547b077fc2d18b2f886082cc3a16b816bf6406b30658406bb4211143c0c16e894c2878103bc926689c7c33c8b0550fff07eb81f040efc86082b1ba16b8857e0fbb6162b26680d948d9646cba1b310cf80cfb067f01a001a7e06bc06cd81ad80d7406c006ab81a688bfe8400424c217551ffe594e04e73650d109c5843420c0106809c405e1462f899a90b44a6c404ad05c1820021755083204e6040d2213cb28889af02f0a31e987cc283ac974100109308a9642eaa19411ffe09ce44271610d0830041a02710178518be266a461301689195e85c142a1012c0553c1001083204e6040d2109a2fc41fa0b0b23ebe152c891702941647d1d3c0f1f03f3159c07dd417551ffe591742ef01d481f0e07ec2b1907e98200217551ffe590944cd83c3c0f140791479703c5d0c100b37271ab622eb6ac3ffcb20c0750a70d06082c8013ac8b07e85ae03f05840820021261152c888e0447811200e8c074803ab03a599bea85962c78a13189cb53c86152e84cc2c4583a6d0b6447642c67a15689c94874c454b21755858a86ca433e034fc0d4c06bc06cd963590a9c586f4239026bc0bc288fe027132e4ac688283811fc18fd427345f88239023fa3bed62880e98b0d32162a1b291b2c8d97433e033ec19fc0d3f035301af01b360d3a06ab96294b156382e42eaa1424141c08fe031f063f58bf0d64e272401388146e84de027303a193f6405e1453fa09c854b22a5d326485050743359610e8c2a590a9c0a9fb113086703a630b150d948d964366219f019f60680069f81a980d780d4706c381a68139ed86d050702a5911fc063e0c7ea153851bc16d89c295da2152ec2c54365236590d98867c067d81a001a760d3f035301af01b360d3a06a38361c0d34585a0743214146d6610072c352219c139ed86d0507023f881b411c80c6235cf7d4525841c17219410a120a0e2c30096c50cc20caf431f4e48854ba29d89c8e07416157213584efc30ed23243a781daf614a0e94076603ea9597d0b743bda1ffe076c2bb987e58200a12651ffe041404a7812a01db68ee7276e0ecf877fa11149c0d482a0800881a4c5c087fab2fd678a01015255b076ceb20fc157bf42bd160b0acbf59ca0ea95e861b368d9e46cfa19f019fc0682068b834bc0cfc06917bc556702a5ca465854b3390d94c286780d680281c9c2030d30f0690b150d948d964366219f019f60680069b81a980d780d9b0369034e80da2069a2c07a62719c646436af9210072c03960241ddc8c3ba3cd09ef027558068433c5ff92c10961088c48dae036b01c083c5086de46df2369c0daa06ea038881be00e2857cc0777a2a5d0ca285862bf615361a9a80534029e153683bb42a59152e86504557917fd0c7c57e30657a150ab31418b8afbc861403bb2229ebe9c10010baa862263a7030d8327ec7a802f0a139810348568273b05d54309030989c3085e144d3813884e74142448c08a2614b50e66439a21cd91b4e0dae036d01b780dac0dda1c80d381854b35ed80f9207da07d781e301d2c0a072bd8d672a200a2a590a08059826facdfc82d715eb50f8455811eef11c6054b35e881d9c07d9074b15e95a3e21f5a152c979a033c55c2822f44858200a3ffc104c0827022301cf01d1c0751475383ab8af0685ae2bc9a15eaac0c2a591d2e85b602dd01d391cf68e9a433c014a0858a9e0d2708036690d04068e18985635854b2281cac180e976bb422a590cf00a4f0222d722854ba2cdc09984e142481a16c83b5416e6b3c43bed0b7559e21ffe07ea07eb81f94aea81f621ffe07c143e203e3eb6a42a590ca28fff2baa2189819760756075781dc81dce0f2e03e303e9c0fd80fd76baba1412b0842a5d166e04cc9b850fff02cd15d391d1c076229be07c0854ba17551ffe574345df02efc0eaa0eae077303e38acca3f5a1ffe573e475383b7ca6f81fa6152c86782b670471808028499454ba3ffcadb88412022301128112c0897025481cf01cfe074903a8a1038103e04a2025215c290a420ab6055b95c84ae0e39ee152e8651452b014a408ca86de46df236fd0dc08da7036a836b80db00dc7073301b881b9e072002ea22e9d08f405c20cdb0496854b35c15149c060827590e9a854ba39ed132e0a96454ba194508cac024036f236f91b7e86e046d381b541b5c06d80527818200df40e6603710373c0e1207200497a1751174e8e9a423d217080cc0867402e48339c0abc874e44ff829d816be0e8768c7874287ff95b44adac0eda076d81e46b54c19269b3416c83c741d841e1e07baacf10fff073b94df03a841001152e8fff028081570157456c2420481028088c07506b5d0a96824ca2a591ffe56b744a703adc0eca0edb43248293c0c11418a080085d547ff95a10ad58899b0267039fc1e1e07914304509d87ff95a9c0ea207c103e7567b8200a1265a6f8844a044b012a40e920a96454ba1945149e060802828141808c88e8743a121b790dc08da7036c039980e400ba742ea23a690b840660461d819b00b9254c803a72fa7094e70b1608008fff040b0205c0e780761270a8eda87ff82cdc3e042a5935a00678a975567247d7b59d00b334db60b32512baca5566e6b3787bc83044eb28324d60d8b9c02cd8acc8d667054ba13300c115862152ece6102664e15ab30b585e9b6c31fe6ff419240c11570a1ffe0f7607cd83e79152eb4f302665657829c54c2a23f236b81c3e0e4e0324c7ce824ca19450b780b7aa25d08fe031f10be87ff81d000f24879503cc02a59ac768608052782a590cf0560c03c6216e80b6c07756a5c8f1e859b01924ac1853660f19059a0222d4ba8913560f87ff958303ec42a590baa8650460d0306c0fa20baf05db019e0ac180608031121f6592f406c44363216649e42867c067f016b80b740cf7068f034687bc43bfa931d240e0b3339860800840a2b060e9682002205cac183b3a0c1147b60b643ed1124d0b37a6cd057a020022a59152e85d547ff819240cf00c0f2af322668133604ce04cf0267c0e7c0e7f03ad03adc1e1c0f0f03c503c7c0f228f26079381e581e5c04cc054b357a40ee8852802da82cb9c7744718152caeb59c7705d5432835765189c0c4f032b01d540ee255dc1759c485854b214100b315342abac845e1748c485aae195718ab9255cf422f1121516cc3eea1ffe55c203a81572860f11216ab7e2a5a1ffe0f7f2ae107c087ff83b5cab843b6a08bd382a152ed580426655be82824e16aadb2296c152c8f7b45b3110050a080598ab3b11c62ad6039e80f020e7b077f81d64ab04490345b3077caad415699ab028b660ed3558145b30e9aaac49565cab42876403dcd596aacfa1e22acd556591d6d566a152c8a4f021f38bc822f112150b5d5632165d37d6ab24ce162242a2d987cb42cb8ab0285ae05b31272c1e3655832481b5486715c1d580ee407c60597137dc9b5910069b8d10060b5c045e88030a97476703a581dee87da076781e300f920fb703de03a5c1eee0997054b2281c152c8a976aada2ae80a0a050603d423ced149e556342d7126fd6ad688c6aa4949036530b390d858a86ca433e0366c0da538ca09328a976a96154f9156e100747332399d0e68873646d381b541b5c06da036f01b981b7606d606ed0d5ac905685ae05cf82339371a38d7045da25bc09426b82aa6c1ad02a9d216ba23e5240d94c2ce4352f442c5854ba148414ac07b26a98097a1f65c16b894c088671b2a45f682cb1547d0b5c55212a91a14849402b56b4f42b0579a44add8a3bd4401d9bf327b2152cc90345b7929859c868a4f215f90b1561a606ca46cb21b310cf80cfb0340034dc0d780d9b069d0351c0d3455064803a1cd16ec50d2e152c8a976a7fa29580f64c5ff431f54f7854b317fd0c7c086721a590bfca9e407b25f640273971f4853605372c0c854ba19450a123e9d03d4213a888c4a58206d701b58a6fa86de46df2369c0daa06ea038881c500b0c54d4079db53610a68053c0330219b0c60c12654b629e1212dc8957854ba229c14ec43c04b632eb3032521b291b2e9aca433e033f810ed37ea0ca08cf7433f219f019fc06c485bd0a96432822a9d150e0caf430a01889318641fe0c9352e2a80951bea7f654946a4901820080285d647ff95289a952549503bf2b814125ccad01702ca9e87ff9299113de54a303bf333cc7ddcb81655f43ffca92a077e6a0694f091b4c86d646d3836b80dbc06e103730375e9e8c3ffe9c243ffca9081f8a152e8fff2202a26580dd48dd743bf2369c1b5c070e036b0391c72368c07a7090a9747ff81820a8ea855c2a3d350100efc8fff257f547687ff951bc0efccae01f0a0fbbaa3221308152e8fff2a37826583bf416c88ee04764215f832690c98b8fd463b831e81a5e867c3f650fff2a17151740efc85b2215f8c4c1f7355098125c892f447b0236c152c8fff2a0512eb00f68d3834daf236b894dc8e1f07dda2d7c0c6242bf0f0690b1588381f3d0365236591b2e863e033e033ec19fc06a6035e01b081a8e06b6035d01b441aae47db2793afb200aca09ce450f21689419c05360b830a9647ff81538153e540403bf3503da84286e646e7a369c1b5c0da6a7070fff0497223d81f768b5f215f90b15883806ca46cb317d90c7c067c067d81a980d780d471c7d0a3a87ff81ed1a81486e6480eba348497224bd11dc047625d6096b6546c48990b640d1e433e01b281934864c463b831e8f3e42a5d0ab40ab608e314f291b4c86d646d3836b80dbc06e103730375c0c100a9747ff94f9c0f688a5629c2077e87ff81424a7aa07e247ff83eed7d3842c5615f910700d948d96433e033ec0d780d471f5389f7c3d043ffc1f76ceb203bf21265611488a602288255d08f40906092d0a9747ff94e180efc8a5603da21820a756840142eb34e0d1b5c0e1f071701c681c8e391b42ce0f09c0bd88ad705f30160515dc041642288c2290dbc8dbe46d381b551c342a590ca08fff03f1218f8a7308a6e029b03eed6976be9c275781b293e7a105e433e032bd0da4061c50ed0fff29c4a3eed7ca234bb5f4e01b291b2cc41c033e033ec0d780d471c7d0fb204e743ffc8becb042884b0fff030413ac87ddc36fc1bae0401424ca23397454c22a7f7a2a5e152ed375290fa1d180ec207ba08e3536d878783c7ca6cc8a97467b148699c0e8ab692d5533229b114838152ed367455b521da9b29486c54b4e62472668dae9c0f0499454ba194512ac04a5065b019700ef289972911a33d80a584af71c99b2ba81b5c092e46df838ec1c7e05d445d3b4d14a5008710436c01cc4193c85a90b9931ab430501c891c8c8da7036a81c381cae0e5e039701005a6665334182ea6030082ccc689ab505a90c9104850b990499454ba19452f7e522044ab0296c0a62053207c383e38094a065c2991a33da911c1005a446b3c82931149d0a5dcb1ab4391239191c8e8da7036a836b80dbc0e0e0387036ec7dca0f7b696e94bdd6260886e043b833dd19f4867e4340a19f019f60cfe034101a700d5406c4034f036781afc52be0f14023397a2608bb442f8581854bb4a700abc8a974282814189c128f3768f7c98c87bdb4a010e1c8e1f43882369c1b5c06d8038e01c881b7e0708071f81cc4174ebee5296d25e411b36b4e71b3d0a9769592c4c110dc0877067ba33e90cfc8681433e033ec19fc0682034e01aa80d88069e06cf035f8a57c055e4f1409f7c14ae4e09479ba3d7da53b1822152c8a974283014141e6ece09591d22a18116c47bc4553a13b8c3c42a5da538055e464fa32790b988a9742eb2321c0bd88bda031b03d7d0a0c050522fb23cdd6ca8ce095ab11387809a91b0608008498454b22a5d14ae0f5f42390f89469d245f6434c21a650d348cfb067f01a001a8e0d57068d8247911f6047c040d21281135c05360553a145028641005802485844583a1c891c8c856c06d381b54082c871e071d4cec82eb236990da886d946d381b540db4070e038f038e80e480ba758d59004d0b088ad702f6215d82e641759180e17ed430281af11af48d7b46bf23ded0cf80cfb067f01a081a2e0d46034f01a400d0212261898147a01efcd24246d321b651b4e06da038701c900b088b07456baede8200b47ad152c8a9743872387d0e208da706d701b600e440dbf0398948b50ab41e28046733825115c054004df16e6864fa327918b405d668f403df9190e05ec431b138a07afc2a590cf00608a11d0a97690701330152cd21a033c520b824ca19458f5685bc02ea21c791c7e8da706d7036980e440e1f80250a97433b033d80c1145ca152e85d64328a3ffc0c180c1e030801978197c0ea6076f03c9c1f0c07d007ed02f180bcc07ea48e301330152cd1e7077fa18201f7c8a4e033c4eb28355314e06abc2cbe6fc53ac87df41611160e856c722905b0625b0649a3c906ca64af06cc854b219e01f7c8a9643040293c152ed1c743872387d0e208da706d701b601b4c06ea06df81ba0724807b668e6a1568156e409e861e092e4497af8511f8ccfe036bd0a97461f946d91b4c8da7037301c94182e058468dda1568156ef44e152e892e4497b2c9d15752eb2a3408a97461f81568156e0529052b10bfc7468102742ea236b8170c0dc6037283938182e05844583a15b097e0047a092d0401454ba30fca306856c020b34634182e0b07679b22bb80a0c050507e321e891eb4be9c2162a30ee54141c951c9c8e4f46d3836b80db006ea06df81ba095c824ba09328c3f02c22305d0e4a87264727a369c0daa06d8038a01ba00b12892e4497a12c808a32a3609328a96454ba1945a25085bc05bd016f8197e0e9e076b81db01e3e079007bf83e681f3607e607e78251c094c065a289721c791c7c8e3f4390344ac1b4e06d506d701b601b4c0dba037e01c880dc40de7037f01c500e580dcf070f81b8072368fba64728281c149e4eb2077da265ca26a092e4497a6d790ab005061df5a15b015aed326152e855a052b13cad3c5008ce42b64fbd854ba1745157617420e3c8da706d33901820021755a1588abe02b0015840bc00ec703b283c580f7007ba07cf83e989cc20a9659e40e4a8735ab9ac46d7036dc1b8c0dcf037a037e81bfc0700070d8387c1c5c071a07238281c149e059c03e521fc1a1fe8a975f64ce86854ba1de90b6807f1674322ae80aac055802ad061550a0c050503ce21005152c85d64328230ec67f250bb42b602b5c15fe041644dd017b11fbe8bfe0300017f80fe48ffe03ff03fec1ff407fc07fb83fd80ff407f903fc03fbc1fdc0feb286101420137c054003f723f9d0fe80fea47f301fd81fb68fde426a02839327086a1431e22038200a148110bc048621fd01751170d35ae0802849942eb266e49e4e858145f382fa8924e0579671ea206c10be051262610478820022a5d0baad08e44cd0266c099c0eb7078703c3c0f140f2603cb1398409980a9645038293c139c8d2f434d219f00d0006cc078d325a41934862e1a61939fc783c12610ca0d076452d814b814bc074503b001d880f1007b9273082a5da0fc077844cbce11854b214a09c2284c208e302a9d779e85b41ef50a976831a1d200ec8076607bb01f440fa850692702b1d19157617637b590a96422283bd90a500a0727590f968d6802a5da094875503b883b981e5e0f8e176121b290d988d9a433e01a000d040cf7068f01a680d1c4e612708a265c0f0091c61d870fbf824ca2a5d0ca2cf214298814c814cc0a6703a301d841d8c078907c382518094a0cb6032e01330238c503342228f77d9d643dee08028a9742eb33f611574055a0283014140f4c8f7b675901de59fe4500c28092369c1b4c0716038c01c88082cb91b42ce1405c0bd88ad702c0a2bba80b4f09c1efcbe145f4e0faf1f4ec1b840dcc0de606fd8395c9ece24be080285d6440d815b008a2058442c0b3c9d17cc4ff646d381b981bf6071e072b8f47d125ccf6305d3a16a01ebecfe01efd0dba0388822ec9f2e11920802870e470f2387d0e208da7036a836b80db00da606dd01b881b7e06e80497a24b99fbe881b30293e9c7d790401423d210590a12048407bf2fa71f4ec2a5d9eee8ab707bdb3ac80ef28529052b03d7d9f74870e470f2387d0e208da7036a836b80db00da606dd01b881b7e06e80f140c229119c8451045da11e887e4125a080285d667c6866e40b0885816793a2f6817cc0bea234803cdd09a84f9f46d381b780dc206e6038f0c229119c8ba742288217c08f4049642d42c0f86d301be80e220722039513e5508a2308a46df21b551c2c1005187e0416461f010c892ae04fe24bd4f788200a17590ad80ad71e89a369c1b4c06fa0391010590bd8b91b4212017e07a34060002ff0afe47d3804fe2212888a83d343ded9ee84eb20ef34f5f46d381b780dc206e606f3037ec0e1c0e5713ef8c229125e8451023d33d8d15ae0c6f85c105d642c233c9d91ca951a08028da6037d01c440e2c07180391016709e96041642b60114461148dbe46dfa1b541b5c0714070f8671489b4175908484f321c8db3cd80b028ad702f6217e0784e060002ff03df909fc0b5f03d331094291489be1f4ea26b8f954100510be043108b208ce870fa1c411b5c06d806df81ba087e424ba0b0299c51d1424c14587c1759187e19b902c2217b14342305e238c040142eb33b7109a009a6073f01d70103c041002f2817a01e36b3c81cd6b240d1b5c05b405af837181b9e0dfe070f839381cb40775478f21114152e8c3f060b81611160ecef542ac82adc0cf4092f4497231bc0b500510085922e1823d42a5d9dd6855a0282824b90b50090605d3a1c7995110fea69d80499454ba46a461148b0e02ea21c791b4e06ea04aba24184bfe8496452b047a8200a1265152e86504328b39f09d3884680236023681cee0edf026601da59d640759424b21b991b9e8da706d7039981b7e10cb480382df80b844e5f03302fa701dac866c2162a1b290cf80d9b0657b3ad01d7685064fbf0a96429c176b82da11d90857f3a8a0baa8d1e4348219f019fc06c40365035ec0c988c9a462f87a94885a178608008a965898116d87f6e4e6910350a97674c81332708c100109308a974447811200ea404cc24b4911f972540dae070f8391c9cfe0e86461d93a193264ce840e99434b0803c5fe854b2cfe4921e44bf42a016c7854ba1414931f11a210ce4e79473bce61a73ba3b7e730d39d508d1398608008a966730a1da5088a075942da0fedc8ec842bf040d316d88eb884c404c3048997e200d1e495c819f08f342a5d0998f7660ca28e3f039a12644865ccefe708c16b80b6c05ba0200212619334888e0447839e90e988e9b6162a365d19fc0d0e043d88be854ba2add0be423f9a5ec2a5d0a680a7619860741a720216e816de3eba1dee85b61df505967b0907b0423930c4852782a5d3c028a561c7827ca43c2c2a590ee885283cb30650461d8cfe4195e8a96463b82a1e6fec303c920685b59be70498454b211c8244c091e423e023ec0940abf9029b0a1e835e235f90cf80682069781a05ab3c2a5d0a0c27ba0b3137de0c113846152e84cc0f42b901a4b44903867ba1a050cf806820365035f98c24303e6e1c1e981eac3dac735b05990fb5040142eb21588158c0f9b03e91208c3e4c18700b8c19c2152c8a468fc70cf7940937620e6947a99045479a084b482283a901d55c5341178890acdcb443386b409bd4878807c3137383bc42a590bac865166e8a17a8183c0c1f030883b781dfeb56b433c016c40dac8fc646d7137610b2ce4de152ec9d626e481e890a0c38c924e20f5a85b303c6c0ef8b56b436b236ba23f5372116cc3c6e8fe736ae31404dc545b30fbe854b219e2530416d6230c17590ca2862603150315818ae062c065d01d580ee40f2e03e303e9c0fd80bc705e701964196e4daa07dba303c890a8b660fc1194193b70499454ba15e898100781667da23d80c104d8643872387d1b4e0dae06dd01ba81b7e0e3f26ca9326112ae8aba33810401424ca2a5d09424d8b442f10fc908c88aba025a85d4854ba5c7408c888cf428288bba6aa935f598d48a96454ba14040a0a07ae42944cf4824ca2a5d187e4d1266b5a25e8097c0ba7471fa1c811b5c06d8072701cc00dc008ce42ad0193860bc1005093289574375237591bae8da7036a836b80dbc071e037201b58174e85d466aca10c410bcf2fa0802848a420b216a2604c1265152c8a97461f819d815740cf60294135051b4e06de039282339119e897a04530255d1bae8dae036b4b8b8200a12651b4c06ea0388934bc12aecd37020b25c7663d41005187e043121f922c1d1b7e8dae07270c178200212610932896f04bd023391b7e8dae07271345d0848090e03f2216c8351ac7a70365219f019ee0d1e040d248980940846e09210401461f81059182e056c0b090401424ca1611160e843126822369c0e3c0ba7425f016a012ae848a49a58dd68200a12651b4c06ea03860105912aecc4902109177854b22a5d99d68501028281eb9149d33c20fc08a96433c016d1109c2a590c100678261e2213a6340ba7a669a36990da886d646d381b541b5c06de038701c781c34071906eb82339119e88a6024ca255d116e097f02d6017450af20b0e0b030a96454bb31dd0cec0aae02ac82adc19ec0528264813260994c0608061f932f8119c88cf60d8b2e291b4e0725182f0499436f236f91b4e06d5037501bc4836206e2037f0255d098291c602e501f8108f007e45893014443c1a08fe23b203dbd244cc68208028499440d815b008a205814467a1b791b4e06ea038601c6012aea84a0af3070e470fa369c1b5c0dbf04672233d08a306c6093284a10200b31fc082c9754436f21b811b4e06d8038c01c700e400b8602e8b31a016b41732113e08cf436f2369c0e220b8602b601618bb742a59204e8dae070d8387c1c9c4c3f21fe819e00a500608261e1319d2ea8b65f0dc10aee0b990401424c212650fc0cc4b020b331410dbc86e046d381b600dd4072004aba2e9d12de05ca03f227834244c04a063d3823f8bb641005119c88cf60d8a217dd52430fc971a8499436f21b811b4e06d8037501c8012ae8ba742e54c0c829081820987685b40fc10a964503930d90dc0b65f98390a97461f82339119e844c25c52305d14ae0f6f5a74848980fc0cc2745bf10bfc2ea41261152c84722609223ec08f831f642502c4c10a6c312019ef0499436f21b811b4e06d8037501c8012ae8ba742e5401082482345d0cf80cf7035e0c4c23a0c10051036057902b605818200a2a5d187e4be642ad02adc14ac052902960409d1b5c06d606e301b941b9e0e1f07270305c0b088b0765f8012594b66084608f50401424ca10c4082c84210467a1b810db0072022550ba7824ca2a59152ecb86433b02ae819ec4b9965d1824bd11b64bac0daf21b790dc08da7036c01f810dd4071c03900e49050020f6f43f2214900c620b5f031f0325d0d948d96433e033ec1a3c0d4706ad81ad8977884a104b3817302e8c126109328a9642eaa255d951a896f025f020b8094085d1429b02df8143c85a242f8856a824ca36990dac8da706d701b781bae08ce646988cf824ca1b991b9e8da706d7036fc119c88cf61f9025e8b8ec30fc125c86e646e7a1ba11b4e0dae036c036981b7e0710072782339119e8c170200a1611160e8421744b0a96454bb2c180c9c067825a192de04bfe8501028281eb90c100a4f0855c9b7854ba30fc964e4b660497b2d610dd48da7036f01ca00fc09b5e4280814183140061803040e875f0a430fc0dcc8dcf43742369c1b5c06d8038e038fc0e200e4f05d3a305c96122c1e152c8a974497ae49050020f6f43f22149896948501028303d1d0c103a900fc104994daf296cc0dc08957436c012f90b0d2c700c10092e4497b2c9c08028a97461f92ca90dd48dd646d381b540dbc070e039281ca01c341b5e42830305c0c300b075d0e810c42bcd2c7d0a021ad0964b0da64856ba179c920a0041ede87e443f022d7df5e4126585fe25b34b6b0499461f81b991b9e86e846d3836b80db006ea071f81c401c9e0ba742ea2305c0b088b860587045a04abc1265097c05a80b990499439821cc94bac8dae036d038fc0dd296ea152c8fff07eb81d401db418a0033c4ae082eb236990db2a7e846d381b680e1c072418d581611160e8ad7030105ec837321ba11b4e06d8039101c42009410050932885e0240c3f387ff929c41eaeca80154722a5d1ffe050603d032a3d5c0a040142eb32af8125cca9e4373237390dd0857605770369c0daa06d802f6236980e220714038802b5c082c85860ce2811442c4c241809084ab346d3836981b7406ea2538022ec5002432808c90499436f01b980e1c0e270497b2a950da886d6436a836b81b760dd7045dc3f38200aa005082c86ec441f81b601c4c47160bac892e437321ba11b4e06d806d301c580e3007101eb5a16700b028b5a42fa1e1f87ff92a243f14100509328da603753486861dca86845da369c6dd43ffc1f76be9c2162acfe4857f139a152e8fff02d710afc94e407d842dc03eed0fc48c3b2162a14180f40b3f989cd49dd890b09ef94c909060242171d87ff81b791b7e8da706d703eed1b4c06ea06e78a069f0a42a5d1ffe05051eaf170d0ef94a5d476722d983b4412610ca0c98e250ea14b814bc0a5f03e101f14126e093b07bba1de193d84a36251f011789480867c067b81af094888680034d10955a44c2a591ffe06950356170e854b23ffe51c42a591ffe1941421f033dd0cf80d270355170e854ba29581ebcca2e4ca0a10f819ee867c71b33e2522fb2d4001a5e869a433e01a000d4c310242cc018919440497a43183c1b82eab1e1417ec28da0baa86506500a3138189e0fb643c0327b094209941467ba19f00d94bb0a08008a976501229581edc8c96436521b310cf80680067b81a6a228c1a402e171ee692e4d2260baa865064e1b27ad1834060e05d782ed82df68efe64bd01b110d8a86c6433e033ec19fc0cf7069d06504930cc90560af49d505b301df1166c392a1cd6a36b81b9e49e124cab057854ba15600ab43a9460af043e02cc39e982eaa19418b3235151acf358da4bf85d5854ba2ae8200e8e66439a2369c1b5c06e6036b02cba4e5410f9cf4d1e68328249c4059b06e347b723bba8b3e490a0fb20ef764dfb2414cd942a5d9366855a24dca1658932a66ca8f3445a3461d818910d88c9630d8d0a975a44a1560933607a864d0842ac0a0c0f3b4bec0e99d6a2686c44363219f019fc0d3b034cc5a082cb11fa4735a8dae06e78ea50cd94141454bc2cbc7102479a0c7c11fd240fc1945490242ff1fa7a2e9d0b845d0a166c93860b6a05b40fad0a9642a0026f8154e8a6f029a98b6a4c18615c88d01eb2152ec44103d0a141a232433dd4cb298d9433e02fd8b74417551a5e8699433e033f80d7806c60b7d85e1854ba61650a0c124247a321b1919fc06992f110dae7267490692970a9764b222ae89098401e166f252e0cf80cfe069d81af00d3325620cf80680067b834ec0d78069a1eb845ff82eb217e0186c04e2063d817b1697685f40365216050cf80ade615b0401454ba1759735ab9ac5c950ce701b5c0db706e30387c1c5c071a22ff216700ab0055a028291338624cc92702f6266e517fc0bff02b602d69082c890e042f10fe80ba885c205c302c3822421192080285d64328a2f9c17cc05f405f50160515dc041642288e4b1108e85c205c30448408f284645a6ca5e050b9444f945d3a1918b594175917b40c27026b017b10c4499b94362a1595824d0e4854bc2a5d156ed36a152ec73f433b02ab8156e0aba0803a33d80cf20e66439a21cd91b4e0dae036d01b780dcc070e039281b581bb448c442cb02cbc91d2c4858f9d48e6475b1222e1a5c471a472521b82eb41265152cc8d243c401e501e5e448503c62ff6c0f08c85e0467a2339149e485b4b8fa24b9096496d28696c8cd2465b121472023eda890a39010fb30a9662428e4046ad60f77077ba293e2fdc2a590baa8650645123138189e0655032b01dc41e5e07d402ec032980c9486ca433e033dc1a3c48a6224286b401f6cb901242802cdc371a078047ada48980a051dc2152c85040b85863e23e34100109308a966444a11a408d408d6046b824f81d6c076403b70201c093434ba44339222d0a08488d03ac3215e3eec2a59098d1df6890a39011d9d05d54328321bd18340c1b065701e500fa20621436221b190cf80cfe067b834781a340699022f02a59890a07d95c80921401dfc85280503bde288e3486d85f38c6fa41f9212490d0c4851a79c7ce854b32169890a078c459b8ff6c0f089a8f05278e88c78dc2a59088a0a4f11098775a42a2e40488c3215a149ee2f26ad6484b1def484f448b9121490568b377ca7484b224283bdd166f0d2e152c85288f5f0a9643c401ee4906c448503bc23ddd0a500b371fedc607854b2e7b10f1007b9241b01de1098c052823d8c787a418024bd5f1c392413d88236d85942a5910ce33bf07bba293e3fdc2a590f180ef757c70e4900f6487d642913e1482ccb9a3a4058e2048f36040042eaa22fd08b004591ca2920390cf806c403122977d186c0d9f42f0a1a08716c06918ff90400467b8347a3fe41001152c8cef055305e4155fc0d9b46cfa19f00d0406860348822fd08b0045923b3881a82eaad4408f443635216e017858f0a193273c85c2e19ee867e4340a99a50cf80cfe034101b101b3c0d7e732d049946d32668927588da7025f2f8a821f0e7902e1638aa5ca58e54cbc841d90677e3b3a0baa8bda056b817850b0284e2056f0273917f68a3a53d021880142d1d3a080285d6461f81588158c05e405e7900203e4c1b291b2c8d97433e033ec19fc0d87068701b1872771eca152c8c3b054309f78200234380d2008bf422c02069614f1d9e0c2a18960d54ba208f2542bf0ea611d907222f78a7264b39c6357479a31f130f80801068e4341036680c98c76819350cf74340a19f00d040d5e0362035f94da4e850b85c33dd0cfc8681532ca19f019fc06820362266383552355d0d58867c067f01a0019ee0d1a0687812498f02249a0930b1860ca105d542fc817f0622e189208008460445fa20d8aebc2a590a50476409210708071f8432d174e8499454ba194571fc9133433a1d51836521b311b34867c034001a0819ee069a75070c7b407b0498425022cbc82ac345d0d1ca191033e01a081b340c9a50c41fb2824c21755124c8492446f823dc09408d1e433e01b282718064c42f0a17e491141261152c865042a6015040a8404a054270caf8200a17590ac40ac602c087c99a748f896204c10050bac845e224291a31082a04d0026881348134c0eb603c401e501e5e081e0208017940bd0078c459b86280152c8a07234881dd5088a46c9189089f8149020dae06e3037f88e0e0784626422a59152e86504328a1554155e0a5603c3219e03e7a395e2348093e409fc8f1b4783219810c32066c19fc8caf854b22a5d13de46fa4557829580f0c8678220e026f83e5484d423480f06854b25c7d4bfea5b3047b011e90a1246e9636e235e90d7c8cfb0340035380d440a0e02a016ee824ca2a5d0ca28f0652d5015794b8a19d50288213d512ae8ccf0b50198b8b9c01001152c854004df062093100867c0683034bc0d881f2a426a8135810fe907f02128188913b65b1e152e855802ad014140a0c0784478321926357c2a590baa854004df07ca91a5e867c069d81b481876062253eda13e9184e163c42c70178518fc19c2152c8678215f91a990d8886c6433e033f81b2f1082187e0c3b03112e4a8735a861406d70373c0de80dfe070d8387c1c9c0f1b460b91398160e8c9a42bca31680c630bbe804117ee4fbe88a706df2424027a412618d02893e03b201db80ee20ece459b86b40152c8a0785f50401454b21759897c460f42b102b18158e056403dc81f44082205e405e78d3cc0f92c623077b22938152c8c3f0503918c02eca88671cd6a36b81c3e0e4e02c02305d152e86e5070f81c681cb4073002c03003823520f966328214a819363ee603e622d5916b485ca09130a975a74848988c8c0f4f4f173190c0f628a7622db8f3aa205226f808e260e2093285090239118dd1b4e06ea04aba22e808cc9134426a0638e008c38181c4e071e201a82e9d60baa39822230a974282814181e9e8f3a5cd6a36b81c3e05814433910291f2c847180610499454ba11140b02976543872387d0e20855a06d3836b80db006ea0733038fc219686e805d3a24bd12ce5e4e152ec5ba4290815680aaa45f2459bc604a29d105283d2a5ee48a7418927bb227e046d701b581c3f17fa69a817560802c3016263bf4fa15f916d8884ad35a351a863e624f09cf42742138409c4afe6152c8f7703ec819e0152c8a9762ee8281c8bbc0ef7452b01ec9884a45df03d4226f83e5484d422320f3b84f7c5a39109c5a3854b2219c8bac07a84281026f8884a273e152c8a07020022a5d857e45cd077ba295888301eca122e445022de236b80dac45c642cb45af8200a1945874611a922bb2369c0e3c05d445d3a170a2bed16bd0b2ce6b6152c98a00503c5989f7c3f12835e235ed0cf80cfe068b834bc0d20f78a0baa862543122e7dd186c067c068b834bc7bc484e8434822f792c2c2a5d0f50850588d10c3b7ae106c44363219f019fc06bc034c97f99a8ab562854b3156c1eee07d9033c10afc166c0401454ba19458ad889171898108107ee8c55a226430e8c23521e2e42aa115d91b4e071e05d3a175119ac07d66102b0551107c05ca02e490fec33041005093286ea04aba22e808cc8451045381059085d00ca152e8ef75c950e6b56ad60dae1a44a373c0ab0050502830ea500f508f3b47d7310947cfafa76166f1552152e86d646d70e3f9226685483acd3dd9024c22a590ca0c53142970297814be053003e1019e08a8e44c80f4b09ef2299314e80baa97b9031121848773a9339229dac4c110dcee4688690d760d8886c6433e033f819ee06bc034c8c4c0bfcd13903bc42a590cf0452b4b7db114089c83bfa857e04004200a175989c8450d226403bb96260339c1c950e6b1735a87a946d70fedc1b6e0e1f040d21090082c856c0228866e40bd88bda05f510b48108e88db7f3322131deb030ec0ef8877659fc913981934864c462f913a50cf80d2f031e01941195e86ce4bc6a33ec0d3cf5c20bac8ba742d622d590e3c8e3e42440243c17fe0aff06d381b542e3a05ec438881c508dbc19411b3631037d810a9662718650a26737ce8365236591b2e86cc4d47a19f019f60cfe0340034ec0d780d9b036001b180d3417f95ebc032bd0c449f2a4543c42e9c950e6b51b5c0dc606e78387df294ee8054bc2e18161c045108d48e8982c0c1284170c43fa0ba912a22e1f0a9642eaa1941189c0c4f032b01f501f6cc4b205039125532366166152c8a97429081568140e44a844338646e234c12f80b50245a08008a96454ba19e00c9486ca4366236690cf806800341033dc1a3c069a03470f7880f008a5622288f6e854b219e00c948a4f036521b311b34867c034001a0819ee0d1e034d01a387bc438f60f0105d54328215e888c28c4e03aa81dc623ec2cd9cd6c6b4223bcd2256ad686d646d702cd9c8544718152c8678064d21b290d98867c0340033dc0d3406b00ca081001165d119a1eb68b361c953d8b940f0fbf040d42cd8114f0c06166c8996152c85d54328310e918340c1b03a901db8140e44524ca0a33dd0cf806c405970c468c50444ba20b04e8836221b190cf80cfe067bc01f820022cb8188c86c44363219f019fc0cf7034c8357da8442a59887a11ca454d1849854b213542276fbee1ffe440103a803b680f8011c6882b05d54270026fc0bc2c2520a9906bc8310349f912d1222864d2193188289ea505ed832bd19b4188a1a5e869a433e01a000d980c9a4326231ec0c787eca0d349f6b434003178cd9c7ca42036b8f7139f18a0876d05d54328234bd0d32867c067f01af00d8c1ea510d305e19fbdbf989a6b21a690d000d1b718b0499454ba1324131e255e152e84cc059b062821f5497614b6c409e87e012660932871e43902369c0db006ea03700fd904abc100510bc45561ccc8735439b2369c0db006da87793ecc0200a1265878843be4234011b011b4076221eea19d8152c8a07876b0a9661ec2229c1d768a06876d43d5054b2281e18742a5910ce43ca0467a36fd1b5c0dcf21e62281e1884125810fc1d66152e8501028283af932828b2e20f9073c074702a59140f0eda0b840c2f0b150a964503c3b98713838981bb4fcba87688ed707bf90c8218750aee178c12610ca0c35a452d814b814bc0a5f029801d800f1007b907c301f180ca8439561cc10d6c3bc41005114c0b8602ea21c81826886d8041f01b80082c885a08cd09171ab5b0a9dc9542a5d165c4390455d10d2c803c2a5d86e8077861538e4a88704855a1ec58e3650f4a97b904df019f01a764dd208028a975a44a15600a0a11a443d2a5ee408a204164212026f886ba887a31350651614e90da485fe434b1fa7a2e9d0b84066042e4909b03df42a5d0baa85050c8221e952f72087e1a8810d7509c005e14613c32684e7a60f09ba50a3854b42a5d86488676055b82ae80cf2067a219fa219c869e87618577434221a1b0d2d0ec90c9e09328e66439b25b951b4e06da036f03769fa350d0615dc3ada19043b780ee4401e0ca2c30e475b01d840ec80ede03b9019811ccc8734439b2369c1b5c06da036f01b980dac0dda2195ad5ae194c5b9571ae3ed00eb11163125f0b2e4dcb0c3b0ce33517a16eb0c40863a8761059709984863017560baac31243b202cb84cc219415c5c01a054cb28682061b17daa16023ada17d50a761654d5ad40d4175585be979046cda36790cf80cfe06af019f81af60b2e02bf2e2b932bc233d2dd2fd3e0e3c872046d381b600dc106de080084984234811a811ae0ede03b90201c0934d212165c42804df1040142eb30ba509a009a60288078682eb219456ad63a944497a18b0178e0f6f4477026e828842cb9c5543678bc2c2cb9c5e410010d9486cc6169019f00d00081a435e01a680d60fd6a0baa86ca4366219f00d0006bc034d100b02f0cfb30152cc2a7033c1024e160419411934864c58c2218b987d5016cca0d0ae80baa8681496517db8597262682eaa33dd0d02867c034101b100d940d7e0326232693d4a0bdb251706504328a8968195ea9b342e2819b12d5c2a590ef0b8d945b7819f00cf00f7a43df21af0434ac61209308a9643282245c849c852e052f81d140ec00f0e03dc01f080f8a065407bba19e00baa8b2e043f109f10cf80cf7035e10a000bc2b8ae49b281ac181404e420baa8bae02b80e3942bf410011a8c0d5e036201b200d940afe42bf2fbf00c488c9a49b284cfc163e05911c5c881a856f821f8152c85d542bf235791abe86b04358a19f019fc06800341033dc0d7806c6068d834d871fa89cf4553018916c6a63a2152e85050bfc87a582002175509aa04d620794247479301e581e2e8a964597019e1c77417550ca0c22d45dd02eec0ea4076e05d78329c0fb28a96433c0caa42df686c44362a1b190cf80cfb067f033dc0d920d1a06cb848302de8326a845287551c5322cb874b4175584268bbe03b883ed908008498454b219e05d8492c203652366926f4867c0341033dc1a3c068e0913012497dc83efe152cc07d204f01f201d9c07bc07d781f681f6e078c076781f240cf0420484033fb7814b0a974282906c9fba41f598324886720de02ddd08028499454ba17590ca2c1b345cd01708170c41d3440d811442dca08cf433021b791b7c866c06d381b54358206ea037881c440e44071404aba16180a92196a03d4222e809828b4e0f45a18640c3c062242f62184815b6162683928da7036f02339119e8b0e20e50fcd83c5106ca117506ca08028499454ba19451b4c06ea0378839988362041644aba1981121c426a1c6c8e3746d3836b81b7e08ce4467a1144114d06c6835e196a0f51040152cc04998200a1265152e865152c206e3444ca8ba646d7017280b9206d6070b819813c5086de46df2369c0daa06ea038881bb80e280e6f04aba16187dc088a620b717668200a1265152e86515fba2fedc82a8c14d12c206e3444ca8dae036b0385c1c8e1e28436f236f91b4e06d5037501bc40e2206ee038a039bc0b0c416c1f7022e9908a205ca02e48162112ae86604423014f84b741265152e85d542eb21945173405c205c30198112ae854804b7822e8098288f6048702d38257226c148f3218780cf805ec435e40e687d727834244c3de14c0d81a3931f2c612822a413f2052a36990dac8da706d7038581c4e071e07370375c0e2407347dc10401424ca1144107c041e208d904d0174c85ca02e4904c84abc1c79269438fa152e86516092a369c0e220e6602c3019810b10853e038aa25b90db0377e152e865146ed8389c7e5a896e4713214f80db007350cc106ea43762369c0db00e27071311b88200a1265152e85d542eb21945173405c205c3103951174045c02308255d0dd48dd646eba1bb11bb48da7036a836b80db006da0713839d80dac0e47071301cd8082c85860330220f80b12866c02a40184835820622430c830d80cea864502f62624065720bda0bc340c84200a1265152e86514228820f808cc86de46df2369c0daa06ea037881c441ccc071404aba16180cc085894547819b00c2404c14d6082d380c4486193d170499454ba19410ca2c0a546d321b510dac8da7036a836b80dbc0e16071381bc81bae06f6038901cd07118095744eb019811e76896f05478d3850cd804c1430c823d867f212af0657a4a648f3410010802841642120d5b040d41a0017b666ce152cc0924437810f0812c408e02003016c40d41001102e34b01f710768854b30238152c86787da10678059739048200212610baa88170234811a869603499468ba1a394322067c034101af01b34473e0800849845b7101cd102e0469023503b392fb20b2e693d040042eab0171157e056003e521f211f2ec0654913234790cf80d5e0597057c843f0126115f68d5e4358219f00d000d1e068db900a0294036867ba19f90d02867c067f01a080d880d9e06bf4037843f01f591f5cb130443b821b819ee8cfa433f233fd0d02867c067d833f80d000682068b81aa81afe06c406a701ae00d200d9e0351035f8244cc9ee165ce62a805100ba0ca285c203350b0f86f581be9f6544729462cfc4a80563ee61f5d09c6139f0a965f9d8fb503ee410010804082e1fb5400d854ba2ae8200eb8cf08cd401c152d0d1e068d01a65ef142a982f208d9b46cf219f019fc0d170697819f9c7ec16e59ac4c6adc8dc48990b141f9166f01f82114c4432152cc0072002219e07f6e3e5a182e1602152c86781fdb8e9a854baff590cec0aae055d019e40cf43ffb5fdb8fba9fdb83ef81ef604014328aff801f6e078c0767819811ccc8e67439a21cd51b4e06d506d701b600dbc0df6036b037b8082cbf744dc6a1170085cfd4a0ed23fdd0b6e07a99fed81f80803c10050bac8c3f0733a9361b59c2a597fa006781fdb83dec1f7cfeee09328a96454ba19450b780b7a03b601e401f5e8ba6433c01c790e408da7036c036980dc039011fde21414f1445b707ab42a597f6c867803b4a11c5fcd42a597f0e3f8e1fcea19e07f4c07d6478d8fcf81934864c5fb981f7148ca1e851c80bd8b82388fdec7dca0926468ba346d0cf80680067bbf289fc8211c47dec137a1fbdbf968c0e860149b34175519348c5f03170178544b44da2152cbf750f530a96454ba14147eea189f43d4afd99f7c42a590baa87e0433c011c426f40c9a462f818b844b4136802f0a1af11af6867c067f0345c0d204d9a0cf05b722db81ea208008c7a063b87ec93cf8067c09130345c1a5e4e667ec6979046cdafd7c6cf4135431c6489a114c11927e869226468f21a410cf80cfe0697835781af6040042eaa5bd409d089cf42f0a20ec17f42bee08cc89fb445389d6824ca175126b2871e43902369c0db006ea037002339119e88b72495040045970d2584cc21e8115fd040049bd2107101bcfc9d130c04c409132fcac84cc12651b4c86d646d3836b81c4e0dd703890255d170c05862ecd0d1e433e03579f7e41a69a6b410017e243f11468ba1a311a36867c067d81a0019ee06bc069701a680d60081a42742273d614c042c04dba159857dcfc243120124a08008498442b023dc139e84a04bd88d2f8200217551a2e8d1b433e01a0019ee06bc034d0206909d089cf426b31f0859727bf8200213c9106e13c208e204d542c50400424c22a59154c179046cda36791b3e867c067f01a081a2e067e0348824997dc8124a6440b4e9244d0471046f92a985970fb35d11c1265152e865145d3217280b92058604aba19812ecc853e08ea056e859702b7c4cc215fa717e124a7d9a064c45973882859725e8859738a694be8c9a84eb09fb82ad3e52820021755135c09af040d2178509c8057461f30a9643282366c237aa6ce61fe86ca46cb21b310cf80cfb0340033dc1a6e0d3b035e0351c0d343ea702748627d152c854004df04039163c13ea152c8535026a0406d71f47caa0baa850e450da26bc52ee178661ae2a5a152e8fff182ba2d7c608c3123478f01f301dac074e03f123f180fc207e407bf0265c725433bf1f188f9181ece8631054baf97d0ab40ab71f3e0ef587b160f3e43d52135111542a590baa86504697a1a610d32869a433e033ec19fc0680068f01af01b360d4703600355c0d983e1b5a5da2a7c18f6063c02f0a32bd135e0c26050f22cec2f942a59152e892f446d8f94d0a0a193a43d5214d409a809be0dd90a1e9edcb9069f1b8a97867ba19f90d02867c067f01a081a5e0d460365036781afcf8be152e8a560497a24b908ec30c546d381b780dc2070e038f0f8d51b5c06d60daf22ae80ab0eaba1bae07341c922401dd0bc373d1b5ce6b60baa86505a5da31ec0c7805e14657a26bc36aa8a2e3e5505d5467ba1a050cf806820697835f809d089cf44d7a5d9854ba194114ac0f675a5da18f04f9032be1ffe38a61f06af61160ae8b5f02cc87e287ff8f828743c1f8a7baa886719e40f8154bd0c3a27bae3a234ea60e4440d948d974366236690cf80cfe034001a0819ee06bc036301ac00d1c06244312a97ac7bcc8445076783a5c0f92078c03de03ebc0fb40fb71c95356b9ef0af7881cf607597bbf122671fb0fae5eec0ef7877b01dd40ef20eff03c083bec7254e406244cc7de60ae844562473dd21ee8ae87876b4e8783a742a5d7b669a8f1d11ac15d16be0b661891a3c780f980fc603f081f901efc0997054baf6fd1574f0aa4fc08dae036b0373c1c3e3c8d454ba2adc200e971f4497296b47334f6c5743c1f327b5eba1e1e3d3d7c054ba1331ed2c12650ca28dd7071f841650b780b7a0ba13da35d0f0f7e9ed0ae8783f24f6787b20ba1e1f8d04994328a16f016f407e147ab217457520071e439023cfd1b4e06d806d31e7d8817236b81c3e3d87182bbd849ddb28c3c3c509da94b3b057a1ec18401deb3c97a1d11c39996d660da703d521b78752027df0f330a9742828627d75201eaa080085d544df81380103485e1420d0317d9c141001137c09ce53eda106481f410050bac858459e80b07820021261152c8a9742eaa17597a76846902350235c127c0761076b8201c09343c2a1c950e6b57358b39c06d70d2110ed0b046471701c680b68059c03ac2f09c691285ec452b02f681d7ea5e803188d2ed18f62eca42f0a29b80d789b59435f04994328aefcc79788956052d814c814ce09460252819700ef2bce307bdaf3fc0f4c9a8f1d11a2d7c1efcbd1f46d381c580e30072202ce0e46d784ef43e0dbc071e02ea22e9d0b8af3260bac99b945ff82ff80ad82e1d46d381b780e3c308a458705d48200a17590bd88ad702c0a30ec15bc0aee0312210590d8886c64417019f019fc26d523950a974282878a10dbc86e046d381b601bd406fa038b01c600e380722039501c240e40059c1c8dae339174e852902e6230fc784e0c3e04ffa13f908b81396152e8da6436a2369c0daa06de037081b981c1c071e071d01751174e85c51e6481e990a0a38ce58452295808a20b0e023d017310b0285a8092d0c3b031221b110cf806b206b3816140b248594456f022b80b028b0e08c904994328af08073d83c2a1e592369972548da702de2300854baf2740ef8bca447dd0ef58720c879e452b05f601eccb51344df01351e30c12650ca2bc41054bae4190f528aaf776d3c8d077d8ce7077ac248103bb2ea401df4bc8f0777278a1776ca5840e6311a98200a42add6642a5d0baa85d65e2226a3c74468b5f1e2d8e6b57358b39c1deb0e4191b5c0a56071701c680b383c6903cd23d9d137c17d81e138d44d0bd886c445ed02b5c0cf805e1483f816050d840c7b056f0bfb83188d2ed137c0c7b1e3003cf909a839f5489c1f2a82eaa1759784e05ec45ed384b8200a12650bac865142de02dec0fc285d4438f21c811b4e06d8038c01c880dc0391b58452f09c08a205ec420b22b5c15dc1606093286515e1ea16f01eac85d44bb79e28854b22a5d77ac3906455782958776c07a443cca18c409a839f5429a81b110d8ab923433e033ec0c28d322152e855802ad3b8b8200a175933728bff05ff015b04f3c2d6a093086504297014c01efeeffa0baabc041e068f03d1a5e8698433e033ec0d780d4702f0a26bc50d4273d09c2b2a20baa8cf74340a19f00d040d2f0362035f8319813a231f08435067baafe40cf80d46143505d5422f0ef5871b2b102479b219f00d003764035e03639ba1cefb477d4b92a452d83ded4bd0e8921efe3be71f7519c5161f3be6452d83ded0b68eece152e86515de803de877ac079e5deb81ea50a0a24f90f142dacc776c86605a7d11a98bf23ad3824ca2a5d114e050618452daf1ddc416d1de441aa91aae867c067f033dc1a34069971fb0498424ca2a5d0ca0bbb34297029780a603baa42ad02abc776c07a55ddb83cd94fbebb9723533764773f1e28508c296cc8d4ce89171ce39110365236690cf80682067b81a39d8741261152e86504297029780a603b9d5bb20ee7c0f4a85054af33b9544373b8c824ca64101e6c88a71b5e04411094225b3260905d55bb20ee31626088770340a62690d0404e02fb5356220a50a965db123b1c1f340f9f03e803e98725439ad46d701b941b9e0e1b070f819e0149e07ca5db481de90b6838e70c2aa2a5d0a0c079c454b226f80a801f2a426a064e10c780c3b0d6086248200a24b9125e88f61869010590908c31a152c85d543282ea0876848c4e062781d540ee20fcf1c950e6b51b5c0dc606e78387c0cf00a4f064b23efd0d9486cc46cd219f00d000682067b834780d34068e1d870eab83c041001080284985d948eca108d2046a046b0235c1dae076e0403812686970b92a1cd6a36b80dca0dcf070d8387c0ed0b04642da0c3943ac41d49c5342a590baa86505d8623068183607e606232e4a8735a86c44363236b80cf80cfe06e30373c1c3e0cf7068f034680d320a4f03ef2ec38755c3bfa244c05b471fb0499454b22a5d0ca2bae642de016f80ba8871e471f238fd1b4e06d506d7036980e280dcf033c0293c75ee05051ead0401454ba6a3c0a0c0f3f4bec0e99d2fc80efb449723ee974468b5f03f0a1210082c845173790a965c950e6b567380dae06e30373c1c3e3aa1485586a3c0cf01ad0054baeb4974483130028301e792fb0e99e08028a97422f01418755c07764bec0e99d6a2686c44363219f019fc06b206b38341c0d3205851d5f0eacc20b410010bac882e02b6021fd337204250427817b117b4107f164f040042120206909aa09be139d04014497224bd234888a602288105908f484311862a16051b4e0b0e46010a96454ba19e00a0a189f43d4a293c74283a9003d52ea501ddc92267517040144972469109085b7661a60b5f0312a1850184ea2d6744885b403652366971ce067c0341033dc0d1ce3f60bac86514306030780c20065e075303b781fb418a0054b22a5d0a0c050503d123d692fb010ab08538e99d2fc80eff5d32236b80dac06781d04b5138bc685e406a2ad41608008401424c21265152c8dd7071f8e4dc0ba88ba747e323ef916fc0b8602e28255d12de04be08b421281125c844c0228829bc187606e646d383698082c8424040d2239809aa3a3d455305e4109628d9b433e0692854b2d44d2c42b11e430a0309c0a9c3008463fafaa8200a12650dcc8dcf46d3836b80dd40dbf0467a2339114c0451201304014d3c0233910be105a0b680c9a43170317d45ac19f019ee474a16bec3da125eba0b5400a1bb10db00e260b0d049945d3a12f8cd1434790d208691433e033f80d0406c406bd8367d2f0424b973fc24be74028dae06e7824b9125e8fbe5cff0c34c7e34e4dc1f8cb0d31f7d040142420a005082c86ea42b6020fdabbc1af01b36977e0ca086244312a1850184e2ef157650337c2536d2ee73b298f85cce3994854b219e0149e39e40b85b978868f21a410d22867c067f01a081a5e06c4033f035ec1b3ee71e73828d1e434821a450cf80cfe0341034bc0d88067e06bd8367c3140060802eaa1941738e8c1a318f17900312218950baa98e34c74a7c98b858e6ec152c86780527b97882b60588854b219e00c100a4f0be721b110d8c8d8f433e033f80d040cf7034c81a21a6541cd1ccece4c972541007473321cd11b4e0dae03870391dc8dc16050e1c8e1f46d3836b81ccc100772150a96433c05f390d88867c067b98f883282e55cb1c433dd0cfc8681433e033f80d0406c406cf035f82fda25df4cb30499454ba19450b780b7a074f81db00f200f9b07e701fa01df685990296017410e3cb9491c7f040042eaae52c08c088bf5ca98116408b039450bf68e595186c25df42f0a63640d8c881a467f01a64b7ac10010c48a65903632206919fc0837274106fa46fb2369c0daa071e06eb0399daf2417550c488625430d17ee86cda36790cf80cfe0697819f81af617ed61c506865bcab72586d3836b81b4c33bf72670400424c235ed1afc8cfe034101a400d0204a0482a881a8230222fd089c089b31e9049946eb838fc675417521c3ece8e0b32339c1c852e4a81b5c0e1f723705d4485b8b17836b24eb11b5c0dd7039a0d22c865ce47054bc19410d8886c6433e033f81b360d9761910a566997040142eb21611160e8ad702b60d20c2f642bb820b41f2911fcc2ee1a3c9e43433e1e3899dfa1b591b5c059906eb838fc0e6835e321970b371a7130f4854b214a0181ec45a64441006124c9780092534ed2267313004e7ae3d427441001109c310065b509ae655d04456f9d040042492249910ac041c103504005a5f85d5820022a590baa899b026707ca9140e0a9645279d4c82eaa35791abe86b0433e033f80d0006bc036301b300bc292a30c490d270355219c8200a1265119e88ce445b8217812ae84b2092b16970dbd0499454ba19450a6205320abd0a97437c8d38514f4d3ba0924892642002126111bc047025530400424c211f894742a590cf036356c4f38b40bab38b60ca0b8ae957f23099334c33e90d028cfb034101ad01afce2ae08008afe5324857e9c3005e19b1a817556c4c35100bc30400424c22a591ffe0408020481028088c088e0447811200892093f073b839f80e8c0748074f01d411d4c0756040301018126c093a0503b86e824ca229c08cc88ba02c30255d170c058a42c4230b82b74d235c3d41a190d10867c034101af01b360d8f4bc127b053f80175570e2262d0312215f90d8c8bf72e4305d55351017e8b76c2a5d6ecc88671be901330152cb86242d7019e0149e27b05a1f874c854b219e1c2f430d80ae02c9e152eb857455d0401d166c05d54dc6b84d859b0e0b070a2887e073d2e119a44c3a59152c8a4f1c23384087432e1240bc2b7d00d7904e0061b86abc31242a5d0a0a193247432dfd8698ac022152e85d65c16a245c10f6102e46d70387c1c8e37fd13d82a2d50bf037f602f621d056ffe8a76123007449be70e7a854ba17550ca0852102ad02abc701405e1435e235e91af6867c067d833f80d8806ca035701ad01aee0d9e0312a18914f60a29e4328219480cc40c965c0722d983a643ffc0c7c057502e40b2682eb217e06fe40e7a443f03a59205c8dae070f8391c0bd8b7fc1311216d03a64dfd80e8285d6456b830b8438ed7ba152c8538198621850e6442a5d122e0a5603a22138818f606505bf0219f01a5e0d86036201b283e548625464b213500cc418561a2c06a603610366c60a20a964328232bd4c448542030d0c35514748b47699f05d545d737cd833e01b108294c2b186f42a59152e85d5422f013306f7685ae033c0293c4e700625436221b190cf80cfe06b38365c4e482a5a152cb774059b0de780c4a86c44362a1b190cf80cfb067f0359c1b360d3a06838365c6f3e19321bc9a401d371a0e864527830ec24a2377d4593a2bd864d41358278c2a590cec05500bc82de4d1b369932433e01a70279419f01b365e42152c8678054ba18950d8a86c6467d833f80d800d0706cb8ddf10a42377d443f039e914ac07445396a26bc0c600af70be5377810ff0a965bbb021fd149c074c42da11ce843f0d22473d4309c0e829932059b0229c119e86de43702369c0db00e6603900401c2dd21752152c8a466ec10c27026b1e1e86d701b59ab5c2a590cf00a975b2e83a59099813981ba6add590b5cdab60baab6600312a1b1919fc069906cb813a10be0326a0baab7091b9e8dd091a5e8699433e033f80d7806c612f085e184e7a17554f608bf602fe1e30854ba16b86d6a86121b8e21564200e8e66439aadacc1b4e06d80743237bc1bdc35054bec0275c0d788741433e013d51a5e09a709d10686468721a210cf80cfe034101af00d320d8f31df0a97422f04e606e12370445578dc280e82b711433e034bdb8641af01b36370c434ca33f92f1413a1134ed7ba6e021756152e9932428283a192fb0d4160baab6d603a0a18506dbc09cf42742135013bc36f95a1e86c4854b217550ca08fff03122d4ac0bc286bc46bd235ed0d7c867c067d833f80d000d270355035381b3c06a20657a28380a840cda0553ad2f51236263a0baa8d2f434ca19f019fc06bc03630d4ac2f0c2a5d114e36bc1b39a4411134e0b860274217511a5e8e3e439021c850cf806d5036c01b680d7806f8037001c286a0a04f642332157913f43a1a08028a97453d029ec21d0912106d7368682eaad660312c10050e689b8d46d70221c08824d1a08028a9742eaad4540e82b6600312a1b110d8a86c6433e033ec19fc193206cd81a280d7406d1068d01a641b2e04cc09cc0273d09d089a704d7817c00e888a7604538da086ce69007473321cd11b4e0dae036f01b5808cc88cf442d3221854b22a5d0ca08fff052b039e9192c863c02da01464195e85c009c483339153e247a152e910445c3017510e3c8e3e439021c851b4e06d5036c01b681bd606f8037001c2809e8846654db055e9b2b05d5836c02e188d2c17556c56b51503a0ad8d50b5c365245ef013a11a5ea5e60d330a974312a1b1919fc1932034c8133009d089af059b0229c0e888a761b1c8d8dd200e8e66439a2369c1b5c05b5036f01b581cf4b56b119f0a97452b360e88d20d73473d417556c5e062549c821b190be24e860baa85ee05ef04ba457f4d6880e82b61b42d709ec10baab62242fd02fd888ac17550c48a62d0363215f919fc0bfa235505d55ae08d835186c0624436221b190cf80cfe06b381a64139e8bfa164f05b51cf50a9742eaa17850d788d7a46bda19f019f60cfe068b81a581a5e0d4606ad035780d8806b406bb83678139e84e84312a1891326409a704dba1848099835e21aed22abc166c08a704f7237bd0df08da7036a81ba81ccc0e3e02ea2d22c5d3c19411ffe0cde02c80172115f4857e45af0ad683282d73815fca29e4328219940cc40ad65ae6211c814368516693335cc45b3874c873d22a5d166c08a708d222c9914f40adf187aa3a6d3d0ad5ae152e8ab7055d8401d0e688dae036b0d6640c4a86245ad809ec10b6a05b1073d23a6d6ad6be3a0baa865045fb018680bf209cf4697a1a690cf8068006cd81b30195e8662192d05d543282d6356b32062543122d4ac0c280cde358705d5436221b190cf80cfe06b381af00d3205e144e7a2fe817ec2c9e093085d543282d5d5127e07551ac1018950c48b52b030a263782eaa1b110d8c867c067f0359c0d78069902f0a273d17ecd3ca1b4e0e270b1305d543282d5246ac68c4e06278d5a86ace92bc192d189031111dc80803069a434001b3176141001139e84e8427097cf9aafa17550d88b524237f0624461b010010baa85e1435e235e91af68d7e433e033ec19fc0682069781ad01acc068104e7a13a10b0a04d51a8d081a8200212610ca0846a046b024f80ee23533435e235e91af6867c067d833f80d880d4e06cf018950c488614082523369a5ec17550bc2b52b4362219f00d640d6702c2af1b82eaa19410c4a8624430a02fd80c345eb2080086c44363219f019fc0cf7034c8273d09d089c62f9f04004214810b059341a642dea472a184e04d62275062543122309c83fc10010d788d7e433e01a081a5e0d5e03408273d0afca81e302f05d5483f817850c4884e0622f06c44363219f019fc06bc034cb0a6824ca2a5d14f40a77025a094492ede233e166e1f26080084984447811242ca4114827b47640328c2e18114c1af261150d1e4348219f019fc0d2f033f035eda6b496ccb8fc1265152e8dd706fb8255d151e08ba13ff2f8e200f0dfa06ff0142028841755626009cf52eca1001139e96f5655d0400451d22fed10ae1202698c24be2e16c38a137445661a6e0d3a4b25282e0933104449bda1d1820021755099c099e3c4f099b026709ce854b2150851bc18c464b42a59140e0a965a5781d61696027bd429404d94674a1da269342a5a152cb488454b217550cec100753deabe38175c0a4f03b529be54f5e1e33032628ad03654276c27d42a590eb0b4995a4b215499e5c2a59123e855109230d17468d2346d0cf80cfe034001af00d8c06b053690a9642943475824cace44328cc2b187ac2cd8148cd21212ae8481082d34730ed10aef082d05d543ac285f10be00c9a4365236690cf80682035301a384edc27b50923136513241390854b2cf1c67903428433c0d13d10ce34595a3122cb80baa8650545aa75300ca409cf4d6098da87672cefd27589e8502e281da918f433f2482005a582eaa17850d78867c06ad01ad40d7206ca1a1622cb93d84d1301d9c8b2e4ed7057a1a1a217e067e4867c069d835bc1b36337f03b527a14186c33b26879262252f411b9827111bf854b22a5d6808b3f54c87a141467f2109d0ebd05d542f0a1af10cf80d5a035a81ae40d940fff064d218b80ad44c4e0baa875859e58d08409228d1750c891bf854b2219c2fb20ece59e627a1467ce85f810c8891994edc0a9f19f9219f01a760d9b03690d0111c3e8dae071f8432d204e8ba745bf0643d0b8a176b430e12ab854ba30d867ea990f428281d7909c004fc59fc8a2d50b1ca6ce0ca08652030a06b043114409d1b5c0e4767b705d5434b034bc0d940c9a4326218c40bf805f90f952cdf84dbc17550bc286bc46bda19f019fc06ca06cf032690c98862e031e104a8200a17590bd88ad702c0a2bb8082c9359422882e182352233e0aec0aee02f622b6820b4ce843b542a59154c33c12f2104cc152f0a9745ed0ce400ed484cc19df33a886cda4d112334ce9c200c2a590baa85f102b302f7c1d9cb3b219d02219c09d0869a433c19b4824ca1c391c3e8da706d701ba81c7e10cb45d3a2e18b50c5ce19d2c11080888105a18be338019350e47039831b399bc075882eb21594337205ec424ca19450e448e4746d3836b80e3c0dd7039a0432d174e8b862f230a96433c06a350c7c06ca46cb219f019f60d6f035b016950b4c96f642c61365826b0309c2f9446c4b7b431e93cfc35680d6a06b90362018890c28862e08008498454b2ca8d154c054e054f81310130c32a91994211a008d2046a046b0235c0e780eb603b203b780ee433384433821f81d9c8b3719ab81755660a05e1427106e6c28d4c6ac583c2f68669a8a9742828643d0ebc84d604df0c4e923647caa0baa85d64813a36b81c3e0e4702f6266e50aca333d028d21a990cf80d2f035a8cca4f95426f80ebca58402ea22df89ae417553216849142710345d0d188d1b433e033ec0d0006bc035b01a680bc2b13209d105f00b430400424c2cb55088c093f073b839f80e900ea603ab0201811fc330b19828cc540922868e434103668d46c175508e418824271017852718867c069f81a99975418502794219c10fc048e074b24e6066089b9a0d790a9742eaa17596588867c069f81a981b3632e444df013881d0c85e142828961017b4102742ea236b816fc0e1f0723817b13372856519748283881b4cb6918cc06a542d121a086b7417553100a47243200c6a90bc28d4744d7833ec0d307caa0baa84e202730178518cc287a093086505961a297c11fc32ce5962b130820021755657219054271013840bc2b2ad040d26e6867bc1b28d46ccaac08008498447f0128131100d1e433e0345c1a5ecac6080086bc46bf219f00d040d17069781a04092289cf42388138440d411c44ef05bd610dc087721330650465701d480edc16fb4bd49226854b2c59465268752047f0ca6562608cf7433e01b1194a42a5909248d1a467f01b180cf05bee64ec3278193d0c4b46440886e043b8c4c119ee8cfa433f233fd0cf80cfb067f01a001a2e06aa06bf81b101a9c06b806cf01a8811fcc78e1d1c0762645f0446073bb22f820021261152c8a975918221b810ee08fe192da223c0890093f0c99214141d0c89be02a0013e50d3c8d3e467d833f80d400d4f0f0bac4e909a8283a09308a9743282c4c119ee8cfa433f233fd0d02867c067d833f80d000682068b81aa81afe06c406a701ae01b3c06a206bf0124111be0472191ea297c627405050f4b0a0e0bc80c5e484cc2a590ca09099453782a9d150e0caf4c60a185009f0188a30f2c882641c88671909023f809248d174347219f00d0406bc06cd836682f20c61208820887082d040042eaa23f809248d17468da19f00d000cf7035e01a68139e84e1027117f48200212610baab2080ca10400424c217550ca0b1e618f7a297814be0745047f012491a2e8d1b433e01a0019ee06a6035e01a68146ea770432001384bfa45de8bf8c100108e4092650b12345d135c4732138c178611fc0492468ba1a390cf8068206cd836682f206a3610dc0877043f31dd824825e4011be0472084ca28398bcc100109308a9642eaac67d111c093f03a403a980eac1398047f019e0359e1a8d431f01b291b2c8d9a433e033ec0d040d3f035301af01b360d3a03470124108e40a0e085f028dd4f408e86453f8150809bc04e20273080cc413817860bacb1ab13ef2327d160e8584430102fbc2f6460382eb42a590baa86504320031fc0bc28caf44d78319814dc287a08e412420800849843282206919ee8cfa433f233fd0d02867c067d833f80d000682068b81aa81afe06c406a701ae00d200d9e0351035f8630a8a5e320508fe630105d543262326918f45c4609308490446f811c8141c1790025022a590baa86504c732150409c404e6051ba2a9d0bc28c7f0657a331c0cca10474311217c916360b1a059d05a4820021261152e85d54234011a408d408d6046b81cf01d6c076403b7091991a2e868c468da19f019f606800353035bc0d7806b6034d0c4dd10ce087e076722cdc6274075e428289610174e85d442e282df80b4a85a0459fa190017be1786152c854004df277082eaa8589139e84e202f0a17c00be216860800886e043b881a8200235f9303686820437021dcc2d446bd3d04c48c0ef885b20fb90b5f02da0efa859b9753833e01a48258c12610d8886c5433e033ec1a3c0d262e6f11ab0d8d040042eaa1941157e056003dc03e7c0f90857c5316a35791abe86b0433e033f80d000d9b036301b30ea0c336c657c1a540d5886720830206a0ca08c9a4326291b918bc0c7726ff0c3626c1042604270a3a93d7a7b2859b30dd824ca2cdc4fc0971f52ffa36b80dac0dcf0daf296880dbc99d5226b076a582309ebc326424bd125cb0d24f3d040053e4a63e009c2632a166e113346d701b581b9e092f53b8892e82a0026f8c9fc189126f6a6ce16be6b3e0802881b0423066e40b02857944830121450029f2c332b0caf431e0c96985d87ca94268499820021755157e056107cba1f290f60863105afa8f18200217550ac0056107cba2d7c0c7c1a8d4b7585a6854b21ef91ef4867805afa8c483610bfb824ca2a59094204ac033c309e884b17b0820021755447c194102f0a273d09d089c6446b0499454ba194560b88966053b829e80a7c04b40497a1b991b9e8da706d7039981b7e0e3f0330219b06112859a119f0a9647ff8c1dd398c07e907eb01d401db4079103e001f380f4087b443ec2281852f0306547ffaf35854b23ffc60bc07e907eb01d401db4079103e001f380fc487a043da21f61140c297807ff8b554152c85d5429309be5175c2736430a28b5859b288d92e405d696522b9706082304458298c1501f5c8b660fb905b13365059918278a97862f097a064b4a2500abc849957a7824bd0964c11e19f606c04cd505992349076845af876a87ff81f8916be3eee152e8fff17028be385fde848418098157914fe303103f483f580f2207ce18108c03972f4c09908ea092f46e721b540ddc30090328ac01559ac0ce60cc1065157408bd390cc08b875ea504750497a1b991b9e8da706d7036981b7406ea06df8be651ffe2e5e42cd1b7383842b9fd1b5c047506e7892f8328aba045eb8066057c4af4e859b9c6c8328232bd27047886152eaff942a40ba0508ea092f43732373d1b4e0dae06dd036fd7ccc19451ffe066057a7211d4125e8dce436a81bb859acb97a152e8651449721b991b9c8dcf46d381b541b5c0da6036e01c100e2c0718038e0396c0ddc072c073781c201c7e055e453f8be7d5138859617e78bf400cc0af4e45c3afc5973806518328a18e819cc0660433082e1c0ba485c505a78bf1108ea5ea20802841657aa819415d622e9117598be9d08ec2fb3031c0335d0c2411c617d52189545401b12152c8a9742eb21788191e854517d4a1408187628b80ca107a945b307a882eb225b95f4085e20647a28f808c4219a5ef8175a1ffe07e907eb01e440f9c2f985cbd089f59032f940328ab9c0172ea0ae0ca28ce603302be2508ea0455530b0e6653eca369c090806e6125d040157bc024b90dcc8da706d301c580e30071c020b22bb8172e059c16af05ec4647030185600152a08028499454b217591ffe04840242816a8082c8da6436a214901b4e06d507dda1b980e1c0e570397024bd191e88db023b0259c17fc07b44583218c576ec10051cdc8e6f46d381b541b4c0dce20610b8717a90bd3c49741005090805a9589f0599513904014328abc60125c86e646e72373d1b4e06d506d7036981bd606fa037e01c100e540e66037f039bc1b7e0416433023ffc5e322f345cbd0b661f77040145c38bcbc5c3a885f118f0401424ca1759187e04b20229027585c3a8578042f810c80bd88c3e04ff0152950528a0f46370335d17dc144a186c05700b250aee5c3b0401424ca2a590ca28fff0242010594fb20da6436a21b590cc08da7036a836b80cc206e6071381c781cae0e6e071d01c48125e88db023b0259c09642ec703f483f580f2207ce07dda1ed116cc052403188bb943ec419415d940c9643652365d0cf80cfe06cd8ba210d8c0caf466f062482eb2bb740b0c0b97058b2b8ed0c2c05760bd90a9642eaa17591ffe056508ea017b10c7005f80bd3246b00c2407a0426a014d451780a1e42f0a46f86a3419410c7827f0195f05d24865a17140b2c0b375d7d05d5432823138189e325a5d222eb117598bae10f948b660f910a96575a8281d757c3c6916cc3c5e1f7e8b661f6d0f7a45b30f77854b2ba480c7022ae4309018954cd206c44362a1b190cf80cfb067f0ba211a8e069908d606b405d2c07d643d923ced18be04da029a8a1e85b301da00e98223e1ecd0bda5d1f07d945b307de82eaa19415d10867c036201891186c98de0baa8650435e0366c0bc28caf430d29b38328a339973e410051c1c90340e110a974328ab9bc125c86e646e7a369c1b5c0716038c01c200abc867450570401424ca2a5d0908041646d321b511b4e06d5036f01b981c1c0dbb0497a15790964054859030fbb45b307d88200a2a5d0bac865147ff8b3ac0fd20fd603a803b680f2207c003e7047185a4c2d5416fe2b8145c5c2e35432c01908193c864e45f3817b1508a0bff02af219d05c76041642422775836a236bd0daa06d8038c838bcbcfc1759595cae09064f2193917ce2e270bd90401472f21cc91b4e06da06d301ba4818417591ffe2c50464f218d417fe07b4570ea369c0dccb85a08028da6038b01c60082c859c02420b5a8200a1265152e892f44972236c09640484020b236991b4e0e0e15a9855e82eb2321c55a42daa0bd907224723a1c911b4e0dae036d01b981bae06d950350401424ca17591ffe07e256c70b2b95b7285e216f4a39790e60873246d3836b80db40da606df81ba56d642a590bac865147ff8b14118b40ccf031a83eed0f688b5e03ec21828193c86440301014885ba686e8436c01c400b342c1e080284994497a24b911b604b21607a21785b928596548b0a9742cd02c1d0e1c8e1e470fa369c0daa0dae06f581be80e080de7037c01c2056ee157a0802849942eb2b6a05b5405ec439121c911b4e06da036f01b980db2092f55c6092e831a0af14327410050bac8fff072f2397d0e62aad206d381b540db02810140481c881cde07100497210590bd891d40218818d01f768cd745af02f98160c1f6209328651432c0b6150e6486da0374824bd0964ad7e5ab40401454ba17590ca28fff16b0024bd125c847607dda2d780fb0ad6b460b03279193e8ce6064302fbc0abcac0f4384210c41b5c0e1f160d0a9742eb219450bd8872246d3838381cae055e431c8339832742a5d0ca28dcf5408236b819cc448e1ffe0641064f218280fb08b5e1f770401424ca2a5d1ffe09670497a1b991b9c8dcf4374a369c0daa0dae036d036980df80716038c01c881cb60e66037f036fc0e100732020b2157914fe2d3103f12b4215a14859615060a8883da4194509082d2d02e2066082eb2194519cc067414082327917fe2d6e152e84750497a1b991b9c8dcf4374a369c0daa0dae036d01bf00e2c07180391039981b6c06ee037f039bc1b7e070803990157914fe2cfe1685011544b741265096a233e0ca28fff0330219a01f76864e562802d780c90aa270fb1049942eb219451ffe0596150601ed1544406605677017b10c682c7c464fa12d417d45e520ca2ac50433417a88200a2a5d0ca2acd5440d811d4125e86e646e72373d1b4e06d506d7036e81ccc06ee06df81c200abcac88033022e1cbd441945579a2c77165722e1c57c0865155faaa1d058a08ccf1631810050932acb0020b2b289096404520497a1b991b9c8dcf46d381b541b5c0deb037e01c701ccc0de7037f01cb00e100e3f04eb01731459c369950921b520ca286605562a1cd158508dae205904004c7c02069135c13a253d8ac9b574d040144838121010bc2c28160b22e1d562c1005152eac7a440d811d4125e86e646e72373d1b4e06d506d7036e81ccc06ee06df81c200abcac80424ca2a5d0ca2865802a40a095096a08bb118f0651433022e1c2e3a25ba0c6810a019af065155e68b1b90cb02bb643208a22908ec092f46e7a36b8170ca09657c0abf54328ab1912058848506d7038ec1c7e07342f5f2c2858950401424ca1945190e0484020b236990daca7e806d3836b80dcc0e160713839780e24092f42b70b1302188175a082c85d248568da682590333cbd94100558868484020b236991b4e0e5e588104015607a217960dc100509328651464381210193c864e5445210590c1406680667836990dac8da706d701b981c2c0e270389024bd0adc058602590b168328a11d8125e86e646e72369c0daa06fc073301bf80a100660431a8511824cab004125e896702590231d0dbc86e046d381b600e3807202f4f0401420b24d3048b41261152c8650468f0366c0da404a04657a1504171c061c0ce1065143732373d1b4e0dae038e039981c7e5ebe080085d544d7826b881e410050ca2892e43732373d1b4e0dae06d301c580e30071c0733038fc082c866045c3817490b98859c0643815e05ad417590bd8aaa04391239191c8e872445c38369c0daa0dae036d01b980e3c0e3a06eb81b64125ea865125d05d642f10aed85540863405c38af1450e8193a55a410a0066ba5e981cdc8e6f439c2369c0daa0dae03750396c1b9c2830156a092f824ca2a5d0ca28658143e233980ce4055e438421c291b5c06da06e781c84125e89670ba50401424ca2a5d1ffe07e907eb01d401db4079103e001f38238c2b8b02af238390e10870946d3836b80db00da606e781b80125e892e423a812c95bc429fc0802849947ff8a8fd11b60475023b0259c096407b455b521c890e488da7036d01b780dcc06d956ab2aff082d0a9647ff826ec13dc07a044eb014d409a828a6450f218641a8e903f0c4905d64328aaa48558c865815732178856322b5f064f22ffd5a9c10051cbc873043992369c1b5c06da06d3036fc0dd2041648c888c7854b217590ca28fff0305018000bfc07d842928acd51b4e0de606f7839781376064e462d0333c13dc07a0429a81350143c8d4646a3a19f019f60cf7034c06504274410050ca28da6036e037ac0df406fc038201059141e2b1d04332231d514c8dbe46dfa27590daa0dae06f381be0219089bb066789ee8200a117010bc28290a95040142eb21910190e06020603018045614041646d321b511b4e06d5037301b9145a4abf51b5c0dbf03830152955fe092e43732369c0db8045c10cd2aa108032ae80ca104014328a373c0de810c844972333c10bc09bb0463a1b791b7c8da7036a81ba81bd606fa038201be0514489ee13ad067e531aa65982eb217b10c682aa955690428019ae97a60737239bd0e708da7036a836b80dd40e5b06e7040b0125ca8010c910401472f21cc91b4e06da06d30396c0dd20416449721210120e1922557605d64328a198155408e66439a217881b4e0dae072b99d68200a17590ca28ce61554a178850fc8dae06df8231d5444092e442f010591b4c8da7072b83979259c10054f2ea8101404836b8125c841646df82178463c10050ca2866047332399d0e688da7036a836b80dcc072e036b040b054e49e5e1ffe059615330aa34165c1f620bac865155422182854e08ce60301019812f3c2c1e080285d64328a17b1182c2a704673019811ccc8e67439a2369c0daa0dae037301cb80dac102c049729e78324410054ffc0c9e53f4024b90e628416421881b600e202c1e080285d647ff82cb80fb0aa574737239bd1b4e06d506d30397c082caa24152285ec8200a1759549605ec43050a914082c8da653f42369c0c04070e160f0c161512247500e628584436c0710857781828160e8e1f46d7036fc467c24bd0dcc8dce46e7a1ba51b4e06d506d701b680df80716038c01c881ccc06ee037f036fc0e6429780328a3ffc541807b4551129c182eb29ff92fe48634060b0c9f854b22a5d0ca28fff03360152019cc0f5753ff0148820f807d84ca0826f8139e8d2f434ca19f019fc06bc06cd81b1884641261152c8a9742eb219451ffe050914f7218d40c6c066042f6216700ce80548067303d5d4ffc0c9e4853841f00fb08bff025022d580fc48a460ca0826f811fe620a0a2297830a110a9754bb024bd0dcc8dce46e7a369c0daa0dae073301bb80df00dbf03840157914fe1ad00200217551ffe29cd44cd81338133c099f039f01d681e1c0791479301e58f00c3ffc536a07e907eb03b680f8007ce08e30a5e00ca2a9ad14df019810b8808a612dd0a9747ff819b00a9026f947aba31ec138e64e213f4275e166ca2724d2018960baa8650435e0366c0da412ac0bc30a96454ba19451ffe07e907eb01f000f9c29994281028181eae87a042a401148118e866044b7227e80cd213da0baa865147ff8a5ed0d948d97433e033f80d7806c60312a189153088bae061389be50f40866c022b019810b8825ba152e865147ff8a2d520fe066108868f57862f018c145ac32690c988630504f05962ea92944152d0498424ca2a590baa8fff046d811d408ec096702590a3f80fd20fd603a803b680f2207c003e701ed11f7685260318832690d948d9646cba19f019f60cfe067b834780d4c06b206b381af01b360d4706ad81ad80d740d8706ab81b180940a91642cb0a4d40bc291c614a0a29b80a6a061525450498454b2175543280541063d82a9d147484b9025d02fe817ec5bde17b40a964328219451ffe29204537014d4195e87a043360233d0dbc8dbe46d381b541ccc072c0737819810c7046b20800840147ff82879136c04da040d21e810848197d082d0fff1488a471826ca10472f7d0a9642eaa3ffc0bc2a90703ec2281c0c4a8624536f26a28200215e8238c28b54312a78dc432aa6c4441d856a820022a590baaa8d4146ba149851c428ef1467a2afc0ac207ca431883269236216860baa865047ff831380c500ca607dfa32691b2c8cfb035b01ae80b8216820baa8650460d0306c0fbc8631064d2365d19fc06c6145e862187b701ed40f60a33e080085d544cd8267c396c3c6a517a27b114620a328238c9ed2152c8a071463218c139743d9918be9cba0930865042970297c1ef48f5e4318a1ab82cb25b382f9228790d8286800d490624542884e8c362498893d84245849741265152e865142e9212d812ce0b8702af2a1700c72866044dd02a38c7ac1005120e043004ff054a8200a36981b8e041644838a18c2a5419450dcc8dcf4828a369c1b5c067407331d8f824ca1c210e148dae036d0373c0e4296ea09328966025b1997824caa1f91b5c282544b3824bd1b9c86e9436a81b680e58073249670e5a039824b3824ca9e5d50200dae0497a259d412c2a590a88a19209328e5e439821cc91b4e0dae036d036980dd4071c071f81ba4125e892e44b38a004bd3c2e3c33841005125e892e54008a05d50a6085e13fd049946e72373d0daa0dae037c038fc09ec84b50ba50401421809168312219c12f0c1b1216fe333a1b4c06ea0d6e895782e505ac86d381b540e3c0e3a2f4f0401424ca38391c1e870846d381b541b5c0da6037501cb01b9e07300497a24b90c9ca818020b2120412ae84760c73092f5416092e8d6e811d84abca0a824cc16702d64a008816424b92e0e28fe152c85244f7d0a974328a1c201c7e073402af243d02e94100110f40afe441d84e88497aa004497423b831cc100509328957448b211d40dc8a580082d05d6437321ba51b4e06da039101cc93ca417591b4c86d946d381b681cbc07244f2904824f950401424ca12113e641ba54ff286da030501cc864f417590dcc86e946d381b680e44073202f62305864f417551b368d9e433e033f80d880d7b0d65862482eb236990db28da7036d039780e48180e193d0b37205d059a35e9073013cba182864f42a590a8013f208028499473321cd10e6c8da706d701b680dcc06d606ed024bd125c84164483011d44abc63e04e7c1261152c8a6e080c218c80a2a0541050da239c250415c42bf431ed3d8410010930846902350235811ae049e024e27ad8273277093d8231ec4bd019320a482a5a4eca194218f40c774df305d553c8818910d88867c035301ac81ace0d76035e017854f3a04e213bb8a96857385a68242041682eaa2fdc18ec0c7a07ff81720ba0c17591c8e073002f62327917ce193a0baaa78b0312a1b110cf806bc317505d5430e09e151b3c8cfe06bd98ba8328232bd4ef886b5435b219f019f606bc0362a5df83b4219410cc806620b41181509230a3b454d051c85ada24b90e308da70dcd11a936bd0a964523851a854b22a680a9c919a0baa865053b1a9c0935a027554c4526f94329273782eaa18950d88867c035e01785152c8a4f02eaa1941175c2622432909d110cc40664064d236591b2e86cc467d833f80d000d5b035b01b180d6005a0031222b580bf415f20baa862552ca81b150d8c8cfb067f0356c1abe0d97032622fdc97342f6d3974986c2eac17550c4a86c6467f0365c0c988bf7131316ed92f40c9a854b29c780c4a86c44363219f019fc0d6706cb8293c0ca0a6f943262336819b616520c240a9642eaa9c090bdc0c2605ed8309c0e828b3604538233d0dbc8dbe46d381b540e22071412f406e640b0c0c9a474da16290a500b86073d22dbc8d4c2a590baa85e1435e219f00d8806244527878e112d4982130949bc90c382656454b29a5c0a48984a080085d55316899640c488afe42bf21b110ae2067c040d21af0159e17864ce0a6b8536fa367919fc067e328326dc4da70a964293262682eaa19414da485f9030d032bd0cc49b2a4be686b20b0b26d1132c994182eaa19414d928c2605ed832bd19b426140c9505d542f0a35f90d040681328306504331019902d1410053d16867546d3839d90dbc06d50467a1b50b6ec17554c902697134789aac0bc286bc433e01b100d9006ca0312299d1321417550ca0a6a21316818910afc86c5436322fdd319c17550ca085fa02fc818680afc8caf4358219880d0006cc0c950d9b46cf219f019fc0d5e0362035ec4bd618920baa86505341815f91abc86b05316a19f00d0006bc0366099b82f0c10010baaa67b4573017e84c5a26590bdd8afe82eaa17850d78867c0362018914ce48a9642921e38854b2293d12d499a43282995a0c3405f90657a18b83254317c2f9433dd0cfc867c067f01b1031b618961b3c0d7e4bbf0d5e46afa98b50cf80cfe035e0366c0d8c977e19eea63b0cfd05700bc30400454b217550cf006254b76a4e410d88867c067b81af00ae005e14567977682eaa30980bdc0bdb057f297f5316c2a590ca08caf512d233680a4c0c670c95067c067f01b101b3c989e0bc28d7b467f0367914f433ec19fc06c906cb81929433e97d21abc8d5f433e033f81b3606c60bc80624854b219e04c4292ca328312984b2d05d54328298204c248652130c0178544b41e200d7905d55309a2f6c1934a5860d95128b328305d54328232bd3c70867c035e07ec80bc28c9a48dd904782eaa366d1b3c867c067f01b100d940d7b092986258813a4588497419411abc86b0433e01a001b3606cc0657a336832541988633c10010c4886c4433e033dc1ace081a42128b2782eaa2bf92f7a15fa0d948d97433e033f80d780d9b036325e0861b06248312217550ca0861c061b032bd208e178609c417860baca5d30ca30499472f2974489ac18a818ac193a093287304399236b80db40e3f037482e9d097c24ba0c9c8c9e45f38639824ca2a5d1bde86f846d381b540dd40dce07078255d338e24ba206a24be0ca2865805c3976786d707308ce0095784bd0957824ca12c90d442a5d0ca29b8d0886a58d86d381b78daf45c145d341005152e881e078321dd514f40a76023d171f824ca5c7d125c89660daf219450dc09121436c033588d2c36980dd4402644b41892152c86780d60862582002126113cc84f0444704ea854ba78480abc97ca4384a11700db086a62576650623b417860e3c901d461f0e3a52bfa1b5436a41c711c748da7036a81b781bac6dce152e8651481725d4c49020dae036b037e81bfc0e47072d01cc04a48a55f4276095950cb00a7b1261a951526942a5d0ca2866042a40157914ec930a08028499454ba17590ca2a54052aa819810a9025080abd0a9742eb219450cb0053c031a81579193e854512a281751170e253f08642142017d414420e40a30f436c094fd0dc0631a49f294aa0802849942eb2134409a405e8129a0784812ae86ea4856a4c3854ba1945187e0554066b017510e3c8da7037d01ca8bbac1265152e86514330215204a36157a09328a974328a93c049f2066042a4015794a1a2512471f21c810daa06d8070381b8014fc84b4119f049942ea22e9d096c0b9649430401424ca2a5d0bac86514ba5029dc12ae91210375237591b4e06d5038f037d8174e8ce70f142134409a413fa093285c202ea21c790e408da7036c01ba80dc05d5e08028a9742eb219454920a49c453d8134009a409a6125021441199e0668089284f58200a2a5d0bac8c3f0557019e4200e8e674dc6a1b5409a204d202f4037d81cac5dd608028499454ba17592ea624811257a92c94984a49c453d8134009a41e121244817082ea41005152e85d64328a19810a90055e453d04484119e9e1644f3813440bca247a031c864e878303ced461e604e09328a974328a92801e0c230f02ea22e9d0b84066042a402e580abc84b612388957854ba924114f624971187878590ba886de481ea2b382eb217940c7005c208d621751211a39be152e86514330215200abc8a7a08909af4838f238f91b4e06d5037501be012ae845209e90e66439b2369c0db406de038f0376881242a5d0ca285480338819c809fc8ba7485686fa847f0a3a8375229f91b4e381a0baaa469064d219310c6046ea0baa8606030205e1906a87588f4607dc820021261111e044813ef0a964328288f0470886520330829b818bc0c9a4365236591b2e8d9a433e033ec19fc0682067b834781a6e06bc0342834e81a8e0d5b035b01b441aae06c60347086bc09308499454b22a5d48300eee4743013a8244c23144553a483014fe07a8520e81e65114e08cf436f21b811b4e06d80375039980e12100702af229e812ae912144b7816d8094087aa446f023f82484185009e484f0426c8430444f410050baa85d651ef230d80bc28bda06130554516fc240642b102b1c0e9004ea0bb72113009e444d244ca8dae036b08fec119e9e2842260229c1cfc0f06427504f2824ca2a5d0ca28c3f036f236f90dc08da7036a81b600dd4071107330381c0e280729038481c800b0c1007033022e990a900b9602af2255d47300a7a030c058a82eaa17590ca08624431122cb80c2406140332030980bc285f811cb08f301dec0775077ba8e443bb42a59244c23144553a29fc476c0f9611dba401d1ccc8734439b2369c1b5c06da036f01b581bb408cf4db9a229c78343c6d1d8c100108e40a1e42d1210642b542a5d0baca26546d701b581c8e1e2842f621b791b7c86e046d381b540db00711070381c500e12058602af28e600b128565056b846cc3eb4229c114c29fa0bac8e7e03a403a590e82a2654453836b8119e8e47036f236f90bd88da7036a82b5c0e220714226d06504328a7df84610a309115608de80cc0a334433613a3824c219414668867c068f0366c0da421b24657a36591b2e8d9a467d833f80d0406b6035d0361c1aae06c60347018890c24234311a6a39f80e900936073d2862444ca85c206d701b583c5086de46df2369c0daa0711038a01618161e856508da074c824c22a5945569226115a82a9d0a6c04a045c7818f03384100109308a9642eaa11a408d408d603ac2835509228a9f101b286bd0be004d40c2b0a96434e01aa81b0c06c40365018891934864c4318018550a6a2325119021350fd1c10010930888e0224013504efc19414556a31c0f9e8caf854b219413ce6866e06bda2a9d19fc0690244d040049bd212493c3884702f09071e43902369c0db006ea03701b738bae8499854ba3bb91d0c075e1181219e9180c8ba845a68bfe0e3c1752152c86504328a32690d948d97433e033f81a3c0d9b06ab84898195e866c115a81981154e8e66429a8369c24981e66152c8650516a21c810db006e00467a8b4c193486ca46cba19f019fc0d1e06cd8355c244c0caf515a82a9d0a6a08a70f3322d2431887a9824c22a590ca08c9a43652365d0cf80cfe068f0366c0da40d57036304898195e861c115a81891154e8b2e029b01ea1094085c205c7817510ce085b6063b87aa82a10a9688d70a37824ca1945170e0cd60f090957854ba14f8f2a48a90328419411dec077507772898c1deea29d512d218c0193486ca433e0366c0c3832be0ca086515140a19f01b3621b2513fa32bd1b2e866c067f01b180c448612061381dd9114e08cf436f236f91b4e06d50388839980e2805860330217082c541b284452326a0baa85d64328219450d780d9b02f0a32bd0bf012a243360184844ca8dae036b0391c3c5085ec436f236f915ae0da7036a81c441ccc071426250dbf0baa1bfa82eaa892444b4225b433e01af00bc29298248306c4248305d543282893c195e8d9b46cf219f019fc06ca06bd86b2c326417550ca0861a066d01785433a19320ca08630064d21b291b2e867c067f0366c0d8c0caf430e12418ca0826bc274448c8336022020fb587df844242228446909ae103506505114832690d94867c06cd832bd187421c644d7826f8f95418c43be4884d08008498454b2175511ac15a7506aa2a7c406ca1af42f80135009cc1382110aa19f01a6e04e93c4f0d8603621e4d8cb516dc8200212610baa865044478112043a2867c0365032690c601382096b8178524c84dfe216632be08008498454b217550ca08652053703178193486ca46cb2365d0d98867c067d833f80d000d1e069d81af01a8e0d57036301a100d3421af10f02223c08900c3b0311227d9184c04e00bc321ca10eea6550bfcc1755187606224613058f00bc284e004fb2273d139c845a04d7087f854b219411a760d9b0657a30e8150e27de152c922602a00aa785f50584854b217550ca086ca46cba19f019fc0d3b035e0366c0da406c602f0a32bd0c488a87063b019c10b1c09c709f90650435e0366cf96c100109308469046b0a1b864d26e0450dc1b804674259c35e4233e18ec32be1b2e8cfe034a0355d0ce41c891b4e1c96152c85260c9911b00d790498432823ffc14bc0937049d82638c814317850f41261152c84b8255505d54347248c10d0405f906cd064c90c4815a859fc3ffc2e0c17550ca08d17468d21a390cf80cfe034101af00d8c0d9a0f54064c820022a5d0baa865042aa82abc3eec84de107822af8157e0561074783b1c1e2c0f9f02028176442c09226468f21a450cf8068203650367cf8b4605827441c805d3c471842620c9a4365236591b2e86cc46cd219f019f60cfe034001a081a3c06a606cd81a280d6c0d57034d01a38152c8650480da84f8195e8542031e02a9d428205a10f95048c051ba1428f5041261152ca1360553a1504145e04a049ec0490824c22a590a7204a049ee9e8d8328226f81e9ca0f10f50084384224064c4d46814641f2e945e0657a366d0cf80d1702492124110ce087e046d81f210b6c0b370f42878a11b7c91a9436a82e18114c74b20ca086ca433e0366cf89c1261152c86504329015080c78064c4365236591b2e86cc433e033ec19fc0680068f01a980d6c06c906ab81a68146e8c674553a406d08f8048c059fa12c0250418c43e542a5940b80c9a4365236591b2e86cc46cd219f019f60cfe034001a0819ee0d3f035301af01b360d3a06a381aa41aae06c6034d01a3841a28a072df70400424c211a408d41242144c207e027120cc880c2289cdcfc2a590baa85e145ed0281c08008498454b21941203684e104df021f810ce0877040d2223808900e7e03a4024d81d0c8e9649cc082104138865202a108288154ea0a303a0a14e90a120a5a4380a1c091b4e0dae06d3036fcf0b4309c278c2a59153e048e048d02878141c28de093286504657a30982018062249cea1d050c32056504538233d0dbc8dbe46d381b540dd406fa038881c500a008586045d041682c4417590ca0863e031e03a6d40c832be08008498454b217550bac86504234811a811ac0eb603b2012450920886702a7028dd09c4087e031f018f00bc28ece43b5232bd17b40b3702db03098204e939d46d7015941c3e0e4733830400424c22a590ca091c61019a11a408d408d603b701388407a049042a7081010cf806ca0326218f0408c0caf4317076882eaa367919fc0d7b02f0a317c3b441a983f64863c146f0d174347219f00d041fb246cd1e448fe40400854b22a7c091c143209c209be027107eb840568c5e031807df8fd0c100109308a964ffaa1538153e04c404c3080610cf80d2f080da21dc2132888e0224039f80e90200f1d0d0d3f035307ec9141c063c0326228dd0d98891a273f04994328a34bc0d3806ca080da277c351a0867043f01d051d368e9649cc016d83d0686de43702369c0db006ea073301c80174e85d442e5187b820021261152c85d5432827f2d111c04480403024d83fbc064c428c818f00a301fb2433e0345c0d5404904553a4e30198e6b0e152c85d5432821b291b2c8d97433e033ec19fc06bc0fd9234e80d520d5702f0a19480a840aa745ed92e4820027f080c9886ca4366219f00d000cf7034d1fa5820022a590ca08519031e014603f64867c068b81aa809248aa7443b8331c103497ad195f05d5432821af01b3679d2080087520b7da1b110d8c867c067f033dc0d32081a443b901b820027e1c24c4100109308a9642eaa19413e7a0caf42a1018f00c9886ca46cb2365d0cf80cfb067f034780d780d3a06c38355c0bc292a24fbf82a9d3f0a8469046b050c820021261244c888e02240277c30ac7cb854b419411a8c8d47433e033ec0d780d9b06cb1f2d820021261152c9f52440b811a811ac076e0fad2281c3ec67d5a0ca08d2f434d219f00d0006bc06cd81b30f96c27391a5e8699433e033f80d4c06bc036307a9428e432690d988680034d1f2a84e7279b81a5e929920950400454b219413e68840a03a90281c139c8d2f434ca1a690cf80cfe034001af01b3606c60366032690c989ea52d4505d546cda36790cf80cfe0365035ec19349e5b0c990a964f97a281c139c91382df71f2b3e4505350c2b1e73195f10ad0dd51f290f548a968328234bd0d34867c03400366c0d987a22152c86504f5007c49140e09ce4697a1a690cf8068006cd81b301934864c431e05178657c2a593dc60c9a4365236591b2e8d9a433e033ec19fc0682067b834780d4c06bc06cd8794d1a4c06c60347048983df4854c029c9ccc82eaa19413de68c7b031e017853cd432be08008a9642eaa19413270851c454d8150811f60caf440d279a83d5c85e14332030d831141001152c86504f6481931327086ca46cb236690a98054e02a1019f019f60682067b81a981b361e53469301a380a388caf447d833183d5c206a09308a9642eaa194118f6063c0f3e048983d5a0caf46638331818b605e1435e235e90cf80cfb068b81a481a5e0d4e0c73012813d5c1853454d89ce8f400400854b2366d0cf80d2f050389ce866d031d824a4188a0baa865043310316c3596188a0ca08a0e469fa1a850cf80cfe035501b280d200d9e064d21931244c16a243282331c152c851505038aa7823e049082db07d68328a39980e74780e1934864c462f16a28cba217289d64409d25d6785a1074249a08dc04b14417892683701e1682eaa19410d208691467f01a081af60d9f08f385e182eaa32690c988630063b05e1854b215080c78103839990400424c2316c184c0c9a49cea55451b2c8b7f0257033ec26f48d5b0906010682b4c18c018f61786080085d542670267c1e4c7942170e335e09308d1e03531e34854b2281c3c8a79320c2a188a152c86504e8a032bd3a26867c02a11ccc8d699e3a831e064c8328234790d22867c034101b100d940d9f09410624864d218b878d477a0328419410cca0cc726c518e60941065043370337c0c9891bb0c490499454ba455012ae8a8f08a399cd8f1204018328234ec1b366cc2119c88cf422e16dd86cda4dec31242ff82f6418952c3e13c2093086ca49bd219f011bc62c20d32273a080288ce4ccc0117020b42a5d151e08ba02af26724467419411a3c8691433e01a080d940d9f064d219310c5c780a0cea198218ee32be152c8a9743282775c3bd411c60ea6a16583b74993c428283c1d139c8d2f434c219f019f60d3b06cd834e835ec0caf429c18dc88e307790ea6c1b100d94062543310c9a8200a12650b2c08860220010590dac8dae06eb81cd012ae90070da711618200a1265152e84a10edca156415741007473321cd11b4e0dae037301b583b8c8886022004168200a2a5939508b9f078d272d8092a9c96020b266bc0f048a060e589b6d8ed4214043b661d4d42cb06d38e55410053a9a8596044301100082c8da646d381c78369c0b860ba90a964ec703c1d0a041b6d4ece22dbc0b74078e478ba3c69359e490a080286514ea6a1658110c0440020b21b593acc93ac46d7019d00e68171021970a964eb2075d03b101d2905039cf2854b22a5d16de078e478d272dc396c049546e7a36b80e10055e453b829e80f0a87824dcf82818375c8596396311c60eb7a16e81e2e8b2e3a9b1d4d4200a1658110c0440020b265d03acc9cb70f1d04994eab8a978200a1265152e88f60e4b074f5092811c60ea6a16583aa00886020b236990dac8da706d703838219684b60abd0a7f028d266e8353427390ca08d2f434ca1a690cf80cfe03400366c0d8c06cc0312218951934864c466d12168e95a2dbc124e078e4e5b874d8166c72c6152c8a97450301e0914f4045202af25f291c1e85ce32fd06ee12dd1d120e9421658e5742a59140e0499454ba19410ca29d0003c2a6e7c3a18055e44b3014f8125e86e646d3839980cc0866c0657a66e86cdc34bc4e7438390e108da706d7036981b9e72a20ca08a7f0e66214690cf80d4e436201b2819f60624432621b38940c2a5d0ca28476053b824bd0dcc8dce46e7a369c0daa0dae0733039bc0e10738e152e8651449721b991b9c8dcf46d381b541b5c0e66073781c201c7e1ce0453b8157939b68548215907854dcf8736d398c1cc00f1d0a974328a157914fe0548033022e1c3998867c036201b280c4a8c9a43090316866bc19410d4c0d9b0b510a36869d240fc312c1265152e8651425b014f82e84174a152c8650431f06a350d94867c03530366c31ce28da14fe6b5a152c88db023b01e150a4c6e1239169c950da7072b037b4728e093284a10c55872380802892e4497a725808ea105a08028a964899a36b80dac0dcf0497224bd392c0416447701e150a4c6f8637902a5a0b5c1c920ded1bc4824ca128431561c7a46e7a36b8170c432e09328a974328a704109421c7342d7062ac38f486e646e7a369c1b5c0e6603840432d200e71ba0802892e4497a11d41e34841645af9c118dc702a5938b8078542931c5f825b02e1c891410050ca28b6f0cba0105908ea092f4ccba1b9920a28b8706d381724bcdc3c690c621ad319350a97423b029dc35a01c240e1c223d8387c055e47072383d0e108da7036a836b81b4c0deb037d01c440ddc071406e7824bd16de078e478d26b3c0c4a861205c31b7f854ba29fc0a8a1930428d22dbcdce42a5d0ca29bf7424aa36b80dcc8dce46ef01c200e680da7036a815790df8054802a2819810a100b870b8b896e854ba1945379c049543732373d1b4e0dae038e039980e100e3f02af215200cc08b8705d32175116de173209081e3a152c9bda0de206f9937f48dae036b0373c38069bcd45b781e390a486fca08028a96420b223b8125e8b6f03c72293c35a66a3609328dbf06eb97718200a1b581b9e041644770495824ca2a5d378a045c046721b791b4e06ea03788399812ae8a8f2e570a9643c2a1498373e1bae0899a36b81b9e092f446d86e0d0c623c6a09329007473321cd91b4e06da03730376812ae896f0d74a16b8d76c1210de342a5922668dae06e7824b90908052403c7223d8d6cc1005152c85ae0899a36b80dac0dcf0497224bd11b61baf020b223b80f0a8f1a4293018c40a1c8d47467d81a604e741210d75c194116de078e478d218c4359e0c9a431221b290cf806a606cd832bd19be0cda146d0c5e0daaa6e0464d41e390d4c91b0351b0650456f815f11abc8d5f433e033f81b3606c60657a18703124401d1ccc8734439b2369c1b5c06da036f01b581bb46dce0c620c9a42872365919f6351e08029b7504b72125508aa0456020b227580860085e13f7049942591a0b8200a1265119c88cf422e022e8b8cc3c1d35f485960dac2401d1ccc873446d3836b80dbc06e6036b06d38125c892f4200a2339119e885e041f8416833e0d46854b26d3d150c6d46152c8526062f029b850d46bcd0cf86bbe369885ba05970f17824c21941365e1b370250212b022668dae06e7824b911ec1b3b0657a6bd91a7c8cfe06a79b388367233ec1a9c1092152d0650468fa1a4519f60682034f0367c35ec32be361807854d95211d8170c665e09328a96454ba44cd1b5c06d606e78405435ba092e44aba23d80a48054003752662d1e34851a46d3814d014ec062e035321c780f04867c02ea218500da00b7e199d0498454b2149818bc0a6e050d235190cf80d1e0353012810958113346d70373c125c88f602a0051a882921b1919fc069935e10a96461d109c845388cf86979af0837025ba82ea46b404e7434ec116c403a125c890603c722d7c78d4401d1ccc873446d3836b80dcc06d60d7006b74d5242dbc0b740b9f357304014497224bd0902403e351a863e08d7851c8d46a18f831421b2a0d988680034d09ce85278a96836326b0519fc0c772e4105f90bc3040043652365d0d98867c067f01a00d56c32bd216817860ca086c44363219f019fc0d9b06cb846e4657c2a5d0cec067a055701564156e0aba033c82e7817366a2a0d88924313ed0cf7068f034380d60081a484b05c2c0afc842a117f0400424c22a590baa899b04cf81d681e1c0785478d214980c620c9a4365236590cf80cfb068f0351c094088e70a1d06ca48ec8d97854b214900c7c1932080284994328a68f434ea9a7c0330239991b4e06de037302339119e897a32ff05d64328a30780c20045102c524c14467c2a590bac9a6642f4817a80c180ea603e803f190fb49a224607822b811741a241eb50401424ca17590ca286604a95039990e688da706d701b780dc206e603870395c0dac08ce4457022dc12f408ba024aa11e9349204164268026980bca0c6f0a210401454b21759157c0562056301d200fa20f4f43e4a1f312ee85cda152c85d64328a2f5817ae06260315018b01974075603b903cb80f8c0fa703f602f1c0fc88fb743f02303c34341a224457022e80f5c8c3b028117408200a23390dbc8da706d301bc4082c848109830a9644170281c187e1a0a02288233d0dbc8dbe46d381b540e2207140394818600b0c162a08008498454b213b033308450036f236f91b4e06d50378837ac1b6c06f8037f06775117404c14493814440a48063e07b7a19310c6206ca46cb21b310cf80cfb0340033dc1a3c0d4703580206909408572029b0239c143c89a70423a159432822bee152c87ae44eb866d40a220f6f429319bf831c90c8824ca2a5d22668dae06e7824b9097c097b05d3a15790e4286da0e150709436c06e084bd855e889b8c4682eb2161133720be60bd919b90bd904be174f0a9647d383edd0cf009be32d31345139d05d642c0a2ffc2c245d0848b46634200c1a000d98326a0fac8b5f1f5d12ca24130499473321cd91b4e06da03730376c1bb40957422a011d412dc8b9e125f049946d321b591b4e0dae037301c781bae092f4c5105d4822808cf8497a4588865c10050b74092f449722e9d108c091642d40581841f8108827a42a5d0ca286ea46eb2369c0daa0e0e038f01c140abc8ba7433a054a841f8495898a096e824ca36990dac8da706d701b781bae08cf42290957824ca19450dac93ac46d7017241bae07340865a5c404abc5d8420042a590ca0995404e7a34bd0d32869a4ca8a19f019fc0680054381af01b3606c60366032bd19348c5b0331041fc311421e80870176232830d2f434ca1a690cf80cfe0340034dc1a7606bc06cd81b180d9804e9027d2326924c241fe0800887a31730a96433c018f8c9c42a5d0a0c1e0a152e85061e7d064c4365219f01a7e06a605070a36854ba14183a0c1005093298ab020b223b83058892f4373237391b4e06d5037501bf00dfc072c04aba14200a228b87050fa1370637c2a590baa865046270313c0cf00608052781500137c0c9648d798af854ba141875d42a5d0a0c1dda080084984235023580edc07710c4b851a854ba141879b41261152c86504297019e0553c23f80c7c04924b78064c83410d9a8200210d40874206a0a10287e08008498467b834782f74206a0baa97ed027425ee10c4889cf45ef02fd82f0c1508657c2a5908f805410a350d1e4348219f019fc0d2f06bd85fb42744185027843678bc842fd83124175519ee867e4340a19f019fc0682069781b101b3c0d7e027425e400bc28bde0c4b081a4274220dc2304306c623412652f3084b2119f04f8026b04f082eaa1941195e861402782188909ac0c360bc3043810350cf7433e0d06824c2273d31048d2f423e019f01a3c12820baa86504627818a451b412651b4c86d646d3836b80dcc0dd70865a24bd12ce255e235c28da148c2a5a152e850502830799854ba1414777410011034987d19f506a646a7219f019f60d2f06bd05fb44e7c1001152c88fb023e0206921328cf742621819867ba19f90cf80cfe068b81a40956c273d268a0d3f03530283828d433ec0d3c4e3a12ae85c92e21186c30910a964328233dd0cfc867c067f01aa80d88069006cf048982f20602a08008498454b22a5d0812040a0447811200ea407550bf6a14141af48e86467d826f80a80069e09f3068110350a9742828f5b854ba14143d642a5d0a0a3d3a08008d7a435f235f919f606800341035380d4406813077180708010400424c22a59152e888f0224014141d0c89be02a00273d201c92431a5f081a4507023ec28d41001303a11ca44e7a33f81a5e8690033e0489819ee0492447d881a824ca432d0ba88dae038f238f91bf40da7036a814200dd406ee0b8b8255d11de25ba1a2e91be2fff06bc4bf5a19f011be5bb20858206a124c97790d3504512e1905d642dc81751174e973d4305030582f642dd811dc24be154e8622429c11f8867b85c1040d434790d20867c067f034bc0cfc5fe61a2e8d1b433e01a0019ee069a04e7a10010baa84e00847017852dea206a0c8817b209248926447d1778861385e182eaa1814bcec12610d788d7b433e033f81a2e06902f85040042eaa21b810ee081a49e921a050c0a0c0e0341035f82f0c21f83ac419410d788d7b433e033f80d880d9e0822058e085dc135440d417550ca08c1a060d8c47854ba15791c1c870946d381b602e3a06e0119f04a04913023e82494293854b417042d1417b80bf41786159c206a115e128218761e960d0c8688433e01a081b360d8f2f390586162d067c1a3d0459117f066045c397a7884b8d9e84e7a32bd253234be26f6347a113e25ba0b98174a0ca28da6436b2369c1b5c0e6e039a14bb82ce0b568b4b870e860705e18bc806258733066085bb016e477bc10050bac84d004d30a1f82fa0847824ca194521cc255e152c86504677108086cda36790cf80cfe06978472909aa13a20cf81b4a2c70188a11ee206a0c9c851e0a23177e093308df047d04a084aba37590daa0dbb117708df124d06801a37047e0238909982b8881a861f04fe86038303c0b041f2612ae88ba119d16ea0dc108cf49828588846f84908328232bd0c28062e2aa305cc174d08a60b11102e42c0a36b870fc4b28a45421dc10dc148a4965081a873321cd91b4e06da036f03768119c88cf445d124a845308cf870721c250e148da7036c01b680dd406e003909024824ca2a5d094208ba046721b81224286d82e4705c90cc105850b250b2e056f85cbc31241945193e8c9e4334019c8330419e054b412c42504140811740f4f459702b7c187612424362219f00d640d67211f0a974328a2339098286e045cb01b600cc08709029e055e867f0365c326424bd22c440ba0802849946d301ba8082c889f12af0401436a01bf8082c8420041f8a1f862f85e185c386608b0e85d584c70aa782dd07d6845d8464824c22a59098a0987094106e646d38dff82e106608200217550ca08d3b035e0178520fe060e099d09f782eaa194118340c1b0c4505850b2b0c5f0b4304d809d1040042492249911f65b9e1b3486820d1d09be0a35113e0c4b0d17124d10400d9506d80e410b8623530d2f139f134210350c3b09f90401473321cd11b4e0dae036f01b58119e8451082d0400424c22a590baa86504b4721538153e16960b58a1028111c088f022401d48100c16c14b63a2eb817b60c26274b065049bf219f00d940c9a433113848b5a04df90cf80696069781a700d8806ca02790188919349382462f146582eaa2eb89c6c42b8330448991a3c8691433e01a080d8806ca06cf81931193485d5432824e9918340662031e0caf82e50957824ca2a5d0ca2854605470255d0cc08dda436d073686d38e66820021755099c099e039f04899187610b61a3f040042eaa5a1d0808080e02ed01770acbc17550ca0965c0b34059cc2caa8c1b030702ebc176c06224aeb21b110d8c867c067f0346809248926423715bb820021261111e044803a902018080c13d00acba30dc23784b5e0800849842eaa194118341655444781120100c040609e804b74acbc10010baa8abf02028203c0bb20bb729490400491901249124c9634423704f402bac8c3709650206910ac0857021404d8118ec16374b20219f01a76163c13ed06504365032690cc44f5e0ca08d3706cd813a50c2832be0c4486c6467f11ca820022a590ca095f64b0c85878296213230657a56cd18b614a9441b010702b800d37035e013a520fe09e64311240fc69d4572424c44e080bc2862249bd86bc832824e542c1a86650277048cd1a6e867c035401b280a748a1719350498454b217550ca094b10af7a19f01a3c0d37069d81af00da404a04274a178520fe0a8604bb012f00c2804fc4657a17f03384572d2bd014b10af7a19f02b768c262bab0a96432821aa80d940aa7464d22a1c90b410010baa86504332857550cf806c8036503269142e0bdb0633a4e0808e215d6496504b5d0850206a2b4a522a093085d54328234781b3615bb4250232bd175c097624c904984ae424be097642a590ca094b10991832bd2b668c5b0adda19f00d5412a70553a2a189c941261152c8d1e069d81af00940907f0543128f854b232690d948d9646cba19f019f60cfe068f01b441aae12e3154f0400440b93708200217550ca0880e04078566518340c1b031121b1919fc0d1a2b311232047d84928200217551ffe1548455f85610291484ce04cf039fc1d6e0f0f078f81e451e4c0f270797054452a3255b60800849842eaa19410812088f022401d48126c05e14919049900d788d7b4493219f019fc068903650367819348caf42cf148c820022a590baa865047ff85229133604ce04cf03adc1e3e0791479303cb82a22951e45438549d2aac0c9a4331032bd25324f5e1b2c937a467d8237c1ab62b5a0ca08c9a4365236590cf80cfb06cd81b44199c32be08008a9642eaa3ffc2948899b0267026780e7c0e7f075b83c3c1e3e0791479303c9c1e5c15114a8c85479150e1531433e134083282366c195e9529064d24de911be3c6a2a4c2a5e0ca0866209d113a686fda1bf91b4e06d50375039981c1e105925d50a964553a1aa90cf80d3b271d0498454b219410a98095b029c8249929d0345e09308a964a81032690d948d9a433e01a081a3c0d3b03470128109248a8604bb04f9824c22a590ca08c5a0a78024991a2e8d1a433e033f81a3c0d3b06cd8355c09408a86027d24bb8553c2a590ca088db0a54852e90a68054c0a72219f01a760d9b08fc04fa824c219411a2e06c4024925354195e86ce46cfa33ec0d04069e0348813e512ec1282093084994328a19b018740622427d218480d3c8cfb09878347c20b204a044b78255d170c08a604b72376d0de08da7036d039980e721007066b8660854b2194129620caf4543830e8154e84fa492186aa824c22a591b368d9f433e01a080d540691288b065043170331c18bc144d08e90400424c217550ca0948b42050223c08900752049b0178524641264035e235ed124c867c067f01a240d940d9e064d232bd0c5c0c5e08e914800200217550ca0881a467ba48250cf80c1a060d81b103114100109308a9642eaa19410ac20f9f09fea517528bc13d7433e0366c195e8a870a3202a9d12b605360537824990d188d1b467d81a001a5c069a04db84e886ab2355d19f60cfe0364834689eac18b83e541261152c86504a21a18b8198e0c5e0a26811d0124c8d17468d219f019fc0d1e06ab9445824c22a590d12868a433e033ec1a3c0d56025022a18553c12610ca094380657a366d1b3e867c03410345c0d2212ec09250498454b22a1c1874142604932345d1a34867c067f034781a6e0d3b06ab81b1809408aa749ff8622854b250690cf80d2f035401aa80d880aa743112285c0a7489de09d10498468f034dc1a7604a04a0504c8d0c4492804363225d819fc09f7434c813a513b413a209308a9649ff82a9d1aae8cfe068d01a6409248976084a09f78919822d84fbc1261152c8650464d21b291b2c8d9746cd24de90cf80cfb067f01a081a3c0d37069d8366c0d1406b606ab81b180d1c049249ec01281150c09760553a4f74195e8c3a091a0622854b219410ccc0a6e059f0474846f87ca868b81b20124c88df046f0c678200242ac40d41755175c0baf02ec017640bb41370090a8482409248926447d810010930881a444781120126c126409db218c018be1251423a2366d0cf81a260ca08c9a43652365d0cf80cfe06cd81b18195e8c26274d0da6436b2369c1b5c071e039a104b861d8622864d2499094dc4a64657c1b1919fc069909d10680034d04e8864d217c91b2c8cfb0d811343124d0fff074b22cdc3a84175517b60c2726310498492004a0857f244f4312c30ec27d430ec92ec1a240d94125f19350a9647ff811d10b800a6e199d1382096b925d8328230e820fe90b4195f0d3b035e041fc4fbc19f036241b291b34867c0341034780d1c4d9a09308650452f014c027d41001093088160234811a8127c076e03b892ba8911048c0244c249a0baa8bdf02f703269237618960c988bfb4365219f03614317c193491b1167d04014865a36b80dac041642288233d0dbc86e046d381b601ccc0720219306d4436a86e486d381b540e220714237106d6082d067c1a5f067c1a2f041c09d1047102380c67869784e88200220e810760ace02860c67821484fa854ba175517b60c2705ef032691e6c8d9642830229c19f608cf46a381b791b7c8a1a06d381b541ebc8deb037c029d882dc2a59150e0c3a031121b111b1c867c0340034780d581226154f0c9a4274a1b290cf834de0daa1bba0b822cfe0cc085c202c30b0f8328a1ba91bb48da7036d039b80e6c100703302170866bc44146df41265152e850604538233d0dbc8dbe46d381b540dd406ee097289578328234790d22867c034101b100d940d9f03112326918740cc7195f047c09410dae0dad10070abd06b14341034d827442b582be42e184b7413c429d41261152c8a8602a601281095c333a186e12d74365219f01a7604e013ed05d5432821931193485fc063b027d91a76869e433e033ec254e86ce242d0650467ba19f90cf80cfe036504a9d1b3c48660baa8650462701dc41934920c4365219f067bc48c8248c1755255e85f9032621b291b34867c0341034780d1c4ab624441230091304928657a31d8338425dc553c206911ee12820baa86c40365018890bf219320baa8650494c018890bf2061a0326232bd0d94867c1b370650436221b190cf80cfe06cd8365c195e8c760c99097613ef081a447d011b82504194119ee867e433e033f80d8806ca06cf018890c988cda195f06504938219f01a3c0d9b0913032bd09248d1a4347233f80d0406c606cd0188919b419320ca08d17036201b280924862243262489919b406914657a1a086cfc2a59150e0c3a24bb05d548fd8650862f818c023a4175513ee8d3b434f219f019f606c40365035e80c448c9a45ed85e182eaa194117b60c5b09248caf845381b78467c22984abc2a59150e0c3a0311227dd0d88867c1a770c3b0597062482eaa19411a3c86904348a19f019fc0682036201b281af60d9f23fb09f7427704e9890aa30dc0ca08d17468d21a390cf80cfe03410366c0d8c0d9a24350498454b21310130c12820ca08d1e4348a19f00d0406c403650367c0c44864c464d231d80cc432be0baa8d1748dfa17550d1c91f7434102f6c1b34326a0800886f021e081a82eaa194119ee867e4340a19f019fc0682036201b281b3c0d7e064d2178517b60c5b0311230e8657c17550ca08d17468d21a390cf80cfe034101af01b3606c606cd017850c448c9a461d0316c657c1261152c85d5468b81b2809248c9a42620317c094085e14348233f86bdc19f019fc06bc06cd81b1884dc17590bec473608008434021c881a82f0a317c64d42fbc66bc19f019ee206a0800867e034c8423840d4281c54b417590ad8058442c0a46dc17fe17b20bc2867c0d790a87195f0622489b8d97863d05e183170c9a82c3058882eb2161117cc44da0c6204720b4511ae1a5f11ad1b2d067c0d9506ca433e06a6867d86b686178cd7867f01a644e7c1b81224286d802e101c802ea4100523208b860865a17511b5c0e3e439021b581b9e06d5036c01bb80dc0096e423a8105908800464442f092e8200a1265152e910442828460d08800886020b21b5922c20dae06eb8957824ca45d820a20ba7449721c790e408da7036c01ba80dc0095744bd04648200a126522d009574375237591b4e06d5036f01b981b76046444972217845dc126512fe04be0232224b91b7e8dae1b9f065146d321b591b4e0dae038f01cd021ce432e2058092f42840144023d4216c46742a5d0ca286ea46ed2369c0db40e0e038f01cd80abc85d445d3a170887a41265152e84c00879a15790b84070a42ea21b68390c15f90d8c8cfe1abf0a9e09d104e84312a1a6519fc1b1a0b0c1626207a255e114e3cea09328a974328a375c0e100e3f039a0432d12ae8ba7426002e580abc8cd60cc105d4484686f88384055e8886855e824ca19450dbc86e046d381b600dd40e6603900255d0cc08b96174f057e44e7a1ac50d0434da0932865143390434833041520330410050bac8562056382e180ba890b70b1106d50e290499454ba194521d405d445d3a170821e609574375237691b4e06da070701cd80abc86740cc10499454ba1945172c04c00330215791ccc8da71c1d0499486f0a978872049985d3a1708172c19821b7e0dd7071f8119912ae897f174f071e439021c851b4e06d8036d01ba80dc0070a04aba119912fc157a1ccc873646d381b680dbc0dda08610466871f81cd0200e17520bac8e470398017b10c9c8bfe193f097f12af049844af0257c66742a590a800a47146f0a9643282411021001896211a1c5219f6069e09f50d7b467f0d9e854ba2aec200e85d147332369c38f41984330417550ca08cf74851907c82eaa19411a3c9070433e03068183640720bac8be605f58c9f8543904a854384fa8822108c82a484c182002401424c433f833f41001086c410609d289db09d105400292051a836a86f882c28b2784df89cf836a8e3e82eaa1941210c8c1b083fa411c657c2a590baa865046232189118340cef195f05d543282306c82fc2a590baa8650467ba19f90d02867c067f01a080d880d9e06bf1064854b217550ca08d1e434821a450cf80cfe034101b101af60d9f0822032bd19de10470312230dc2f0c12611ffe07c0094109d709ed0b8612af0499454ba13200994255e152c84c5044d0460861d862483732373d1b4e0dae0733038fc200e2e9e09308650449f0caf854b233bc184c1896152c8cee061d0624843b081a833e0d6f867d86c5822d081a86d386ea82f0a20691afc86820d03067c0365064c831f0a3784b385d486d3836b81b4c0dcf020b2121049741cd0200e409e080286d606e781059120e24ba1b7e0dd7071f8233d119c849945d3a175112fe04b512af0da71b4d06c4188d0a9645278182027442a5914dc0522154f0401436b0373c125c892f4483823b820b42a590a0413e6152c8614029c09e684aba22dc20b42a5d20021946103484a0433f233f8348419e40cf41982

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19482 23577 == neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19482 23577 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.scStep1C 5 (by decide)), (sz.scStep1C 6 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 11 2 (by decide))⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 76, 79, 90, 113, 121, 145, 168, 205, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b102 b103 b106
