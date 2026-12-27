import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 15944059559941) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (leaf 18143619768329)) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 55528088969221) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005338427527)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)))) (.fork (.fork (leaf 130303739125925) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 64324987412501)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841255) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288703145) (.fork (leaf 1531963) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 121509793849541) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609439695047))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491847)))))) (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085573325)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)))) (.fork (.fork (leaf 134704738771093) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426781003799)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 123709622493385)))) (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 128108608430249) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946257)))) (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213249465437307715638)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4342047) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4260159) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4276551)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 4211027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4489613) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4456921)))) (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x200214e91ffe5486440d025dc1d0e0761078f03c7c0f240f2f03cca3cdc0f3c446a0793b45d513dc09ef03c63403812ed180a08008917429d23ffca8cc840c0467012441cfe076003b403b5c0ee40ee7477581de0a2ea89ee04f781d911d8cd32d04bb03b6d940885a105c382e18a754a6791f36903ca989c245d195e8fff2a15a28f80a420e9703b481e401f0c0f8707cb03e5d1f340f9b07cf81f40a8a407c662340fa6857303bfda8940fa6429d233d8a8902682a8750a9a02a74d2b86cb233f81aae0976246c027e89c4e07c9428f1235896624d4107af31ce43dcd50e116ecf9aa7ca08b86077fa1f250a3c09fa02d092cc491ac4d4107af21ee545a31ce60a748fff2954a2dd8a8208e8603a201d880f220f2603cc01e691e7c518344f7027bc1e348f1744bb149090b42051e10662ed310dfc889a037522d68200a12311ffe53e7420a021fc110e0444024c01d380eac875803ac83adc0eb84ace68f0a14e9170c0ebb43a0a3a9919ec051c030b09a091b2c86cc6416233f80d040d3b06ab8353c12ec05a1266f827ec0a3c410629de07498200a12311ffe53ba420a8235808d80496049701db00ee88776077701de40ef453bb44bb014e9a78289ee04f781d951d8e85a11f36814785bbe86ea037881c4008caad634295013140e1485504374013c98ded424d183e09fa028f10bac763d24d4200545d83b7414e91ffe53a943ec81f681fce8fea03fb145ed13dc09ef07b3a1ea512ec051e28f92168698fc10050a7485e247ff94db50aa2055502ab02ab81d3607c507dba3eec0fbc07e003f081044104c0bdf05f3145d513dc09ef0543814f00a8007b143d3225d888fa8b8602d083f190f0487d844ff814780a5404c5105103ddd0c9c537a04dda138109940c1f4357048c46fd237ed0dfc8dce037401ba81c1e070a037888b5913fc2177141f053a42f0a32bd1ffe52d429aa218e818ec0c77063d01f44179e07f968baa27b813de04f80543814f00a800f6e43d6225d8794e06550ffd0fff299c81fe80f980fb607ff94ce80fcc851e2050814e91ffe0ff6467b14d0113de533f03da21ea99a32fa669dbccde60a748fff04f781ed1906ef0ba15cd137e0a74d32c43e203efca2ea89ee04f781ec10f4a8976028f0f94de78d11a2229414e9a63a87d228baa27b813de0f5f43d2225d8a1ec0f8e42d0814789a3248da460d52d7029d34c5ca2ea878968448ffe829d227b813de5310a5bf3cf802a5028ee980c25d80b4205e2432c34c1518f60c7f07ad23dbd7794340e940d051e259881e8999812cee080285e269792ef28098c098e25032d5c0105c85f6437502b7c0e28071802b205798200a178977944a06518321ba80de086fe0374013791c0e04d6026a817d9105cb0cc58daa13c0188e94ca1f9c07e903d923d39960a8976060f8147a250511a01ffc4591a2eb05e2432c23ffc0c32061c061d018780cca0eaf07dd01ff00ff08976029d23c3da56c89ee04f781ed91eaeb0ba437501ba4a5660fcf42d088c190de086e80703a2eba849a307ca564c4681ff7053a47fda33d80a38482d04fd03dfd147642ef1eaf5273295223ee80ff852501e1f52a043ec83faca4a01e16a5388f26079f1494077d54a610ed8077929280ebe87ff94a4c0ff20fb62928337984bb14a3d1d6e525f0e83040142f1227e8a504855102aa815580f8a0fbb03f001f84910cc46893b1508e293f21f101f7f4946a4f487ce03e8947587c741478a4ec863a292f8789a8bab474d88d116460800853a47ff8205810fe0e7e074303a581d360ea703aaa3abc1d6c517544f7027bc1d1cd08e074f3135622943ffca4a0855103a701db01e4c07c403ec83ed91f740fbf2882a27b812ec051ea3a3051e029d23ffca38c89ee04f7949010e88076203c881e600f348f3a079fc4f383ca311a03d0c17890cb08fff28fd217d00c380c3a030f019900cca07590777017b80be207f843db23d5d61748976037501ba40dfc0e5e205db48481f9e85a1135288c191bbe86f046e701ba01bd6070507039485d0a920a9704f3a26e84e7548404d5689ea4296040bc892c18c815cc18620918854605370efaca4028dce06ef8381891bc09ce424d226e80deca71c437407068246237ac0e0a049a538e222681375119e1ffe51f143aa03b980fb40fe743fb1211894361f961ffe51d028f381fe80eac077403e603edc0f68c469942b040168bf01005a3c0841403ae4a88a5418e9f8200a1789a3ae855502ab01f140fc248864573447da8eab11a2819528101f1c07e904bb0f94e266c3ffc0eb0077603e703eec1fee0fef43dab03a488d23f3aa30651be28e0218640eb00776a2015093460fd1bd87f5517b8200b46e9082b460a0a7485e2432c23ffca32c85f4033281d640ff0c82f07fdb11a00a380fcf641683dfda34805a128c0827e8a342967220690a9e054f816868ccc100589ce86f1437501bf80e3009bf5fe5901c92c881381098a3d5e0a748fff28c701d581fec8cf6223401472741d46301d7740ca0802853a467b111a00a380616271323a7d082928120f3915821ddd45f60802854e22b3482a820a945d894081dba1ffe0754077303f9d0fed45d688d03bdea2de877203ec83fac9436508d0a75040068b5220681d7e0f3ba12505e14657b44310bd80c76063b818f018f4075a077781f440fc00bcf065b945640fd0c4680ffd053a457301ff919ec488545bb02e180f1087f1428e019550db48db746dd233ec0d000d07067d0349c1a740d56036201b200d6206d506930d05d244c2e0e2466025d813f4051e289793300a2588c1f1e7c218e181e40f6e462d51169f2994495183e411807b731ce40f80c0e743750965a888d44590b2c0fdb5cb590378a23607c0447b11ce449cef41681ce86ea0378837b80e21184e4b2c511003e03039d0dd40dee967f08f6239c8f415827a134a0800d105420482058a20c508b0a7544681d7505e1687e22f581dd40f0e687e814e9a1123fea88d03feaa1e0876803e21424d0f00d0f562340fa7829d23e9d19ec0616028e4deca872a2b98a1cc50eb599fd097a23403f1893b0897605bb45cfa2690ef682002245da196840c0467811a01dae0807040703b6da126875e429d2b51c136c50d2467d81b284d043bda0d0a0d1f265b814e95cac848844b7087e829d343190aa20fc6467b4ee3a84eb42e40fa848c245bb03c19136c053a685e233da567d2b3d0a74851c9bfb50a8246122dd8170c4d17685613b7812ec50ad2817122f013f51bae145f42aa0a748cf6949b4ede245e3e6e829d3281116ec078143f12147019ec061604bb027e80a3d364aa12687d443f1214e919ec50549a2f053a43f1233d8a0a81e06a10f422288d4053a43d0233da801c2b9a50243fb919ed41121d748740467b4ede822e50848246212601d0f2d560a74d064467b03bdca0e88ae603d00f2d516ec5076477b03ae81f4e0fee8fe70fff2524078687ff83fd90f400eba07fd83bd8a0cc8b762629a3fb8170c0fc607ff03e9e527529310fc331520a748fff282ca23380ee40ee7682d03b6d0b422e66a01544681ded5052473f01d841d7c8ef7429d214727c5c19611ffe5046433203cdc0ff0d04807e7a168476ff402a15cc4fb487d95042650d81e159dbc3fba0a74d01f2805228bca076877c428e07a0829d3409512ec3b4b28189314d88d04cab45bb03e9e3f9c2b98a04c0fc607d3814e90f14851903e123ff813f44cc08bb34ede9a2f0fff227122b98a040cede0f0d0fff1fed0fff02ca90244a01c5017227122cfc94943f5e0b4205a02808b32ad16ec447d943d0fc7622e0c07254143ffc0f32c46a02d08f27a80113fed1d7e0f1f079b911a89f5acede0ef90400420483a581d5e4fad623413b783a053fd91dae07c503ef13e2e7d6c1001122e853a47ff93eed16ec4cb45e5a8f5e49f18cf8b4234011a81dce8eeb0407024789c4e097603b8299e95a742dda1c96b3dc414fe06da46db233ec19fc0d67036201b201b760dc6037113f2915f6058802f0a3ffc5c8e8b3613988ad6876f334687d2c2e47482732c340aca0ad6464b818a419d6876445cf827d8116f22fe9f6c8eeb077b311a094093e329f160ffb9f670b7f1e1f4f9b077b13eb912ee0e8699830fa707ff93e4912ec0fc627d221e781f7e4cb445bb408e875d01f889f3e07a0257bc7f3857301e8098a88b7699690fff02ca902449f2c859e1dcf4f9444bbccc182cf03ffc0f320fb607db9138999688ae6996f44d207ff93d950aa2076c03e201f641f6c8fba07df8117012ec4f77457301678667c2df642cc01f590f0289fa824307d442d09389c0f028faf42df4f6a86bda1af919f6068006dd836dc45ee32be136c09fa247633649147704ba0bc4865847ff911a09dc609b62794a30e81876061e0332019941ddc07f847e7a3c3d08b8097602d0827e89e8a07f045c3096580ad805d602c8b09611c74b7c506e70377e15ac16f8854039271ebc832bd83f02dda1c96ad05d0db48db6467d833f80d4a06ca06dd81a708a160f7f6796add9413fe251d277687b687ed23d5d0a5404c57a634f2703b74ee087ff93c900ee93b920802848c67723345d11ac08d7023601258125c077a040f8125008b8097602d0827e894088b7605c30e49c7af2077160fc0b768725ab4176150014780db48db6467d833f80d4a06ca06dd81a708a160ece677b03b7d9df44b351d8f04d4185b2385d82161c32195e8afb1bb2827fc9dd08dce070b8c2d80ecacb0d432c819080c424bc0997f06ee06ef81c24922c119a9dbd3b7e1db407de276f0782a76f0f06a68bb3798200212310a74865847ff814709d1a85c502e3019981d4e0f2f03ed03f9d0fe807f603f2b232916ec0b8607efb23009d3239271c96b0aa483803d7921500b76883f044e0436d236d919f60cfe04bb027e80d4006a50365036ec0d38450b07bda9498147640e7437501bc40e020704039481195177c889f054b93a819c9a84711e80a2139ee0d1120138c0f6765e20423c0c6cc8d40f530c1f241283ded1476097602d0827e881ce86ea037881ea59a489baa1ffe4e8343e703eec1fee0fef47e72147812ec09fa9a51040042f0a3ffc9c6a84bc04bd81d081e3e079203cca1e781e4e851e2738903a516ec0b8627350796829d2259812dc443004fd0168496621e32122e8caf428f132e499804e4e447b019385a8c8d5646aba356919f60cfe06838347c0db40694036f01b1809108655446f016900c84092642da2174865fd335078dc245d195eccc24238819140d5086a94355233ec19fc0d070693836ec0d200db606c3812210caa8478064b816c4124c8cbf42e485a987ff938a00ff4075503e603edc0fcc89b6250222dd813f4051e2698cd9284db4e2685c34a048200337f51d2c0e9b075b02018080c0e9e422e025d80b4209fa247622dd8170c0752428f138151b2c86cc467f01a081aae0d4f04ff93300966248d604fd83a39967645d8239c8f4693410b8490db886820687021f86c744b311d1d053a42f1219619bd88beb066381fa59152097602d0827e8811c8b7626a0332d9147648bc0f83097626e5810050bc4cddb42aa81558155c0411041302f7c17cc488e577302dd8996cc8bc97e948c245bb132d9183e48bc04fd014789b2407bc66e721ba80dd206fe91310739080310e547a741231195e865845230291c0a4807c507c732839170c0b7604fd016840f94ccb666c1a307c0c2006ca46cb2365d0d988cfb067f01a000d0406da069d8355c1abc0dbe06a79337c13f6051e26d001ee98f06064e24143073c943e40b2197f40e75dc801ba80de2046652bfa37e91bf68dce03740385c3f7889ae1da88a2787ff827fc91ac4d7c491321a510d2a8cfe034001b141b2e4d8347db22e189a83360a4d0532da080085e14553015501f5ec0e81eed040042f0a3ffc9adc8aa602aa03ed9170c05a126a092cc41f5e8f76666987b0a65b2307c4d0486ca46cb2365d0d988d9a467d833f80d00068206838347c1abe06c206ab81a541a9e06c10683027ec9a904d51608c133000b424b3b245e0f46829d23ffc0f7ccb7403da31e0c14bc05a223a38545a073a1ba89a820fff03d533490365b282a998117620bc48658463d831fc1d6c077803e803efc0f128ffe665b2307c1eb484c51dcbad6d87ff934b912ec1fea1ffe4d2b44bb0fe787ff92d7912ec1f32998005a1259892cec7ab417890dcc86ec46e7037681bf40e5b0270226fd131cd6460b2d29061bbec8304d9b053a43c481e140f00078203c081d041d7c078a6502233d816ec0b8705c3107191df689f704bb133e00b424b2f460f814784d9a046650e4011951134372b46e7037e98dbc1478998048d6026288c2d0dd40701038201c40865c272708b710711183e2682427021b291bf48dfb467d837380dd006da070781c2a055c1b291b2e86cc467d81a000d040d37035401b681b7c0d4f817909fa964f053a452f023d881d086c44362a1b1919f60cfe06838347c1abe06a606ad012210a8aaeb78e7306455db10f268ac10a9e839905e145eda423c1934063648bc8ca782a71235882e42dda502414e90a3931321ffe4ca545731329c995cc3ec0ee90fff2655b0fb0773d1389960abbc5616e878987ff90fb03aac3ae8136c0ef622b01314d1ffc045c07f703bdc1f8c0fff07fd83fd91f4e097602d081e2913f4477b6375a285811ec34e12646331be64553210991007b8428f4b74829d213a814bc051e99050dbb5e7b2e158200a178998fc4b6b8c970917429d232bd08e242e642442293c149c0d1f465fa33ec193e062c06938371a148c14e914fe1226425a8bbcc0d2886964697233f80d040d0706a381a880dc004ea262e83f79966a3d6e0bc28caf5ad3218800c420bdb465fa1384133e8ac2911d232a1ffe07e643ea83f3c0fca076e03f4cafe829d233d888d03d791c9392ee9988807e9960b053a42f12196198188beb063d818f818fe0cc72133025d80b4209fa250222e180fe4c2a020fc0b768725ac1fd436d236d919f60cfe035001a940d940dbb06e301a708a1607c1451d930681edeb5934386238690dd006ea06e7ca069e7a9305d5ae01bc2195e8465444f92f10211e4bc7031b232fd0c420f5a56ad87ee8200a178997e4855502ab02ab80f8a0411041302f7c17cc488e45c301f61854041f81c96b07f5838006da44bb033ec0d4a450b07bba28ed05152309170c0caf422e027e812ec05a125aa21f29854041f816ed0e4b583fa86da46db233ec19fc06a0035281b281b760dc6034e1142c0f748a3b2073a1ba80de20465444f8fa641ebebcf525e20423c0c6ccbc7065fa18840f48ad5b0f910caf432c904652ddc1785178c4bc0427092f28200232bd197e8c3f1714a10684c3432bd1ffe07fa03e603edc89c489fa25ca32d7c0d948d9646cba33ec19fc0680036d0351c0d2a06a106df032b90cac922603210321c0a3c0cbf53060339c192c064c03df293c009c240e744ed01ba8822c1ed213f44b5f25c4a1b550d000db70657219590bc2a20d4643a4b382f0a3ffc0a3c4b7546dda33ec0db40cae432b2cfb5190e059505edb2358193607be6073a1ba80de23e9996cb4b73608bc8358200a17891ffe07b44856a165491ac4b65437501ba40dfc0e5a1185af3e232743ffc0de20701038210b2d138d2d76153448d6785d2d6907ff81b990dd88dce06ed037e81cb6b6460eb32b3a0a748cf6028e0f5e4724e41f80913107f513f43e53028f1235896624b3b03d42e4b50db48cfb03529142c8bb03d1a81ce86ea037881c422e9c14a8098a230b43751282943be86e6089c2d5b42950131498b503c879f1046213f44b081f29918080efccb25451789c9d81cec8d68baf0fff16ed0e4b50db48db646dba87c519f60cfe0340036ec0dc406be02c402cd915f64b0d46678fa594dba8526077da2268098a4c5e195e8cbf4316018d90c4096ee0a7489ef2301077ea1f603f3c1f1c07e504bb0f9410b3d2bde9184caf742ca816801f8ec45c180e4a7a85bb12bcd1f3443ec0f8d053a656fa27b813de04f925758f2d41f1d2baa796a1f56796a079404bb0f2d40f648f4e657101479e78c2a5c15363c97200d053a656803b6c0faa0f8e03ca03f381d3c4ad1422e025d88ba2851c1f29b839a1fd45d1822e3cb587d3c5d18200a12311ffe0827020a021fc110e04440222839fc1d2e075643ac03adc0eb84a8545bb12a3895748ae687d9053a474fa2e181d768ea643a0a33d80a38392d517f10398854006da46dd233ec1a0e06a506ab0349889c089760463227e81bbe86f146e701ba80e0a4a9a228581d251477041a0a7489ef029e03a3d0e8caddf5dd802a380e9289e64327013293484165495160b3a1d3f0ae602d00ca303a8c1678950649e01d3f4a8325020e9fa2340ebb829d329f91f8cca200f054a7a429d21d7994403bda94b4340b253aa3af994643bde94ccca3203a081e1494d28b76251181e0067d88a2f077da27de518d28381e1e0789917d0ebb07fd83fb81ffc0fa7245f22dd80f1492262167025d813f528e60a748cf6077b83aec1ff60fee07ff01fa91f4e4a4c45bb02e180f14c5e91fcd4a0e2508482f87ff929147fb43ffc0fcc8b7f7925053a467b0d02c8728cde6195eb57a64698fa5c0da88cbf467f01b89f4b41fa98ef68ffe05c30168494504a268d5d4a200a75078a623410fe9838cb3ec50f703bf90f1241d287f107ea47ff460f97070f1605c1713720a748ffb4787a1472029d13a029d528690fec48ca62340feea50bb11a01f4f27629194ca040fd30fff03fc01fe81fce49ed0fcd0fea03fb48ca87ff81f311f3c07d291d50401424621bc41bdc9bba0de20dee4585053a432c23ffc93da863a066383ad80eb8077803bd01e780fa00fbf07fb81fe993de84f9029d23ff90f12851c928505a104bb408e87ff82cec93cc8a3e074b81da493b43e5e1ffe49e0475b81de40fa249da0ff30fff24eb21d600eec07ce07f7acddc81f123b61d760ef68fe7053a47ff827e892e889ef24e281d580ee807cc03d521ed191da86ea0378837b8785c3bca5b070401424632640933e8887022201114125e081e020903a3d0e8c88c75f36825d81bbe86f04378a1bc91b9c06e803750375c0df80705072b839bc1c4e06fe038c0b77d0e543bb01e7c015e915ec8a8e24a70bbfa4cb825d8933087654763a1478822eb77e0a3d02ce0918865845230291c0a4a076a24148f5f857d9262d0e98076a078fc28a84bb1261888e28765610c0ec78200a1231110e0444022283a3d0e8cad5b46efa1bc10de28dce037401ba80e0a0e57070381bf9d6c4100509188fff249d2221c08880445049781d59103c041224a322a6815360a8e24b1aebcc463c231d1bbe86f04378a1bc91b9c06e803750375c0df80e5707378389c0dfc0718039502efd79f00a3b057b215e90bc4bbb5058f82b680ac8b40f026d0301c26f52505924c86ea037888c784b742f08463a377d0de28dce03750395c91f524421ffe48e7249881dd00f99138e11ec064e23c18bba96a3410050918c8f1424b0207c09284923076fa147812ec33c0037f01c601cb50a9a15f60976248aa2a6c200c8e6f439ca37380dd406ee06ef8119983b4227a5ac6227a0a3c48fb2484a1ba81cb43cf802f121c500e30230b457b2301c2b2419611bbc06f1038081c101c9c10f9599ea1199889009c616e7819b845d4227a89d405e2437f01c601cb43cf802bd22bd9137e856179f348ea241e902cd153716a60dd32382206cc1db8af90768078f81f1246543ffc1cfc0e9603aab11c4907a33777ce30718072d48c88200a14b0113431b5617706ec615640ba87ff816847cbc37b9839237be187c8baa1b768dbe467d81a001b4e0d971341357a87ff816843fcd2309910a1f9679f0457e457b215307b348ac65ccb48be64428f8e830b42439abcc448a4178167a45dc307e416d2251910a053a62d5a1470914e0fc744bb027e887dc3e7b1d168f941200c0c1f2416913b914761ef212dc426583b9097604fd1225d183e482d03de228ec89dc90064737a1ce51b9c06ea06fd01ba41cb4f96a88fc340b19f6c7f3a448a2a6890783c1a1e0c851e19bb45a98200a17891ffe055502ab01f140fb40fb744bb3d27a41d1211890f8487e42d09209915f721f6907c051e90f707ce90654872243c22cea41e42ce866ec45ab607ca307c8b00f57a0802848c432c229180a480525024a825d80b4209fa19a0a1ba81bbc06f103820119508cc8459242a02279084204200fde2283d0dd0070946fd838bc1b9c0e5779ff05e2537521b990dd88dce06ed037e81c5c0e5b21fb0f3e00bec89bf460f057a8246219610b8a05c604bb01684900ec83117770b3e84ad0a9a02a70cd0a41541f441fd6051e81d30dee437501ba41cb43cf8787309767ced0e4f56a2bcf8829d233da2bd4285a3fb4d4a911bc84de153ed05a12ecc3ae143caea90a1d42880f91048c432c217140b8c07da07f501fd81fdc87e5430b09a090d948d9646cba1b311b348cfb067f01a000d040d07068f81b681aae069506df0353c1a0c122624028168413f51ff2195e8b7605c303f7d11ec064e226b319f0818c195684b08e4f4394a37380dd406e68afd47f045bb017001ffc0fc607fdc5ab84bb027e808008917429d31ed08f6ea68243652365d0d988d9a467d81a000d040d07068f834bc1abe06c2036d01a541b7c06c10683048988f848479047b023bc103685a204932236c6a54883623e505a602a2c14e9195e8a7602980143049988cbf4334865582002245d0a74848a4244210641036884f23dc2297c8c751e650aec3ff81f8c0ffb8d93053a452f11c7c8f08c79923bda23d808e242e6424422938149e0d1f434821a4519f60cfe03400349c1aac0dbb12fda1aa40d6246cc1ef0026796d54245d0a748caf534121b291b2c8d97467d833f80d000d1f06af81b681aae069506df0151520480a4e065fa9a0449351dd63b049a091b2c86cc467f01a081aae0d4f04fdc73987ff03f181ff607ea47f322e1a2d5436ed0dbc8dbe467d833f80d000d1f06ab833fc1a9c0d9704fd89a081ffc0fc607fd81fa98b548b86239ea23d87f3414e98e6ea6824365236591b2e86cc46cd233ec19fc068003410341c1a3e0d5f03610355c0d2a0d4f0360834180a8a89fb239c81688080089176219b1cf5109c048404778206d124c88362d31040042442b4f108e0858211ec064e21990ffe07e303fec0fd4c5aa45c3016841fcc88f62342814e942a0048a468fa1a410d228cfb067f01a000d4a0d5606c301ac48d2a15160a7485e14657a29fc244c84b517798349d0d288695469729a0819f60cfe03400341c1ffc0fc607fd81fa90d500da703708355c1a9c06e022d522e180b420fe6636fa23d80c6846cc05edb1bb013f6051e08662b4f15d3604ca065fa26fd65380dfa437f23f791b9c06ea037342978238c0a483e12f9b881ce86ea0378837b80e200729039881ce41cf41006863905e14657a1961142c08f623642307c8d92c6cc05eda2fbc0bf00c6f43160e87c197ea55312cb0333cfd7417850c0806500a2146000f7104014246242d40c72c45c03dc230f81eb6bb9f47ef244e04cf240f21d0f8ef280dd435705e7c037a87872840e02b002a38120c171744939c40a30fa285811ec468810a8012291a3e86904348a33ec19fc0680069381a941aac0dbb06c301ac48c06853a4657b17fd14bc0545627601785195ea16344fd886410c0810cc423802f6d5d360abb02fc0d34865fd182979ec0c1f028f1196d200c8739439d21ba81bae0e5a16fe230b848ba14e9195e8471231b012211a3e86904348a33ec19fc06800693834e81aac06a906b3036180dc406b11ef01197514ec0530052f90290197e89265e91832380b9299767bb2218a4d210401429d21789823007b8452f118d88c9686ea037481bf81cb4230b44dfa263c09909b020918853a4378837b80e1c071003948119508ccc63c42380864119f60d5f231d0545824630b990a4c055044af8d62824d414e9195e8471024430b991a3e86914527833ec0d000cbf46ab01ac45d36053a42f0a297885cc902402882f764149c06045b5507c25f371039d0dd406f106f701c400e72046648031184d11343d6e0918849a429a90b882a8414e9145e051903e13074a19c4d3840a74c5db428c823d879ec45ff03dc303c879f0051e8231053a452f117cc215a8da7436aa33ec0d0006910244211c008e286420a748caf43653044519f60d5f06d38151520900cd7197f053a433c015080a8820ac626c236f90d000cff08d58b83812ec09fa1e7b01f097cdc42e92073a1ba80de20710039481cc41cf50c720fd4897622d80f24941ac89fa03652365d1b348cfb03400341c1a3e06950683016780f14922608f6814788b6407c261e6a152419ee10066094839bd1eb68dce06fd26e7829d2146622c4166841ba07b847ada13ea229425d87ced168e66ac3d5e437501c601cb43cf87a7907ea44fd016788b3a8a2f1a70c49fa2cd8fa55f28483590d948d9746cd233ec0d000d07068f81a541a0d16360a7489ee04f7911483dc427e8206c86ea037481bf88b0444b543c52f9b923da122689010a9b13738f5b99ab01baa23cc10058ad8178a0802c56f0bc5053a433c0150841588dbe4340033fc1ff60ffe07e3025da2b4c40d90dd406e9037f01c601cb4f43a7cea07ea62b1078a837501ba40dfc07187d6d11ed05bfb48d8200a17891ffe0416025f025f80e88076203c881e600f348f3a079f810400be04525460f812310f42c46803ca314a9170e05a104bb027e809bc8dfa46fda1bf91bfe8dce037401ba81bb40deb07378389c0de20729038c8401808ca84666297015e50ac88b07044d8439c5df412310b2008b608158bbea279a153015342d5c486c04dea291908503d0c2dd876e4053a43d0a33d888d039271ebc81e51170c0efa479730a8045fc09761c96b0700899e86da44fd033ec0d4a450b2281878e8200223d87b82847002388206d13f6084f7a0b048c451d883311bf48dfb437f237380dd006ea06f581c280de20465445b0126914ac85e689de8a9e033e033dd9d4425da276c1db813f513367bbc902423b306ea1a2290f98477adad8233211954afeb4477d3f1b2d85ad0fff216d87e6891344cf87ff81f9988d03fda0c708639431001885785414e90a84d23668aad4aa0800881622340e9e82002103088d03b6e0b7c3455122d44c9479301e8588d111c2898e879288df053a623d111f4896a8fbe03f121f5119ec053a43c0b12e513de07b05e7887a5a1d5a1e950b303ca90fad3cf20246219617d0e32a202cf0ccd5668ca591174c0a16d0bb205d81e9d21ba8199c8c1f072d0173819be3e5a5d3326cd88910eba077b03fe80ffc0fa603f521e2988fe8c1f106b21b291b2e8d9a467d81a001a0e0d1f034a83418244c11ed02cf014e97b7a86ea037481bf81cb43e5a03e1214647d0f11627d0ef9427d22f9420aa207d562340fc685734477838c03969e9e410050bc4c0b442aa815585dcc7fa215f70a327b8cf8f60800881a03d0311a081683c9e88d01e8288a28ae6885b2d7f608621ba81c0e86fe0374026ed0de00e1f0231213c82a8434b97cd28d07037020ac82002245d821e848a4477811e5858c14781ffe0ef6075d01ff81ff40ff6422e025d8888e1e2a116f10ba16fe3cb5460f883590d948d9746cd233ec0d000d07068f81a541a0c122608f6910d486f244330f8510065e1d8739829d2146487f8d4aa0a748a7a3c5b059e08cb053a47ff833d80c2a441644bb83a1c0ec20f1e078f81e481e5e0799479b83cec0f3c0976029d21df10a3805c104fd0f94d992c1785195ec404463b031dc1976065e03ad03bbc0bc80bcf032d032dc880e2dbc796b053a427c8166a1e65100508b82dba796b43fd07ff81e190f0b0fea08b903820914847042d70f0644bb43f7a1f5a72783c043f484c70b7384e741e240e820f0f075f1027d16ed0fb213f43a3f7d03045c778b048c432c30f490b8a05c6075381dc81e5e07d903fa03fac1fdcc3d703f2a18540f0a853a428e017047bf0ef1681ce86ea03948168412ec2efa8670435d21d510f3512ed0f120f410e065b780ca7436d236dd45008cfb0340010e604f4178508b843bc42f502f5817ae0fce60700f0e829d30ed11e760f27430a81df10a3805c1712105e161d421854875a85ec07778b6f1e57d0ea50f0285c1668b41131d3d438402cf014e987240f4e4295013141e0c851c21caa307c87261fde1edea15410dd4236e437f038584de0b64286cb0dda0a38cfb616ece1d20bc484d4029a09aad14ac22d6437501bf81c343c3a608ea26ed182e0a0e6b2706151de2a2dda05041f880ffc0ffa03f5225d808b8078a606fa307c86ca0f5b42950131486bc0550429a8123109c0a39606fd237ed09348dce0374022680e000e0704e3399b870f21c411b9c06ea03730395c0dfcf96a0a688c720a748cf6077b01f881d7407fe07fd01e800fd4a0ac46df21a0019fe0d97106b025d886943bc545bf878a983424290813a3e0a48cd2227c1fbc8b76026a014d07c16338a07ada27ad0a54063002a82bb951cf42b9881ce86ea0378837b80e2007290398839e820b90c72091886584295013140aa0c1ce429a014d4138c049a44e721399094242fe466d8142979f0ad450e1342e2024621541839c8535024d217380b4240e945df22e1c08ca8466614801640113408962165a11640dcc86ec4fd4a37381bb40c8f0713038b81cb605641e7c0579824621961098a04e644e72128419b6050a4384a1c291b9c06e80373037ed2bfd0996154c13140a5404e050de09ce82628ee5d6b1c37b90dd440e70f85053a447b029782374122209189b2d023330b2d128e7e360a74896e85af045c1e5aa3ffc16fe1e1a08790362858a051e2155027e8668286ea0378837ba165c14e90b32096e81af040142462119508cc88b6022c9fbe837321bb11b9c0dda06fd038b81cb6051e02f12f3e00af48af6456d017d9180e09fa09c104014232a1199116c04590fe1220b91b9c04223df50dda072dbcf8854d42a8a133053a82a70cea9e174178979f00af642bd226fd157ef3e6244c85be0693a33ec0db40cae432b2325c193492f20de20dee0200a123108cab3f85b9541d319d7048c4547814d4252ab72a8512426b43e24288878fc26b82462196184d68499052301490092a06622136a2a6c153c0a9f07d3b0955183e33f6437501bc408caadca4226108b11b9c0e2e057b22af8157f088a12ec09fa8437426942a733e9a1338ce919ed42a799f4c25ba12d417004d0486ca46cd233ec1a0e0d1f0683046ac122c84707b15053a467b41dc85dda2a7c5dd507759ed509391db407c520622f505153e1fe6682d048c432c30859148c052403b501e44092a066204bb027ea120417007af2392783d7421b454d8cd050dd406f103948b72908ca844c2116237381bf407090717108b5172c0abe05dda16402bc4ee06111410050dcc0e57210ea20b979f007194217037681bfe26fe1bcc07090733823ac0c9214260dcc0e5766bf051e185fa43f59a0c11387cdaec0a8422876204bb0f9410b803bea12ec09fa19dfa1ba80e300e5a1e7c0178915ec857a455f817d9183c051e04dfa1bf90dd406f1087ca2c1c23341001122eb573048b25214245417851a4e8695467d81a001b4e06da06cb81959195c8c8712640f1045edc10010a74ae0e1e768d5cc1036bd6c425a8259c244cb4d90693a540c19f6471e0a9ccf760b8104b64172f3e20bc48718072d08c2d79f0098e0f82857a82e90926880321ce50dd5039e11ecba2e0cb0ad6881cf1006439ca1ce90dd40dd7072d412b878322e183c243af80ef841be20df8f0682cab41c82cd3df88573010010a7485e14657af941724e0b8603c103bed0f08adda117f0e4b53f2c06da46db236dd0db88cfb067f01a000d040689034c834e80d400d460352835580d8806ca06dd81a100d100698034e01aa41b0c0d9f034601ac41a7e04e120aa219c40cb20c9720b3905c817b6c17c4824218b00a6425f5431b27dec117408a6045d82fdc17ec081b4d8a211c841fc10010a74877e60b603bf90a60416d04fd886ad7930ba2e0bc28bc60a3ea9ee50b32188a0c8b03560a6840e7437501ce4200c8ed2080085e150d08b5817d0c3d2010a6813717b423d5b20aaa10087278842a207b2321c17f6288e08bd415008010caf465fa333c0c85053a1036a14c7c4b053a44db104d81dfc916e1a18027ec82868a5e03bf2f9b209f4245d0a748545450f214a10b6414b9286c10010a74847c1e82a287910b40a765af106586073a1ba80e2007390803033390a6c8aba669c3dda724e11ab7c95230b5e7c2dfc832c21b990dd28dce0375038780e72100645a73a2d1cb58f94c70728bb60bc486fe1e1d240a175b5045429d4f0e90dd406f17d330c97029940aca048a185475d41b29516e365e1b348d07176db52a827e04e986e701ba01bf4072c1e7c09bf82f1227e8118c8ddf4378a37380dd40e57037f08c2d79f004c81ac889bf9f353e5083750d059eaf410011036844a0215045e872ba39691cb68dce0375037681bbe0dee037622c284bb3cc2847b21d18374be59867d2341919f60d07036d0366970941856047c2dfdde2c245d126c0b9b049322ef908f0e10216fef6d2603811ab7ba70917429d232bd0c9c3430065fa14c05b188a4e0493223dc7bec85d216dc011416d54190813f6f956080285e242aa815580fb407de07d72f8ec3eac16f205749af8200c1b990dd88dce06ed037e81cb7029e167433767b7d0caf432c819085c04299e195e8645815105d019d709fe032aa19016b6c9a3d9bc417895b8225e509c105e142fc817e0283427dc3d54185416fcf94219f4fa267d26a0d643652365d1b348cfb03400341c1a2e0695068304291ecec3ab80eb4bf8e0b82f24a0bc48658431d031ec0c7c0c7e063f833181d6c077803cf01f401f7e0ff705ef0198480f207e947ff2185416fcf2d6091887895fc5a11d87f94405d471721c611b9c06ea06f3837ac0e4006f10394901987ec4849a454f21cf8200a1231124e3ff5442d8ed45118c8a9e025205e082463008c809089272029027e8206886ea06f501c89ffac1701ece41005081c09fa081a29bc00dd406e9038a038fc7d5efc020918c040425702578177e872a46eb81bc8fdac10050918849a46f5a1bd91bdc8dce037401ba80ddc0ddf03928393c0de806e905dfa1781804e840e02180216c76a285784463213f1fc5410050902882e42dc3eae8246214e90cf00549054b82a6c153c0ffe428e0ffed1b9c0ddf071301c781c9e046542332ed44095c400a024d21bd90dd006f40390bff58200a123109480896044d812841776882e5f578373d0ac806e802bc21bd00b7012060dcc0de7070b81c807fe03ff419ea04818200a217c0a2833d409050400448ba1231129c04ae04af011950de086f1437401ba80e1406fe1fe92109411fc047e03f921f050b7c21ee5eec01b6919f60cfa06938206d244c0926446d84888200a20b97f96adc3048321451137414227e501006183e3fba454b82a6c153c3fc247172fa8838c410057e743f77041721b997d560dce038485098200a12317f4689271fd2015e908603fad46e70377c1c9e05e042523fa586f387f08090285b805dfa1ca91bae06f204fd04669f4d87189fd0a27e9fb14100509188af642bd210c07f268dce072782efd12bc05b8024d2120533e81bda0802848c4373037ac105c849a5f67810888adc27e9fc4c2c1c44f4fe090dcc8dce06ef811993f1a889a1eb504015f8da1524152e0a9b1fa58fd887ef0082e53809fb68b3fbf728200a307c15ec8422021226b993808100508ca84664211010800af0bf6842d72930038f459c54b2c059006e702eed0e4a2e7a0802848c4717238bd0e308dce037401ba81bd60e3e039301bc40e52049a4232a11996e5684b002110113008400bbb42d70b9e9fa421c610dd4eece0802bf33041728a411bbe86f046e701ba01bb6070a028422b6c0af489ba787f0401460f815e910bc04310232a63bc4dfc225808cc86f0437921ba01bae0e07038501cc00e543f267e430af6421204e085cd8158040008bbb458d85788319018980a1284014423013a47ad412310a749034437501bf81c2c0e1a038a01c601c7e051e07ff233d80a383eb802e00fbcd4de03eaf1f802225808cc86f246eb81ca80bc084a50a13040144172fbe408ca8466442f0226d6bac1bc91bae072a02f022e6c0ac86cfe0802891742462fb347da0082e5f6ca377d0de48dce06eb837ac0e54049a45dfa2538175e04b103f92145445fc07c14913024997bb008f63ffd04014232a11996e56885e06e7015e11c9e33fa0ac93ece537c848c90e40f5a8200acd9c6892046542332fb190ac4fac20802848c44172dcad085c08af022c037380a2c09bb424d2871d0ddc04e5113d0401460f82bd90af489bf4270210c4084820ba084016ba0b989c463dfc057842b00b9e824621b990dd28dce03750377c1bdc04655f23046686e701ba80dcceece08028af642bd210899f741ba813f440d2116e1b2d08cb0c975d3906217ca90b7f05bf078a9f102c070852416547d148a9e1f4622df9a70c1fa90b803c1a13f4fa1e0d2a1f967be12d405b930b2f1f010f8f043423df97c75065853508e5ac69f28bbf45cd1fc99f3c2170416f63f9a0fd485be0fc92f471eed02ce87974854c16ae21ba80dd2f94a14761f0a15361006505aaddf859d3e689f090caf82462f97d0dd40dee039481ce4200c0bbf59b7ae04837481c601cb43cf819ff2e04976e04e0837f039684616bcf85db92e8b197f05c823250a9e5e3107181350bd1f9e9d22a6c153c1006467b819f1f22c10016ae6081b5ec53d718250a6f38200a178908b83e3e42aa81558796af49e6750ba624e08f6f67b8a1786167ccec6080085e15ea20118108a408a719c18f89519f60da7031c29c2d0c5406de437022f6d19fc0d07182501a281a5cf88608008cfa03448349c7b20206e0a74b01c1f0aa151041588dbb4370233ec1a0e0d170697333b8657af74d3f2c8d2746972ba8019f60d0706d381b8138142cdc7ef414e90a8820ac46dda36f919f60680067fbdfd868ba346919f60d0706d73dc2868b81ad815debdf315dd33d13f2d053a467b2758829d229980ba4256e080084615ed104608200234580d1806950368036980daa046048460ccec0c440c6e56a80316d1036adcb7b210caf56acbddb8657a40907a9a8c9f197f0b3e67b52de208010d264683836e80cacbd91195d0caf580e0f72119f60d1706d38cced0c728d2e5750018849ebc349c1b76f54216741e521a0ca859582539c199e98638829d214707af21222668407100394843e5177e848c432c2ccf1226c8cee45c30400448ba166860e2918b17980b94c42368461448d0414c09383998169fa10a4103688ae56d6067e841d309382cc8c3b0669a20d20fcb333b829d233d9e20410050dd206fe038c039685e7a082e5e7c0d5fc4df4326d27dc245d124c888e0829a1179165e22ba080086ca46cba36696a548cfb03400341c1a2e0d1f034a834180914881b448ba23b87aaa249a1a3e8d265289833ec1a0e0dba06572942d27a417857ad88d2652898341dadec245d0bc2891642452237811dc09264693a33ec0db418cb032b22f6d0c0a488a09188dee0394aef782002245d10ae081b420e0cb9022f41001122e849c046d8764c22f432bd6676af3241a50917429d232bd0a8a90240527032fd124c85d25daf0b2f022a0460c230410050bc4855502ab015e03eac2bd97a0615ea08b83cb51e96a1e5113f42d5c437501bf80a3c83325ab6844e03782427c273410050bc4bcbe1e92215540aac2ee603eaa27e8ff441479e79c14e90c420a4f5ae92ea50bc30401424621961668ca85b42ec81760199c85ce024d237ad1b9c06ee06ef8119908caa6ea68030af642bd2f42508480c0766af04015e7f81379086220ba43dc864e5c0b04015e7b85e28200210690bac178979f00af642bd21379158c0c1e0bed2d770bc50ada5c3d08f66b79053a44f7b4409e61bce682cf3cc8919b214a8098a089a68eb06ca46cba33ec0d000d1f034f01a55abdc14e9798407c607e701fa919ec09fa02cf09a843fbc3cc803d9232bd0cb0ad40142da1f91173e05d81c96a33390db48ccf052b833ec0aa08dbb06e3014b8252832fe09d408b713372cd194d461196798285a17975053a43f52147078341f800fd085a1028f3cb884fd0cd0881b4ccd50dd409fa66830caf45730f2490cbc075a07778f2ad0f10853a428e07fe83ff2e0fc3c441680089ce66a080086da467d834e81aac051e0262814a8792e1006118e214d00f80a170450f2215c269439bd0e728dce0375037e9a39414e90bc28caf47ff8f14d0c32061a061b03ab80eb00eea03bb01e700f9c0fbb03fa03fdc179c065c07f7a25d878bc89ee04f782a18150e054003daaf1cc1e1cbc6778e1059502cc0ea703f6410010c6a8da7436aa33ec0d000cfa0348835bd788447b519f48cfb06d3818d50b2a059813528ea583f6414e978b48f0e428e0ffa87fd2e2087874369d0daa8cfb0340033e9abf43ffc778a07f803fd01d540eac0ee703ba01e681f2e07cc07db83f9c786e053a47ff83fd919ecf0fa4c18488a6816cfb208b210ca0a74b379428e36d0837501ba40dfc0e5a7799053a47ff827b813de0a8702a001ed10f54851e7857048c425c825bc24d412310bc4bc1042a402a580972096f024d237ad0dec8dee46e701ba00dd40dfa070301c180dd20e5a1969aef3117fc257a460d03058232284e413cf3bd342270efd50a920a971e04a1671de5418c8116e046246efa1bc10de2a6cd46e701ba00dd40705072b8381c0dfc0e5e1d6c2cb4d5b9c0618427211919df38efb8116e046243792375c0e228aba0a8c0a6f1a3a3bcf8200a116009e422d7105d048c432c21b990dd28dce03750377c1c0c0e1e06f701ce408c4845a024d214b00aa08a6f0278833390c4a13a21ffe0fd75a8a2166199641bc41bdc07395f3309bf587a84e0824621ba5437286ea0493a2d684bb0167877343b9c1cad0d6501f5c07ee076f01e540f900fda07eb03e3c0ea2051e776925be0cb109fa775f048c4378837b92a4c14d1054414e91fbc8cf61dd2814e97750851c1e0f39271cae247b5a50414e913de0f6647a7aee7d4d6ed1d20de222d648938466873f0d65076fc2bec7692bb967727324809c1053a475f2147077bcee010a74aced1f4f05e243732373d0dd88dce0374037681bf4070903860396c770205f644d78c3bc4dfce7902f14edf50a74b3f91ff73b79429d23ff90a381e2676dc840142462edbc766c888702223582829d23be90a381e8676d814ea0a74bb6a43c2a14707f74ed581df4078203a082d18091889fa12cb0d28d72c6b73406efa17111b9c078a42eb037ac4e4e8bbe4d01905d829d2147013f43b4f075db9a08200a216c232c3f181d7607a16d1b2abb08cd0740428e0eba848ba14e97668887f0249039f81d0c0e96074d83a9c1d5e0eb61d9d227b813deea720e80bb375d9b38989cb622a787414401a0802848c5d800eb3d119c08d6023601258125c0769077701de876428a9b0803239bd1b9c070916b18ec7829d23bdd19ec3b10029d227e876300ebe5d8a3470875f214e923dab92744f781d951d8e844e760509fa029d2ec0d13de07654763a22dc089c0464437821ba00e14051e5ac738d91d7d08b71d7984648200a1231104e0414044381110088a04460497812600eb2075c04fd3aed86efa1bc91b9c0dd7073781ca9176c11911bbe86f046e701ba01c740e5707378381c1c6e074642f12196175b40cce5d68817d90bb0062e164f0b9a03128b0e82f12eb440bec84d604f32ce31151cc6fa0c48098e139f0401429d2178974a289ee04f78eb050aaa0556055701f140fb407de03f0b5128200a1789756c84be04bf01e440f3005f005f383c69736c983e0bc486585d340ea6d0c380c3a061d818780cca05ee03db244a41eaeb0ba437501c5008cc86f043740381c1c6e09cf458721619098c0b96158f396b752d048c432c2e84074fa34341b9a0d2d4694690061a7e2377d0de08dce0374037ac0e000e3a073d8381c6cb234e202e221e89138c05d605df22e6817363740429530cc8200a17890cb08632066382f780be40f6f47ad296444c1e86ea0374839780c303a69426a820b9098c051e09c104c509bd048c432c217140b8c0b8e07f501fd81ece87a9422701789116e046446efa1bc11b9c06e8071d0395c1c6e0b2745872317d36f4e9150ee4079807cb01f687246867807f72e49c748c91ed0f0b34700f0b3a38451f01e401f0e0f9b03e83a3e9d16900684fd0e5ac741410061176ae36477fce7410cf00549054d82a7819ee067c1d0cae8950ed039c91f4f048c4737a39d93de08dce06ed0377c0df0d3c274143a041d0d8e87d724e11ed743d0ffb69c3065843c483c3c66743bac0ef0401a0cb0b9e643b001da01dae0eeb03bc033396a4439be1c9e872a46e70375c0dcc06f273c50e6f473b237381bb40ddf037c39648200a12310bc4865842aa81558155c07c503ef01f8417be0cce4737a1ce11cec8dce0374037681c6c0e5f071d81be073d28b9b05db81269116c164a0c6405855a8985849cf0ae5947d3c132046181382722c100673beb5230f0539dd479d33a882f12196173a88c3a030f03fed1e1eb63a1a0787b69a70aba60200cb4700f1339af5cd80e71d0ed0053a47d3a33d8724e11ed0f01040142f12e6b80bc4b9bf45f5396c8683818a9097c10050bc4b96c425f025f81e7e05f005f38ceed0dd406fe072f018c813f4061809bd38d97269398273550556055701f780fc2e63a1f4e39961cd32e3643c5427e80bc4b9a245f539639cb1a3cfc684034fc43952375c0de4e5920a58139a08cc9ef269f304005cc685e18200a17890aac0aae03ef01f840f04b8d91abab98885970c11c6b18304b17f48aee82462d0806724049a445b017642c9410050a7485e2467b0e59872e4396f42ab02ab81dae07de03f0820980f049fd544fb35249c6c83c3c13f4e56272d887601a380efa84fd39638727a1ca91b9c0dd70379372f83b40d1c03c0467c024641231668cb4a3542da2e6c1bbe85d922790f065c6d2bf8d0b301d421df407890200a12310cb087821b2c8dcd06946a596174c096441bbe86f046e701ba00dcc0deb037e038e81cf606fa071b8e14c0b8885d6121ead389c72c17850db486dc467d81a080d940d3f1ac18bdb83a003c3c1df4078903c101e001d7ce4a2195e8cae432b2b8490c84b78e7248e49a721ae44e6b280fd6722939144200a12310cb085c502e302ef913f40e4f4395237381bae06e6037901195460e119a13f4e4420bc28d064a91a13092cb096445d30e4060bc28cfa4683233ec1a0e0da7036d036680cac8cae5264017e89ff4e3696e6834a346efa1bc11b9c06e80373037ac0df80715071d039ec0df40e371c298e3b40efcb4e25c31b7278200a12310cb084ea1b2c817110bac0bbe45cd02e6c199cb740424d210380a701a0308db81478203087266b283c1e122e853a4657ae261147c0a3f0290014840a44074a076781da41e3c079007c303e1c1f2c0f9a07cd83e7c0fa00490065d01f191f4c8cf61c57247b519f48d0644fd0d15019f60d0707c7a369c0db40d9a1c54032b91ebc8c870cf419ce9a8a03e3d715489f671510f5e4fbab899845b811956e6826a5133c8983d1bbe86ea06e701c581bd60e3a073d8e18c6e50d38a347e673a711a8761078f83cbc1e6e0f3b03cf027e80a7487a0467b332582f0a32bd70e885ea05eb03ab81dd40bce032e03f391ff4853a467b0b86c3ef28da7436aa33ec0d000cfa06d781a441b6e11ed0f86065682002e119102c0e7e074303a581d360ea7075781d681d6c2fe3474f216600ea089fa1c23b860824621961176cd2f24b2c2e981b9a0d28d1bbe8dce06f5838e81cf63854475d2dca5a714560875d41005091888b6022c8d2840934882e45cd8d618094c884709518bbe97c7053a82f0ae0e50bd80eef03f42e0fc3ff42e7c2da41001122e853a467b0b7012a36d1b20a74b6e003ea03b6c1f1c07e507e781fa40f28076e03ea81fa919ec09fa1b46810054b2c2591174c0df01176c37c51bed020b9703a8dce06ef887207a7412310bc486584319037ac0df80700038a81c681c740e57039902be86fcc85c21bfb011955e2a859243782306c16de0b6e03740381c6ffc26dd424d259c50cc00a6e0c63048c432c212900b9c04a50667219d84e003d3a091888b6045b81269128c04a5114821bc10dd0051e04c781c28425889bb48c88b64026d412316fba88b6024d21730452085c44378a1ba8392417895e2ab4710b250401432c2116408ca8ddf4378a37380dd4071a071d0bc550e480afa02c9215c0086005c445cb81730199c86762ce3048c437327e351b9c04a4252d065845df217580bb005d906672333c6f4037b6028f376f8200a12310bc488b70232a377d0de08dce037401b981bd6071a071d0395c0e78082e424d22be84de4093602fb22fb931ec10050918840e04178de39116e046546efa1bc10de28dce037401ba81bd61fc2037d01c904c32126a0800b57443d92872810368426042781478131e065842c4096584b222e9805df21381232205d602ec017644af487e4466722fb8199e0a570d26884b14b76052e12b306569bae8dd8c08cc846552cb01164116c0bbe4fe121759a6dc16584d34cfb20de286f243750375c0e48072a511f06584319096584b222e9805df217600bb20cce43240295c6e86046546efa1bc11b9c06e803800395c1c0e0730039e02718636c067056e70c4f8200a1164686220ba0802848c432c21b981bd60df707378dcac105c849a4667223f8854439190e488dce037501bc408ca846642260226c0802a6cf09190b961a8fb7068200a12310bc4865846efa1bc10de48dce03740375c1bd60e57073781be81c6e073c039502ef90bb205d8024d2333914b6089b0fd92d63808e805ac02fb220b922c20c5f026cb5908200a12310bc486585a51a96585d300ddf437822ef91b9c06e802ec817601bd6070003828395c0df40e37039e0333909348a5b044d87ec94f9cb58e023a02d5c0c4a05f644172681109c40c5f022c8136427a4db546db0b6da1b6b23c980f88db360ec007686d9b07a107d3b6cd9b68853a829d23bac1f740ffb467b0d1c123daa1ca6c81048c429d219616cce8436043b0da0c6d42855103b601f641f7e07e2467b027e8668a859803eb296585d3034a346efa1bc51b9c06ea06f5838e81cf607241b2c8d3880b889a0442eb02ef917340b9b058303339093488b6029c0c4c916de59c60800881b467d233fd1a0c8cfb03400341c0db40dbe06cd082b06d0e0fc6077b83ff81fdc09fa1a2a03f79694686f1437501c906cd085c26be505e150e50548c6a4032ba0800840c046703b5c0ee40778077b2b99c13f43454076f2d9b40ee0a596174c0d28d1bbe8dce06f5838e81cf634b02b050b5e1a51a1bc50dd407241b2c85c49a8a0d8dd6b98053a5b2c215440ed807d907df81f8919ec363a10af0d8c9172cd93e691a347007e303bdc1ffc0fee1afd22e5813f4048c52cb0ba6069468bbe46efa1bc10bb20dce0374037ac0df4049a444d823a8fd9433e92a460cfb09c121b686c7232ba09d47b920bc28bc6282d053a43eb03f791dbc0cf668e10400448ba12310a7485e14657ad7e90aa40aa603f1215d919ec3345435b235bd0d708b2e02cc07be419f60680034101f591a4e06a006a3036ec0d620692036e048980cac8cae448b212290c800642046f032fd124c86710533019c8129c25164254818d90a4c0c3e027085c8409dc049a44fd01ec11136d346691a351544fd0d7c80b888724437501bc5a51c14780802848c42f1219614b2c2591174c0d28d0bac0ddf4378a2ef91b9c06ea05cd02e6c0dcc0deb06fb81bf01c740e57073d81c90199c849a5a71022d80a701a030259246dc11fc05f6441721368099226ee0800891742f0a1030119e0468077b2b99c5cac8d1f46932944c19f60d070365036e88d341001122e8dbb436f236f90dc08cfb067f01a001a0e0d1f06ab835381a5c048842380237808e221754493227ec109e866e0a748caf42a2029fc096a1226577985efc1a4e8d2e467d8341c1b4e06e10370018d9197eb29c211f0598651904d4029a051484d785f6838001c156e1446b4188c2c3e165c30476965048c449381290416814e609188b9b02511fb2826709b7854f04019618a1192086215ea1a4e0691069f0489999a41659774cc4c91bbe8afa46e7071a844d910f8f7207b28238069146a54d4c2080285e2432c2d5304d4a260f466721ba8173406e9037f03968177c882e51cca116009aa0ddf4378237380dd007000382838dc6aa404e204f322a38137eadc13e03044e16efa1894151c0b0e42c709eb8537810050bc4a60f437501ba41cb4082e51cca116009aa0ddf4378237380dd0070003828381c13cc89eb4271231785bbe844e02fb215280c48098e09d305e146572321c0c840bdb53061a1983652365d19f60680068f81a54d0bc22dda824d1c07e3437381bbed28e282c2f6e0dcc86e946e701ba81bbe06f9071b0393c1bdc073968a5348e42cc332482270c4e83d8a22dc2274046446efa1bc11b9c06e806f5838e81cde0e3702c92b9282c2cd3f16776b3921a76a1ba80b248dea02eca0bc82462178145e8ce4e091885e04d00a393d0e548dce06eb837ac0de404654233222bc94ac12311c9e872a46e70375c1bd606f202322226c09348a6e2ce334b00b890658467b819f00f420ffe12a98cce86e7039182e241001122e88570477026dd124ca0c70d3d066c16ad048c432c222dc08c88ddf4378a1bc91b9c06ea06eb837ac0e2a0e3a0737839ec0e48072a1176a17110bac0bbe45cd82e6809348cce4537046dc234659c61cdea67906e72652859702b3c577412310cb088b702eb02ef917360b9a024d2333914dc1a030318046dd2a2c119908ca84594ae9053a5a4ca16606182b28c42a202a1970dc14e90fd8079503f70d234691c89ef07b323f7968fea679200d34701fbd0400448ba14e90a8820ac46dda36f90dc08cfb03400341c1a3e0cff06971373829d2d1c113de0f6647a7a9adc0a3c04c5119b2449c5afe86ea037f03969971c306c2b941001122eb45f065721b691b749a45467d8341c08e008de067d0349c1a4c081b44932489905bc1001122e8642064389830270495230d0ca488826e2540e6168122a0b302fe365190bbe4246217640934889b023227ec9163c0b573fd50ddf481fb444838ca37686ffc2e5d99ec1231668ca85b42e6105f829d29791190c0a4f065721b691b6c8db7467d833f80d000d274bf10a46052381495876c86e47a741001122e853a4657a1964149e1024452f8249911cc05c90250294713a0c841c061f8987837c28bd11bb40e76200d33ec5a05816781ffe059c1faf12265c27048c432c237b80e52105c42e2817185dd422dd0f5c1ba81c2c051e5adb05e14657a1b691b6e8cfb034001b281b7606d51805063882c802279084415e2080285e2457b2b9082bd42c1c2f041470787c226c08984022080286e9037f01c60137e857a457b210c56c24217841741700195c86420643ad7682462196167ba85c502e30cf8067488bbb454db3bc854f82a6867782eea67b48a9a19d5105c82f12ceed677486ea0617030bcf83417596e1c1b281b769c2e1a4e86954697233ec0d000d07034f0369c19fe0d970370082b00c70863942f0a8661433ab56a0dd40729039c84019176ccd08394c1ce59d5ccdb566ca10064737a1ce51b9c06ea0717039699aec15e11c5c871846e701ba81cde100666950deb59b90dee832c21e440f300f3f5ad7048c432c217140b8c079807f501fd81fac85de459f0393d0e528dce037501b981cae071866bf105e177f0e3a471da37380dd00e4f039c22ed827a22a3c27b41c150e0c8dce03740393c0dec07385e2f0400448ba365d1b348680068381a541a0c09264829881b87ff878691770655854d82a78200c8e6f439ca37380dd40e2e66810bae05d7aef4859f0b8dc6694b365037501c619aec2e58157c2d6a0dd29b6e4375037b80e722e4a21f305e256bb810050bc48af642bd22afc0ac02e480bed048c4374a6db90dd405d906f70ccf55aca126a11ecb7661a4ea3af467da3a686f701ca40e722f1621f3059e53cb053a428e018556fb41ba80e302f3d461706150fc505c10f0320b30cb12eb8226d0400448ba118108c2888f0224219e86f730c29707026dd09b8840042452245910ae083b10370fff077381e641f6c078647fb2c27986cc92b83d0410010a7485e15978a1548154e0ed607c30101408100aef435b235b90d708cfb067f01a080d1c0dbb0344035dc0d2406dc10560cbd509f20a8602a00245d195e87e2432b232b90f02848a448b2cbe0197e8c970326023ed1234044902d305808657a18840cd22bfe0a7487e243c0a14716fb43ffc659e8977074381d841e3c0f1f03c903cbc0f328f3703cf0848996dc12a445741789098a11910270226ed0bec84d405ffaea884bb0c7540f40af18029d2cb510a381df2495c1df2080285e258da8c6f0417414e91ffe328c077383e5c613c32b443100156415de86b646b721ae119f60cfe034101ae41b76068806bb81a4841583249454301500653632a8219332ac07ff81e1960bc853a580a22a180a80c3060a748679033d02a1d94cc245d1ffe0786448b284b8093811260dcc86e946e701ba81c9e0dee5df305c8653505880af9064619b5040042f0a32bd197eb01c06dda36f919f60680035b0365c15deb0a215dd0917429d232bd136c31f2451f814801d9e048e0248032e864be84f9029d23bfd0878096e193ca15099354100160bc86b646b7a1ae119f606800341033e80d18069208b9211850914888f3b27053a5933a14707d3414e90a8a8d5f4358a33ec0d000cfa06b7aff2829d2c8d4648e0fa6467b0c9241dfe853a428e0c1790bc286b646b7a1ae119f60680034101b280daa06dc05eda51f831c41564d89486ec38543e990a7485e1467b03bfd23da851c067d2341919f60d0706d381b681b340639431c219590c408a060a748a860543815001dfeb21a48f6a21d819f48cff4683233ec0d000d07068781ad81aec0da7036d01ae81b34044907d3219590ab02ff65897857c82ac02bbd0d6c8d6e435c233ec19fc0682035c81a201aee0692036e024591f4c8cae42d30321c08e03205022490a28200217851ffe3022435b21ae119f60682067d01af00d9006ca03490206d17b6848a423d010a40ba8b7e208008917429d2c745119c08cf0234011a408d40e7f03b001da01dae0772077581de05cce097604fd0c75d13de0a86029e015000ec88ec6428f2e8896a721565827c82b11b768cfb035b305e984f0c32961e609fa029d225d863888ebe48f6ac071150e0540186c8ef7829d2c6fd19ec0a87180e27e4828f31b3860b09bf86fd89bb826a811605d5a89bf460b09eb826284e08295238982630225c274c14e96358874148f6ac0710a8030d91d77315d03c481e140f040efa0787815600a748efb58cf02bad60288540183f078a8200210a061d48419020d01e2962f286ca46cb2365d0d988cfb067f01a000d040da7036d034ec1b7c0d4f178c014e9195ead1244f7815000efc865646572bfec0c8a06420269027ec197ea50d525930b5829d2178562bc89ef02a001df962be0bdb4607815a00cac878442cf017585d3006da46db29a94200c0cfb067f02ef91afe0d8605c7816882d441880cf9cbc61689414e923da8436043b033e90cfc8cff4340a341960388cfb067f01a000d040d0704f7814f00a800d0f035b035d80d840da706ab81ad00d7406c106cd0c364627a07a107fdb1318200a17890aac0aae03d8a1560623a07d842cf022dc0bac1b190b25312507ff312e98930aeb87f701560623a0fe642cf0ba604b2c05d620a131110bc30ffe03dc23d6d1fdc311e42a482a5d87e4c471286cc404575c1ee10a6805e142ac02bad620205a207f701f091fccb10c456702f6d0c40308442c4863582f0a2b5d181e060902cf096580bac051045df21210171e16a20bc2856602b4015f061082f6e1ffc07b847f70c3d90cf805dc4cdd059e4d570401575d05e2829d23e9d19ec2ced61dd0c170a2930d90f0130eb1ebf06205bc130e70f490400421f285c840dc10050b3c08b70232a377d0de08dce037401b980e0a0e0704f32c33009aa20ba23da8876067d233fd60b88cfb034001564607e0d0f06bb01ae80af8c212098c089709cd053a585822a18150e054061891e2e1bbf30c1183f878a8394aef982ac0c1f4577c12310cb08a46052385509181846283820bacd0a58089a09d104d45d1305341dfd0400448ba11e8a12c508c40dc10010bc2b01c184fa82b11b768dbe467d81a000d6c0d970577a2bb90ab2055a05eda15a840dcc05182f410010a7484f9180e04290612430141838a2bbd15dc855a042b081b829d2151041588dbb4370233ec1a0e0d17035b034b808c28aee42240223c86bc245d0c4010384864a24f8224cc179600e178608008917435b21ae119f60682067d0349c0d24048a448b284b8a42cc1753f2c8d27434aa33ec0d0006b606d38365d6c6c14e90a8820ac46dda36f919f60680068b833fc214811820ab02bbe5e6011820bc28cfa467fa341919f6068006838369c0db40dbe06cd019595ff62f6e0a74875e477b2147171ccc1215b2c8c3f517311ed604d06b646b7a9f5519f606800365036ec0daa9c2e0bc28caf45e30c0bd19f606b606d381b68195c864102fd017f00c6a8aef462b893d48f6c33e823da302646b7a1ae10d000682036a81b717374100115de8aee42ae20a382002178515de8aee42ac815697f54a2e50c420caf467fab6c150b286800314ab5e82f0a32bd0d6c8d6f53eaa33ec0d0006ca06dd81b540c7286200310a75c835b235bd0d708cfb034001a080d940dbb036a81b700cacafeb42f0a32bd0c0a0c9615c5863582f0a2bbd15d68c0f5fd1040048f682bbd15dc855902ad0662440dcb9b85edc2b3c159c40fa0bc291ed4573834195b5e160608008917429d23ffc0812040a040b021fc088004410249039f81d0c0e96074d83a9c0eaa8eaf075b02018080c2f9244f7027bc09f00a87029e015001d1c874544bb03ae90a3c2fc0578c2fb9874f26ca85bbe86ea037888b595b1c119a0b3c0caf535282df8116e266e4232a333c14b40ddf5355a37380a680deb03a4298d0177c8b9f02eb01d4943dc864e036d233ec1a740dbb06e3032fd19d686290269027fd0d5c12310cb08cce51da2296814dc2eda0935053a44db025d85f1a8cf61d75053a42f0abd7c5ec68b7617b283a79170c0eba43a021d495eb2051c11428b5240cac9b2a031c21b690db88dba4314033ec0d040d07069d035580d940dbb068703498215a087e0747294740e9088f610d2a122543f693420a3c2f185abd2f5a4573014785ebc1d0213ee1d1613f42f18075d217056764bce474f414e912dc08bf468ba1a311a34a0d2467d81a001a0e06ca0368836ec1b6e0dae031c242b44e16bc9a15360a9e0803239bd0e728dce0375038b846168b3a02f12b995185e0c0715ed09fa0d950b5710dd4051e1185a1321732c18845d2e32fe1a2e868c468d2834919f60680068381b281ade0dae52d7053a42f0a32bd0a382f1e05eda18140c52bc4a0bc28caf45e3017e818b686720ca92e98200d05e057250bbf838d038e815f42c9e197e86680ca90aee4577a24590914841e0216081b848ba14e90bc28caf45eda18a4181c09b7434f234f919f6068006dd81ac4197e8a3f02900545824621678177e85d802ec8bae024d4245d0a7486ca46cba33ec0d000d5f034a84898e1e4213d0c5418e50c7086215af305a10fab0658470f21c491b9c0dda073783958199c85ce0bc12e01137f0d0623db0401444d2ebd823885058675abb513304371a080089174675a371d0dc886e5467f01a001a0e067e034a01a980d580d360493223bc12b6851044872ba2d085409fb446f881b96bfa1189098c8c0e09aa04d65bfb22e40cb1050013f70632037f0397901f412311bdc0e0e024d229b808b427aa0bc486fe072d097944ddc11e426941c201c2c09fe0a1109b75382a1001136e9f3d5c390d275749233ec0c408b9618aeb6ae0c980c9f1fcd21c70935059e4aa70d1a50bf2341c0c520dae0c7105e14693a1a5519f6068006d38365d386c14e90a60287a0a68289e0ebca67a468fa1a451a4c8cfb03400341c1aac06d506dd0b9c4098a2e7303b3214d009a8250d44dda40193c5c37ea143ca4df5a7905e145e303bd90bc28caf432b232b90bf424f443390635972b853a96a3875e8200a17890dd206fe038c039680beca1ce4617015e915be0c1e0417210904df4150971f414e9121e854109130d1f4348a1a4919f60680034101b280daa06b85b1b048c57160658856f882e8657a3ffc0b6a8b67467305d582b702b780bec8ac6105d053a42a2082b11b7699824cf50c87170f8cae8246219611cae8e5a46e701ba81c9e0dee039c843e5177e8b9b05cd043f024d43ffc450a0c87170926cc90c6c863946dba2ae818b47c0222cc7cfa0bec8ac65a89099a10370caf465f03ab81dd41f79505d1226867d8347c23dc84f20bc2865646572326891ec1001086a043a1037040046cd285411a0e0435021d215f88b22d4682de017003c24193832ac10050bc489af04d70b5842fb41789131e04c816cd85f6831502b3858d410010bc28caf42a902a981f0c07dc03ea22bad4faa86b646b7a1ae119f606800341036ec0daa06dc45c10c973495084e042785108310ad7682f121bf81cb4230b56e0a5e582de2285820021785154c055407d7a3dd90b78064e10f727bf02dacb57432c4178917fc060209c110a4418d0b3f08cd2dc607f322df83f24b71016ee1faa16f4872e0ad816ea09c413d209ac40de0bc28caf463b031dc32a41ff916fc1fa21ff48b7e1f9d05e14657a35581b760dc60288232fd181c33ae431017861a0e0620425f0a5f143d0cfe0d1505d05ae70917429d232bd1a4e0d670362036ec1b8c0926465fa297c0ba40ceb42db2315c56b410051bac0dfe0417213604dfc32bd19fea85943400315d5af48e243d5426ed0a24283e11341d1652d618e60a7486da46dba33ec0d000d27035887e582a2c1580417414e91ffe09ef116107b4837881c100e2004624273213c42a849dcc657c948c2db430bcf4949ee56a5415902bc432392fcc18e119d6a0a91b4f06e8038503d69098a052a0a110cce53380e6f829507aa837501c400e727ed20b9c0b3a21f3052a02628a0f8264882e829d228dd6ad42b996894337c5cf4168481b42cfd156c86844dbc245d0a748a4f081223238142e0a5f0282223984934114808a2316e080089174467811a96a1cb4a4657c3268192ead9a0a383bda5a8414ea1b9c395e15b620ba5a6e3bda0a228a77143f05d650b7053a421e025b8487c14e90a32286e0a748a77053d267a8657ab49d5a62ad32168c27b9968f853a829d2178517b686ca467d8369c0c70ad1f57dd2b66432cacf982f0a18e51b4e8cfb036502f6d0a74ad1e428e075e82f0a32bd178c27b9432c89ab90cd00cd60657236d919fc0d860b53048c429d217850cb0acec45230291c0a4a07ce07d3a154119ec0e1f43740381c59dc2d0045e32cf88657aad990cb22cf94f99a30f80c40b3c64f701786195eacee13dca19644d5c8c3e031081f210f48844e09d1053a428e078082002245d0a7485e155fc2110008820442044303a181d360eae075783ad8100c0406048d8247c1d748cf6164d22f185992063946d3a1b5519f6068006db8b32914ee051a0d248b2183a4445dd3dccb30d5988297214be89d6845f410f03a0432bd594aacaf13dca1964199e0621033408e990ea08cae467d816801b6e86ca06dd81a000daa109c13370e8e829d229dc0a38051a051b810f90e908685467d869256434178552e4297d13ea818e115dc86d5460781a001b6e2bfa0cad053a42f0ab20859080bdb43652365919f60cfe06d3834ec1a8e063855f7229dc0a340a3703a42269809d80e8e53b0074593ef82ad8d77c14e90bc2ac641069018e51b4e86d5467d81a001ace06bc036501a181ade0db705edab1b50a82051c051b822fc21f432bd34182b66432b22bad0ce40c9706730163056bc14e90bc28c3e1613221e808782c5505eda1b2919f60d1706d3822fd0c70854157dd053a42f0a2fd8187e05fa161a8b0f8117e854115b3232b925e406da46dba1b7119f6068003410359c0daa06b80575a89b856bc345d0d188cfb03400359c1b760d6f06db89e04575c14e9195ea72411670329d195c8541028d022fd4f1e8d17462b8339819f606bc0b192c1c431001d410e8a85a00227011991bbe8dce0737ac11829d2178517b686ca467d81a141b4e063855f721470146e10fa0802865845f7018800ea087454227011990de086e807038389c1c6e2bfa15b3219c4199c8b9a052d09f38161e84e942120ac7829d214703a0414e956788fbb07e3233d857522bd415ee2af0557daad9e474c9832080085e1467d219f919fe8d065103233ec19fc06800683810a00db406b406df036684f022f6e57b48c3e52ff05e1431ca6bbd1b4e8cfb0365117382f0a2f18579c2bcf145ca7e3861f297e95e0aad9d0bc28caf467d233fd50b28cfb0340018140c5206da06df2782945c818e51b4e86d4436aa33ec19fc0680069381a640d720d7f036401b280d9c0dbb06e3035dc1b0c0d8f06cd81b881ade0db7520b272415c7218a8159c27d5142c818e115dc8da7436a2a8bc19f60cfe069381a640d720d7f036401b280d9c0dbb06e3035dc1b0c0d8f06cd81b89482cad755714220656cf0621197f040042f0a2b9c159e056615b489f5450b20638440da369d0da88419067d833f81a4e0699035c835fc0d9006ca0367036ec1b8c0d7706c30363c1b3606e202d102f6d520a85fa0b550c5715b2847b43c149ead3dac32bd19f48cff545ca33ec0d00293706df0cbf95a4a315c56ae856615a9aad3545cc17853e088aee53efa79c820022b3c0acc081b55a682adcd77c14e94f34a972028d27b58200217854faa2859031c22bbd15dc8da74567833ec103686ca02ae0bdb829d21785195eaaf3430c81868186c0c3703ce03fdc179c0ffa4637233d81b4e86d546d7233ec0d000d07067d01a241a4e0d3a06a301a941aac0d67069f035bc1b6e0d1a12c10100113f62af40577a2bb955ec2b114fcb089e5107411860800859e1580aac1456148856042d09db82002206d2b0c883e081389a6829d2146843dc0a5e55ef053a43daa99b914ae26ab4297014d01efc851a10f70434056bc1001159e679223da3c3a0800853a42f0a32bd168c28c4467b0a485187c297f5562a36ed1b7c8cfb034001ad80d840d9e06d381b6819fe06c006cb818e1559a0bdb53d5a2fd80bf4051a0575a329d085028ba03390206d4f1e8419451305e14657a2f180c0c06050653a19a05094188a0bc2aa2445e30aae854ea2a91478d222dc0b3c0465538206f182002245d0a7485e14657a28d84f72a3a64a9188e940cb20668067d886c0441a0cae469381a941aac063846db21b710c0c0c0e0302833f80d04069c035481ae015d68836040da261c109c22bc528e213f911cc0510452f89268200214e90bc28caf553a8a96d1936051a13dca8e992a460656432c833ec0db8a20d0352835580d04063844fd81ae00c0c0c0e050fa2bad109c083610370c56031c2369d0da886d5467d833f80d0006a006a30367c1b6e05e14657a138454c28668031128e610c12a12a0a7485e14653a32b90c100a7713b505e14657aa9210c5006050314832fd199e0621033401678194ea992036d233ec19f411ed14c9899b83bf49f5450b2063848f68369d0daa8cfb034001b381b6e2a3a42f0a303c4ece195a08008caf4575a20d81036884f030523258197e866813b38cae820022b380c5427d5031c22bad1b4e8836067d89dc50d724286080085e1550589f5450b2063846d3a1b510daa8cfb067f01a001afe06ca06c3036dc17b68bf602fd02bad194e8428145d0206d083216aa08008917429d21785195e8fff03140a791156c0c3f0310017e8197ea78b0339033a80c580aeb4653a10a00db48db646dba33ec19fc0680067d036181b1e06b108f68206d08320b5642e5224dc127e27670a8b25960bc1040042f0a2f6d0d948d9646cba366919f60cfe03400341c0d6c06c2036d01a681a8e0d7a036281b480d2a06a1035d0341823da29c14573810a01036841914e209831349a9d9e195e8668066b0b568200232bd15d6883602ac0206d15ee0425021302138109e29b0065fa19c80ce805b602cf2932848ba14e9195e86590667819a0526ea3a64653a138443dc0a770325013b018b6a779458b21744173e0926449b0168053262995478d2833121b08b5a3de02992531b112921ed0f6f43e0a3d690a68052a4d57065846672a62114de05360f5d04015261a33bd1b9c073e46ef81ba008cc8dcf3dd127df14b9296a82f0a32bd0c0c0605031482bb9197e86b8433401a080db8329e1b768dbe467d81a000d6c0da706cb89d7c31c41785195ea95e057721ad90d70a7d5467d81a080d9406dc147b0bdb82002178552ac856a030309f5450b219e415df0400429d2178517b686ca46cb2365d1b348cfb067f01a001a0e06b606d381b680d340695068302bbd4242063842ac02adc103684250216021580b3c2937130621471499414e9195e865911d3214693cd4245d0a748caf5306232fd0a820a77028d019c40ce406740653a256c0c800926449b03be8fc9417855172063946d3a1b510daa8cfb067f01a001a4e0699035c835fc0d9006ca0367036ec1b8c0d7706c30363c1b3606e206b7836dc520a0aef53f19173820021785195ea8e00575a1560156e0ab6057b8206d17b6842604270213c51e486290302832fd0c84329e122e853a4657a3ffc0c14a771064b03268197ea6ae45d3019080a820a77029f0336912b605c9124d0400448ba14e90bc28caf47ff82b9c0850081b420c01064083419d905eda1818159c05680607815f00b44065642c0816a14a360a7702e5232fd123493360f420ffb07ff0a22d17dc0ab6145382bbd516628b94fc90b5f0b450cfa467fa33ec0d000da710c58639831003f791eb685a012bd811990de286ea1366a1bf84af484c523230caf435b235bd19f6068006dd81b5441580639482581880197e8fde482402cdc0f70a55312cb0983d4cdca2ed437502e680e481728177d0917449f012705ab4178550248c3e143282f6d0d948d9746cd233ec0d000d07068f81ad80d2a0d06143d09f90577410014fc80aef509082abc0ab00ab707f323f7910368425021602cdc0a74a5740b8ba680c0f1487c2491301464245410010bc2a8574303015a84faa2859040da2adc4fc82bbe0b3c2596177f0cfa53ec8cff8657aa1281fbca84b057721ad94faa8cfb0314836ec197e8ccf4f77282f508d062102ac02bad4f449f56091885a01419a31584f7687b8466782e684b2c08b713d122ef908ca8aaf02ec8377d2e2e8dce044d9059831c2369d19f60cfa4fc90400429d229ec41588c66036f236f94faa0cfe034002bad1a8e0cff055781560156e0fde440da1680084a04260427827780f70a66e52cb095d017341b172e2f0400429d217854fd8867a053d8150841588dbb436f236f919f60cfe034001ad81b4e0d57067f8365c18dc8bdb4314018180c0a1a4d060709e8915dca6b603dc21560156e0fde440da1680109c2547028807c282f0a18e51b4e8cfb067d01b2817b6a7e348f6878a820027c1135de856a33c905e1461f82fd80bf40aef53c5a7d5867d81a001b4e0dbe4f9f06b646b7a33ec0d000dbb036a882b031c4123108cc8ddf437821bc91b9c06e806eb837ac1cde06fa071b81ca8161e8bbe42f02176416ae1fb209350c5613b487b88a39a6af85eda983046e41b2a0bc28caf465fa8e9919f606ca127a02f6d195c9179209705e146dda36f919f6068006d381b681b2e12a50c7305e14657a18180c520aeb50640cbf85eda45ec35b41785195ea78f05eda36591b2e8cfe034001b601b7c06514f0505e1461f817e83688329e195e86b6435c233ec0d040dbb036e032fd0ce4329e242c329e0bc28caf45e3030fc0bf40ad7465fa325c653c1fb80f2a0fda07a7a3d994ec03dea0c540c574ed10400431c2369d19f60cfa035e0206d084c2c5e0b3c99ba4e3032fe0f14877e43c483c3c1df40efb5393a14d1286c178515dea0ea15dd0bdb43148cbf868d26cb831c49cc108722752467d8349c3f2c9d3a0d6c0da711d304111357c1785195e86ca139f02bbd1ade86b8434001a080daa06dc031c21959195c86720302a4f48200217853418083a05eda11850d188d1a43400341c1ade0dae05772181831c41785195ea280113c832b90c7286384334017e9306414e90a38051a1dfd06da46dba33ec0d0006ca06dd81b544e1618e20bc48658461d0187827a417851b768dbe467d81a001b4e0d97228305e2432c231ec18fc2d6e17b686290c7105e14657a315c0c540cbf48258bdb84cd8bdb837501bf906649b7c65fc5cd8b38c17890cb08cce42ec0930d0c5c0630218b0ddf4379237381bae0deb039523a28257049a82b88317c593412310942961208ca846650e4022688044100508caa1c833d90401460f813814d9a09bf426301195085c20ba0c4218e60c4817da0918865852a989658199c85d805df22e790e4a872646e701ba01bd606f0203506e606f590088200a17891bbe86f146e701ba80dcc0e57037f026fd09c0898e0263017d909b020ba0dd206fe04dfa138109aa8b8a09c098ef08cd052a1e9f0dbb46df233ec0d0006b6067f847b45774983031c414e919ec220d0c73230202a8284b10e22845806eba5928727a40a932c4377d207e98d21cde8e7646e7037681bbe0e4f037c103182f0a1b691b6e8cfb034001b280daa0639431c218810c8c23d8288410010a748a4f0643032b90caa861606130193809fc22bc4282220ec4c3c99f02f0c193011de065542442140450f430980c202f6e49fe1d7a1cde8739473b237380dd40dda06ef81ba40df08b0a1b9c0dfa4199040142f121961116e046546efa1bc91b9c0dd7038281c681c740e6f073d81c440e5410064ca3040042388141916ac841a0abd0e4f4395237381bae0deb037922c2894b87a2866729939155c98be0918865846672176014de06301317a2ef94986855044f5a46dc4c2e2545457d22898094a59fe4c18262c467d8369c0db406364657230f80c8098b60918865842e70337c4604126a0bb00630164f0a5b49410917429d21785195e8658469381b281b760dc6049322f6d197e8a6603388325819d68cce45cf817385df4171108e87eca080285e244bf025fc1e3488b70232a87a427a41bc445ac889b08cd05e14657a9804197e8dbb46df233ec0d0006da06cb88a0432b41785195e8629033902f6d4ae2195a0d4004e1473105c819b506a5035481ac52f7414e9195e8d4606dd832fd0c58053209dd0917429d248980a8a8a5e0298813f8124c846e0a09098e0bed053a42f0a32bd4b948bc603220969924a40cae462d048980db48db7467d81a001b7606b1036a832fd0c6c85320d8b01515255e8a4e022a9b148d26887bd1b6c8db752dda33f80d000d9f036a818e10c6c85960c4505e045dfa2e5c89dc245d0a7485e14657a1b6919f606890350035180d940dbb06e302f6d197e8532064b033ad09c21a494fbd812b022b432bd1ffe0644065721b691b6e8cfb0340036ec0d7c06d5065fa41210c580b36431006368395296311bae045903790465837f295710dd408b6037884658727a1ca91b9c0dd703790119508cc88b63f85094611560466829d23fe9146c95c2080284e044dfa108480e4188089c417890c6405f6430c2395d1b9c1cba0802844c044d9fc388b286ca829d21785195e861a061b03fe91f9c8cf6030a81914b4bc1785195e9a4d04ef2351d19fc0d96036f02f6d193c32fe09188dfa437f237380dd406e606f581bc44520126a09188e6f439ca39d91b9c06ea06ed0377c0dd206f80232a8a4080cc13a84a3a1dfa116e06585299211950bac0ddf4379237381bae0e3a0737839ec0e540594480303339177e8b6e05378cef832c222dc08ca8ddf46e701cd81cde0e7b065304018199c8a6f459f09174657a148427f4245d0a748fff02eaa12a012b415160a68946a190c141a0c8416aa116e04d404f5a5cdc382c245d0a74894f292b05e14693248c11a0e060506dd065682950131518e41785195e8d1f4348a349919f60680068381b280daa0dba1265865682002245d119e046809110d1f4693233ec1a0e24f446dd2446905d8cbf82f0a32bd0d940dbb4969040042f0a2f6d1b2c8cfe069d81345134c884f3a9d0400436d236e919f60d07069d0349849a4134a080085e143040286817b686ca46cb233ec19fc0d1f069d81349109e122a109e08570915053a453d0241c28842e9c675c92fc200419c8192c12a40c6d05e14657a19a00c8222810c6d06584737839ed17ac3738b38c236c09408418122d05e14657a1a551a5c868006838365c0dc011c817b70c9617b7053a42980193020748b72080085e144bb812f012f4097b03a103afc0f240f3611d8224d80a3c2407493f05ce0ce10917429d232bd13fe0a561243227bc0f188f16426288c710a6823a1478da33ec0db406564326032fd0dbc86e0467f0341c1aae0d2e478b0401448ba14e9195ea443122281e3148ca0cbf46dda1b790dc08cfb067f0341c1abe06da06ab834b80cac92260493219280a8aa19b029703c6d0aa0a31c426a03879098a098f481f0917429d219610ce2244b02a8238791c3e8dce037401b981c2e0e6f039e033390b9c241c467d8349c47901226049323c6d14cc04d4119ba425921e214d019f60f1b436d0193032b48ae0244c725a0a748a761209a19c44874a410487905d6177d23a111cc078c832c215411c3c8e1f46e701ba00dcc0e17073781cf0199c85ce120e233ec45b82398078da1e3109a8242549c20db68200a19590c940c97051721e590900082e44c7a31c8657a369c0db40cae432b219000ce40670461f06368657a32fd1b768cfb392f0dce037301c000e0a0e17041721388458628ba0a748caf46678295847d28a7e053b019a8195c8f16436d233ec47900f1b426288fd50a6822aa0f190550470f2387d0e208dce037401ba80e000e57070381bf846388e32122e853a42f121961478823c9078da4d4519f60d270913024992fae05454297014c40aa0878c470f213501b9c070003828395c1cde0cce518e21314099004e202fb231784f3c4d48122e8d2706ab0866c493414e90cb089ef03c623c59113404c5118e229bc199c8e6f46e7037e81c0c04e644ef89bb832c21c400e7222ec0aa1051e472f0caf4693a34b919f60d0706d381b680dc013f50c7122e9195f0caf466b819a8d04c417c5dfc14b80a6822dc1e37048c48ac0126914dc114c43d123750803238b195f059e47110deb46f7237bd1b9c06ea06eb837e81c0c0e5a0381027191c4c35181b768ac64610178a0802848c51b8a8b590dd406e9037f08dd914dc049a46f5a37381bbe046542332116009e421ba105d228a46a50465423321160f744691831c48a2846a48f164200a1231098a236146e70377c1bf4046550e4026ed12be042e10dc882e8246217891bd60e0f072b812690a6a21df44ff01ba80dfc0e1608c881381467014220802848c42f12154139a80e1e438821c451b9c06ea06eb81b981bd60e57037f01bc8093484654233222bc105c842102100464409c0850a45ff85f688c685458246217890cb0852a026288c7114dc0a6f029a012691bd68dee437c237380dd40dda06fd01c240e100e5a073b0464413fc0cce42fb2323c284417890aa09cd4070f21c411b9c06ea07078395c0dfc09bb48c88138109a805f644ff02ffc284417890dfc0e5a3e0704c543c904593dd104014232a872008b020ba14dc045a02a828784232c32bd1a4e8d2e467d8341c0db406e0065724a2c32b433bc667437ad0df08dce06ed0393c1cec8bb6192e32fe3f90196214b4333a0a5404c5139d0da7036d018e50cd032ba1b4e18e60e721faa21f304c6105d04a50aa106394657219590ce4485a195e8d5606dd814390c9832fe098c26ee091886f106f7205482a82295c6674355922ca87ba0bb033be195e85660575a1ad91ade8cfb0340036ec0daa0cbf462b8638842d89e68200a123108ca8466422c01168fdf414e9146c0c8605278a078657a1a511a5c8cfe06838351c0dc00cbf429d218b0857414a82a84113823341bc93df61782195e865846a3036ec204289da444f818a00c580cbf42cf0333c08ca8ddf4379237381bae071a071d039bc0e540cce42ec02c9d177c8b9b15f5040142cf0119508cc8459044b082e82950f1682f0a16a9194e8ab622f106d55106a1a00192e7f1e0c0a2f6e080086da46dba1b7119f60680034121fa82002369d0daa8dae467d81a001a0e0cfa0693835bc1a3487da0a7485e14657a3ffc0c7086395120219640c520cea0339019590db48db646dba1b7119f60cfe034001a081a7406a506ab01b281a3606a906c30363c0d1806b8026902f6d117e8ab602fd02fdc0c400a7f0575a172816ac8b4f4473a16c0140e851009fd05e14657a88d119f606da032b232b9193406420643832fd21822f6e0a7485e14657a3ffc0d1c06c4036401b281b760cbf466b8190820960cae45eda36d91b6e86dc4607018180c540605067f01a000d0405d5034e01aa40d1806b805b3216d9130e08bf4575a2d1c11f48a7a028321ae8657a369d0daa8cfb0340036ec1b6e71d20bc28cfa4683233ec1a0e06b606d38366815d6863945fb0bdb860704d2867d0349c0d1806b8040da42903f2c0aee442b0460836d246d06dbc1914657414e90a34064e0cad046544f5243a06efc2efd0aa08e5646ed071288c88138143a0273a0e228dd70de5048c432c21c040e080710039481ce4138c09ce42a8212c40a700bbe43370cce832705b585ff05f684af0bbf82f1215e10c182bda0b781f922a4647aa09b426ee112e119a0cb08deb437b237380dd00e1e07278386c0aa08bbf467705398703a1ba06fdc10844ddc12310dcc86e946e701ba81bbe0dee02332226824d4100110ee85da0a748cf60327019590db48cfb03528355813f6143a11ec064e024527c2032b4100110ce0438103720d310370bf706070bdb829d223bc14be286e1a4e8695467d81a000d3c0d97109c84dc83150bdb8200233e81036899e023ca16386df20ac82f0a1810269433e919fe8d06467d81a001a0e0da706df03668415845060bc28d175069233ec0c40461e0918a0b0425084668437081b82002206d10fc8cfa467d868582f0a32bd18ee0c7a0a1d08f7124d0400429d211e411de081b4853a33e9096a853a0d4a0d5604fd8a1b84cf081b8683081b84fb07b08200236590d988d9a467f01a081a0e0d5706a783418103689fb023c8a1b8365284dd19f66f5a428426de0800891742f0a1008083809a7422f218240c1004ac0b6d040042f0a1330213c0bdb4f9e881b82452245908f082960bc286124171091743652365d19f60680068f81a55092c341c1b342f6e08e00ab7414f0550470f21c451b9c0dd70fe101bc823342499244c0478091509f71e2d04004577a2bb941b68ab702b4903d82002245d0a7485e144b7083f519f60d17068f81ad81b4e11724230a2bbd15dc8856041d0206d214e8d0642548229c1a0e048a46cd0150841b60ab6031c218188564245d0bc28cfa069381b281b7609265056083a10d188d1a506921a001a0e0d6f06d702bbd15dc863845fb018185edc1001122e91724230a11400952081b441d020dc15de91a8121f11865062a0d682f0a2bbd15dc8ab602b40bdb82f0a309c0c222f6e08a0249a1a2e8d1a467d8341c1b760dae416d040142f1212f812fc26ee28e81ada19f6349e114e11820d948d9746cd233ec0d000d07068b81a541a0c42320bac1206214a36fa348c349e0dd4396a0c282f6e11dc122a415818e60dd41ce60bb02efa0e720cce43949e2f8200a1789097c04c0141f053a4657a19e4848433ec6e3413504f342bbd2350245a08f40470214f0acf1037048c429d23f1919ec051c04fd081c50cf80549054b833dc200c9cd40737a1ce11cec8dce0374037681bbe0de607170399c0e180e6e037c0119508cca0740fe30126908b404ae03d8a27bc3fca07d54ff422e18170e057943290192411d60a2e44dd050a860f818540af21f560a74a06503d8a27bc40628c1f030a81f550af2871946ed037fcfe2c14d009a8205d452b015410e228dd703791fdf8246281480aa08e1e4388a37381bae0deb03790126908b411964090845a0232a377d0de28dce037501c000e0a06fe233b048c431901269407a8deb4fea23738170c0dfa0397018604dfc123109348deb437b237380dd00dfa037a01c301376848105070a27832c218c80f629fe503eaa7fa1170e20030ffca37ad0dec8def437c237380dd00dd706ed0377c1bcc0e060384838781c9e0e3b073301c081cec046644e308039176c05914318a19d8400215420cb08bbe42ec0333914ae07a6444d0131411d609ce466d850a829a87ff50a541e9a08cc97050b0b08de091105504388a375c0de444fa0918849a452b07fcd1b9c0ddf3fd3070004e307fa50de086e8070381e99113404c509cd089b0b0b1fc608cd103642bc21ba838c417043faa8876021b047b52a4671ca116e11961c3c87114389237381bae0dda06f581bc81cac40c63dc81ec60cb08deb437c237381bb40e1e0727839d80aa08bbf452b82eb8667445685dfc36dc32b422683d341381098a1e9a3f1a20ba0802848c4373037ac105c88960935040146e781c28105c842102100a0f822c846584fd046582a8214d866741961094c8bbe452d913b8667233690bb00b8f177d05ce199d04014246217890c640a5702a8214d40934889b044b01290105c867043732313d1b9c04c805ff037e82704245d0a7484b6025a092683c283c3c0f04078903a09f87824621b990dd28dce03750377c80dc3af80cb089fa0783a7bc0199c8784424623bf934060a570b90849a82002626827741785195e861a061b0636829d217851ffe0bc605f707c443e2c1f5f45fb068310bf80cae46dba1a000d6206be036a815150c6c896e062d02ae859b410010a749f3c022e046950db48db646dba1b711b748cfb067f01a000d040d07067d01a241a740d4606bf836180d620d3f06930206d35b685454f9e82699320e8907047b01688190e16aa09841372080084020f8fa25983e688c3e0310061f07c7c6770f97c18e50daa868006db91a58643832b9366486da46db21b7119f60cfe0341035180d380d3f0f738122508e2109e130d053a42a2a357d0d628cfb0340035180d221ee709151f0e42f0a2fd83418859a316f05950d0607c3531946c9e16741f1a0800848a448b2678c91cc36e91a0e349a1cb417da15b417da228818e609c09191061785f6859b21a0035f42e1c0ac415e220821b6a1bae1caa1c5c15e21ffe06d546d721a001a0e0d6f06bf1ef185cd916082bb0b368200a39bd0e728dce03750377c0dd204664226082e82002215c0852408608008917429d21785195e9e2344b3025b814f40a7f04b3878b43d2288160220811081d5c08060203048d43d8a9ecb45e3017e8187e6d56195e9a49467d81b68195c8668349f12920f5e0692519f60da7036d018d9195c8642349b05e14657a3ffc178c0bee0957a316831968cfb06b3836ec197e92a20657274191b6c8db7436e233f80d000682034e036181b3606be036a834fc0d7006394f4ba7a510bc28fff057f02fec166c84dc2649048942d283ffc364e05c8166d0c2e0bed05e149132349d0d288695434b234b919f60cfe034001a081a0e0d1f034f01ad81b4e06da0345034781a760d4706cb81a880dc006564657219003ce88bc725650400424621785195e865847ff878d10c340668065fa19c4192c062c082421930192e0bdb42ca83dd91f5e8552055301d380ed807c403ec83ed91f740fbf0204015d811f607d44244a2e1811b404e1027726b6d08ac89a642cb013710fac84c1051d078e0199c8e6f473b237381bb40709072781be00a148a97052b02efd175e126a17340a57087ca439828541785195e97bf031b230d891b417605dfc3738737c10010bc284bc04bd01d08101e15d8491323168218e1a52080085e14f0e21010101e05e602f49d2a82f0a32bd3bba1dfd0f0407759186c0c3705e382f380c6c9d9246d3a1b5519f60680034881229122c88db3ac50400448ba110408840eae04030101837aa1d2a462b045e8ab9c1001122e853a42f0a32bd1ffe061a0eeb211040884075544030101837aa1d2a462b055cd0db48db7467d81a001b761a49436a814c80c708cbf42ca8188412ec09fa0ab307508200217850aa404050204017940bd07216080092350245224593b8a88db0dea8764918ac1523040da215c08521bd6467d835182edc276e195e9daf4edd876f4391a17bf065fa1908ead45df42f681386195e9db1466b813850d408cfb06ad81b680a528a06195d1c8d0bb79da88ec3a7684391a1da8467d87589187e76460a748caf46af81b680a8a8cae42991216820021785195e8cd70ec8a33ec0db40cae42fd0693408e01d924a91855cd0852206e3a9c71ca122e85e14657a349c1b761d624493232fd178c04a925e50400448ba17853ade96b80493223b8095208ef023c04a483aea8cfb067d0758910368bc6020f1b688657a1b68290406564657219a8da2414e9195e9c8d0bdf832fd3ab486410eb1233ec1abe148202a2a14c4d8a4245d0a748d2706a301b28124c908f02989451829d232b90db48db646dba33ec19fc0680069381b880d62158c0a8b040042f0a32bd101e04080e9da1868186c065c031b2369d0daa8cfb0340036bc0d220db702452678c32b410010bc28bdb491a81b291b2c848a467d833f810ae047a023c810a40db40d47036c0407ccf1410010bc29cfd42a90747c38e484bc04bd03cd839849cca3a2f040042f0a10281d5c0bdb491a81b29340e245a0800853a42f0a71c90978097a079b07309399885320657a2378348a091646572347d19f6573a195e8cae436d236d919f60cfe06dd81b8819b432fe0800853a42f0a3ffc390a84bc04bd01d081d0e0761078f83cbc0f328f36079b81e7839849cca0e66214b80a641cdf467d8347c0db409164657223680c80051e39b30caf46dd832fd0c840cae446f1a45878b214a813ee04c5028521c250e148dce0374037ac1cde0e1f082e1664829d2710c2a2c245d0a748caf453b024e80a5009164e4d8d1f848ba14e939660cae436d236e919f60d070693835181a4c09264245214c4095213b2122e853a4657a7288122c8d1f4348a33ec0d000d2706a3036ec0d6209264298827692d5c15160a748caf43210725914ec0a060e4ba33ec1a8c0dbb08ec89da86ad8529829d232bd391a0cbf4299018b00a8a89da49460d5f848ba14e91b7686e0467d8341c1abe0d2e38790400448ba1785195e9c73440b0110408840eae05eda4bc80d948d97467d81a000db40dbe091b0cae8e34010010bc28caf440da33e923d48cfb030d030d81b4e18da08008917429d21785195e855403ee06fe1387a86420deb233ec1a7406a006a3036ec197e853203160710c0a8a893a052706914122c84e1032b21a410d2489da4326033f80d0409a6434e034fc098813720d628680034891ee84bb059c52e6c119a0c8470ea124c85310a8b09174657a70b4197e8dbb4370233ec1a0e0d1f036d034b809149bda0cad053a4299018b038221a45048b219591a3e86904348a1a490c980cfb067f01a000d040d3a0350035180d5c06b1069f8151509c209da44d3213710a0414a60a749c0c467d8356c1abe6f5e122e8d27035003518124c8917429d26ffc0a8a86b1434001a442470122a122e8a060270813b90952048a49c20690848ba14e9195e8cae436d236d91b6e8dba4d22a33ec19fc068006838349c0d400d4606dd836180d620d26024522378124c853102548151537b60cbf431611108b6b0caf8493223bc08f06d122bb215161a3e47ba0bc28bc605e3817900bca05e605f706884242a11ea024522459371e1baf42002245d080c047a023c86dc512741bb5065721b691b6c8db7467d833f80d000dbb037101ac4906417850c8205fa0d9c05efc3688195a08008917440da6c9c0880044102210221808b812f20643832bd1ffe0cae436d236d91b6e8cfb067f01a000d940dbb06bb81af80daa109c465fa30fc0c6c8c5a059b217202c141001122e85e147ff817f017ec1a0c465721b691b6c8db7467d833f80d000dbb037101a300d6206be036a848300c6c8c5a0db88206d08800441022f02ae8156c2cda0800840604771b14837321ba51b9c06ea072781ce482841001122e853a42f0a32bd242a048a448b2236c10761b144298812a411de04780da9a17e8187e1b16065724bc8a3b46cf90c821b38032b26d110c58063646d3a1b5519f60680069d035181a7c04dc25690caf465fa19450dbc8cfe0db10adb0af10400465726cc91b74883b06839adf836d236dd19f6068006dd81b54959432b90bfc8db6467f0d9b86838dae87ff8167816761f9a1ffe0e9e42d08755848ba3ffc15cc1ade0d8906c750924075543a821678d6246c4108e004004ce7881b8232a5cd871d417645df417850bf45dee122e9252124d059803101aef82002245d0a749aed040da6c1d09200967090a8916848ba14e9195e91a5436d21b711b748cfb03410341c0d120d3a06a30359c0d700d260577a24590912859a053f812d435c8852227910aef48a18639867d219f919f60cfe068f81ad80db406b40d498489829d236e935b08d07053d0349848b42cb824fc914315df04ec44ed2316822b436dd0db88dba434001a081a0e06d5069f81ae01a4c127e02bb2122508ac0ad74810a676011ec09a64261116c82002245d0a748fff08f504948242a127c443f8110408840e86074b03a9c0eaa8eaf075b02018080c12f204bb06a44122c8489453d04abd18b41a9a0951032b90db48db6436e233ec19fc068206b3836180d700576456ba16c02d5436ed0dbc8cfb067f01ad80db406b402bb246b832b423683198053a4657a35181ace0dbb0951032fd195c8ccf061f836d91b6e86dc467f01a000d04069c06c30366c0dc406b1036a834fc0d7005fe493f018d90aec84c1056ba2d78168c04710d2c229e814fe1021466d22e3c0e8a8986427e011380a54099603a4228e821c28649439a21cd50dd006ea07238171087cc14e9195e848a42d804c91340489b743360275c2a2c69342ae64abe195e862c0847a430465fc35180d94108f09dd0cfb1b4f06da46dd233ec1a0e0d2706931a178200217853458841e0d03233ec19f40d4603650206d211e0bdb4268068c0342c53e6122e8caf4290014884ed4245d195e9a2342900148809200cb60c4ca58b0c5bc4e0918ac686608008917440b8233c08d00491077503bbca824488824601226122d09070d02a1b691b6e8cfb03400349c29c406d50a4a063682f0a17f017ec0cae48bc8639867d81b68169c32ba327061320a6a67ae190e6782080290f9437501ba4105c844c02332377d0de48dce06eb839bc0e5443de0dd01bd233da8cfe06db11a58232a1199116c4a561b36676608b220ba09188927047f967f82f0a2ba80bf8108f0c710ab71037047933c306510cad047a0ca30cae46db233f81b0c2d3e1a4c8d0706dd11a5864385fe8200214e90c9c05b202452122514f4083b089f90218c660cfa82f0a66e5086c11ed467d219f91a0c8cfb067f0341c1b4e06da03450351c1b34127e032b2115817b6908f030409db829d217853302988c453d0297833321960467f0365817b6908f0cd1815d9181e06090567019590db48cfb034483518ac341ad90d708cfb034101a380d2406dc024521959193423ee080085e14cc4815d90d6c86b8467d81a081a8c06ca034902f6d211e048a4268010a44edc10010bc2856a021602f6d091486ca467d8d1f8200214e932b08a7a052f065bd32ea86ca467d8347c0d6c1237091505e145eda423c0ad4063648a1857682f0a658119fc0d9605eda423c29048636467d81b550d1c06800348835bc1b6e65721a3c069006b7036d809148576432b216c847dc10010bc29899467d8347c0d3c06b606d381b6829040576493f0195917b68d9646cd233f81a0e068a069d8351c1a0c189d0856211581036864e02d9013b1091289a6441d84dc82002245d0bc28caf47ff828f80a400521029101d281d2e0ecf078f01e401f0c0f9747cd03e6c1f3e0490065d03d7912ec189e0c5b8641831328cfb068f81ad81b4e06da0a41049f80cac8bdb46cb2366919fc0d0706a381ad01a0c11ed02bb2627415ae85b2040da11c0244c1785178c18ca0c77247b519f4867e44fd033ec19fc0da703450351c24fc045607a3a13b1089c04c502650147808cc89bb486c06f1820026334234a86da46db236dd0db88dba467d833f80d0006820683833e80d120d3a06b38366c0daa06b806930206d24fc0576422b02b5d09d88c8702ff220ec09840489447b09a686a3233ec0db44696086c18bc46a321a9119f60680035b01b680d5806d902bb219590ad210d00ca3189d02bb21ae10d0406dc234b0ab602002178531328cfb068f8369c0db41482031ca32b917b68aea06cb2366919fc0d0706a383418156e081b45a7012250852085709d90c3e30f90400442b02168276410a84ed417850d120d46036502f6d211e04ee44ed213400c100456432b245e493f4178530da8cfb067d035180d9411ed0c3882f6d211e057644ed21ae10c100682036e065687a3a13f0089c046646efa1bc11b9c06e803800381c0a5441820bc28bdb4847818244ed410010bc286b606d381b6824fc06564657217e830ac8c0f05eda36591b348cfe068381a281a0c11ed0577a319c255e885608ad05764575a10d823da8c67033f233f80d140d47022b04ee8200214e90bc28fff0b2ca15440aa40aa602aa02f681d34074e076b01db01e4c07c403ec83ed90fb80fba07df03efc081005e502f401ec112ec176d4bcf05eb42ff097fb0c09233ec1abe06b60361036380aec89fa0c1001515096a04862e530917429d232bd0a5c0532052f032fd0dbc86e0467f0341c2d028d2e049b0926829d232bd0d120d27069d035181b761226065fa14c80a8a86b1435921a000d040d6f06db81b580aec8656493f021ec08ac4ad22e1084e14bbc06c2848ba14e9195e8fff0bdf85f28197e97d4467d8349c0d8806c806d784898124c89360beb815150a5c0a5e04eb018d90daa89fa0340035bc1b6e0aeb432b22cb80ca285d50b400b678358a1a001b6e45de0a748d5f06d3818d913ac0545491321a590d0406a209c3053a46dda1b8119f60d0706af8369c1a5c06364913027582a2c14e90a64062c031b2369d0dac8cfb03410349c0d6412260a8b0caf435021a8919f6068206d3836fc8ed4245d2efa17a20b5c024991274093f0270a1a8119f606c20b5104e1431121a8119f6367a0a74894e04b3814c42ee485260bbe85e49187c07a5427e01138b8bc12312eee862c031b2369d0daa8cfb0340034e81a8c0d6f06db815d90cac887b064b84ad11f5e889f04fd01758b15432bd0cd40cae4270a1b6919f61a82195e8cbf436f233f82d905b560a74854546afa33ec0d401386122e853a4657a5bd5187c170d44a70246812ce05310ba6815151abe86b04358a33ec19fc0680069d035181b760d8606b7836dc2e1005764575a1959197e887b063381930866c1231195e8526066b85cd4197e8dbb436f233ec19fc06b606a385b5515d688da063385c9c09dc849a44fd0227c1bd6846546e70ddf831605b1d11b41730467f172c848ba1a401a8e145109110fff06c30363c0b9416a20bac171211360b9b025322c3d1bec8dd70e39065846f5a1be11b9c0dda073b839d8200c0cce45cd06708246211991bbe86f046e701ba01bd60e37024d22e6c587c5c1119fc0d8606cf81889195e8668066b0b4f888386f0829d21a281a760d4706b701b500aec8aeb493f021ec18ce04560ac3213b914bc269a2dcc92264693a33ec1b4e127e0aec21e95099404fc0227011990de2851e026290d9829d232bd2d2a8526053b05ae02d76894e0b6405b382daa8cfe06c301b78197e866a03360b4f834801b601b6c0488432b223bc08f01946122e862c0949218d9095211750dab08da03d2a123109f8044e02332377d0de08dce0374037ac0df41608093509174b56224e8493432bd1a4e8d2e467d8341c1b4e06da0370018d9195c862c03350cbf8b4e233f80d140690069d8351c0da80db6048b2122124fc0656443d8115809d88a1a134d0917434a03618124c893f0b51063648bc8cae829d232bd2d0a054546afa1ac50d648cfb034001a081b760db7036b032b90c6c862c246d053a4297029782ce03dda2cc684760200a12312ce28dce06ef8119908ca844c045b011640934882e46f721ba8374c5834246427e80f4a844e0295028e808cc8ddf4379237381bae0e6f0388840182a843ffc0d8a06c9036a01b601b6c127e032b2175416ce19460800853a42f0a32bd1ffe158244bb812f012f40742074383afc0ec2078c478f81e481e5e0799479b03cdc1e76079e04078179812ec15cb032b232b90c9416170b0f858cc0c6c8da7467d8351813b48532246d053a4657a19a0197e853204ed2351919f60d9e0c45046546efa1bc91b9c0dd706f5839bc0e54049a480302e6c5df436ed0dbc8cfb067f0369c0d140d47093f15868314031680c5815cf467d8347c1ab60d5f04fd05760b03c37ac1bee049a42ec822d825942e6c2534245d0a748caf4afd229d80cd415dd065fa12210dbc8cfe03450351cae6c12310a74865842a2a3c590a5c0a5e022703c6d08cc8a3b06efa1bc10de48dce03740375c1bd60e6f073d838dc0e22100602a8214b02314049a466721768677c245d195e893a033502818294c14e914f40967091321a5119fc068a06a381158810c32bd1b7648da204284a908ad09174246214e9195e8658436d236dd19f6068003448349c1a8c0dbb035881b54244c127e04fd056190c580cbf46678565d0a5c0531052f024991e368936078b2113808cc90e546efa1ba81b9c071606f5837dc1c740e6f073d81269200c0cce42ed022d80964847e08db842f511fe15ca0a74902142a2a227c0a4c0465478b2377d0de0844e02629304848ba14e90a620a760493224ec66d4245d13b689da44ab845682002245d1ffe146a0aada110408840e8e43aaa1d6826de8c5604bb055cd13f4559a0bc28caf432b232b90c100c9604eda35191a8e8cfb067f052090dbc485a1b6e8680036a818d9187c07454227011990a5404c5085006f082002245d0a749513421b0546c28a0952308f6a233c08d0091e03b2248d418ac0488453d055050db48db7467d81a000d1206a006a301b54968417851ffe06564657232680c100c960607854b919f6068906a301ae40d7806c804ef22bdc0ba8123108ad0caf46d38520924fc0668065fa1b7919fc068a06a3811584ef432bd19f48cff467d81a000db4148246df121982f0a32bd18ec0eef0657247b50db48cfb19f505e14657a53d82a161450463b03bbc29fe32ba0800891742f0a2f3c2a0688cf03b2248d4244c178529f28605032b21b691b748cfb06838349c1a4c53de244412300913048a82002245d0bc284680a6505141295a94e2467d8347c0d6c06da032b232b90c0a0c0f0911015d9244c0b4e122d0caf467d0349c1b760dc609130525024600916490ca245d0a748caf46dba1a000d6208de0493212a812ac0545466b832fd192c33ae080085e14657a31d8179e0f6e465721b691b6e86dc46dd233ec0d0006820683833e81a4e0d67036a81ae01a4c1226093f0245911bc1058423c023b815ae48ce122e853a4657a514128fa9482467d833e81a4e12260a4a018d9246006d5436b224590d00068206db81ac811bc0cae4493219a8095415160800891742f0a18180c0a0656436e236e90d040d07035c034980aec8916420f02378103688ee124d05e146d381b680c6c86050cad05e14657a51cc0c6c8605031481959197e86da467d8dbb8657a369d0daa8cfb0340036ec1b6e0cbf464b0656848ba1785195e861a061b030dc1d5c0eea03daa18d91b4e86d5467d81a0019f40d2706a301a4423da122602452245911bc09264255012a4277432bd26de0e8e03b204e09282c0cae436d236dd0db88dba467d81a000d040d07067d0349c1ace06d106dd81ac40daa06b80693047b4244c048a448b250bd28440cbf462da2cb8825c1001122e85e1431b218e117ec0b2e02bb210b015ae881b423c0236c49341001122e853a4657a315c19d40545449d0249911dc081b420f1392820021785195e864102fd017f017f4064409ff047b427e293f3040da10b00aec86b646b7a1ae119f606800341036ec0daa06dc27ed0caf467d233fd19f6068006d381b681b7c0636432b219c865fc100108044f56195e93e1467d8349c1b761226065fa12290d228d2643400341c0daa0dba031b219c832b432bd1a3e0da7036d012290c6c86564913219c81a5c8cbf468386e08657a4eb4277813c8467d81ad81b4e06da0577a15d90c6c865645971398848ba14e91a4e0d670913024990954047802a2a1ac50d000d6f2481053a4657a12d411b60916468fa1a4519f6068006dd81ac40daa0cbf42a2a33a831b4245d0a748a7f09d1a24e8093c0916441fa1a4119fc1a12195e9385031b218e5165c1392467d81ad80db40576432b216c80ce40ad7465fa1ad119fc1b7a122e8caf46938359c0da20926462da11e00ce40ad7032b215d9234e1b720da88cfe0357052982002245d0bc28bdb43652365d1b348cfb03400341c1a3e069506830489823da048a448b223782474249a1ffe1252091a847a826d007550773927c82002245d0bc28caf44bb04ac025de8409043f8110408840e86074b03abc100c0406048f84bc8197e935005eda1b2919f606da22ef053a47ff84a88187e0cae436d236d91b6e86dc467d833f80d00068203528359c1afe06c4036401b280d3806a906c30366c0dc406b1036a834fc0d70109c493f0175426289325443d82ba8090a048402ff24bd00a8a8986452f013f828244c74156c05fe42bb22b5d0b6005aa42388986826e213040e8a852a027e0113808cc8ddf498206f0829d24c000912848a453f833690e8a85a5027e011380bfc846642608377d0de0852a06e701ba00e000e0721b5087b02ba02ba80bfc92f404c3211c4259c850442d1213f90c9c16da0a748a4f130d053a4299018b0957c1001122e853a42f0a32bd24f888cf0234011a8101c091e0244a122110f60a7a0962233ec0d1206a006a301b2817b692ce065fa18b025a086d54340036dc0cac928a195d127e022b11108320832b91b6c8db7467f01a001b0c06d50825a2ba82d541785195e8da7036d049f80cac8cae495902f6d1b2c8cfe0345034ec1a8e0456091b240750c98269a0bc291dc195f129d0bc305e14277235191a8e8cfb067f0369c0db40d96031b232b90bf42f6e163c16160bc28caf42fd01904252432fe1b768dbe467d81a000db40d97234d044e06ef8466844d849a83160325c675c14e90a64062c031b213b91b4e8cfb1a8d0c97246d05e1469d01a801a8c06ca06dd82f6d0c82104e431601930134c410218b40b2e0c710400448ba1785244c11ed02452245924788cfb06b381b281b760bdb4932a36d91b6e86dc467f01a000d0406e2035881ae0923410010bc28caf432b232b90bf405fc0320832fd0c580c97031b21b550d000d6f0577a15d9165c042c15af05e14657a349d0d2a8d2e467d81a001a0e0da7036d0365c0dc0477a24180926423c023b81036841e0577a15d9165c2b5e190e2f6e080092034477011c040dc12a4888410b02bb4190865fc485518ac48c21036841e0aed0b2e0b150caf468fa1a451a4c8cfb03400341c1b7606d506dd121a848ba14e9096a0967124d0caf4693a34b919f60d0706d381b680dc00636432b232b9192c0668197f05e1468fa45f10bc28d2648ec2341c0bf40dba195d0917429d232bd1274093b02a2a14c8197e8641223b040042f0a347c0d6c06da032b232b923e68680035a8365c17b685fc0577a15d9165c46be122e853a434a82499096a08de122d0400421b021d840dc1785195e8cfa467fa341919f6068006838369c0db40dbe06cd032b917b685fa0320818d90c5832fe0bc28caf468fa1a451a4c8cfb03400341c0d940dbb036a836e817b686364657218b00c8232fe122e853a42f0a347c0db4048a4657212d4190e092645eda1a550d00365e0a8a8691434006b182f1242fd0c5c45da19f606800365036ec0daa42b6085805b215af05e2430091a482002219810de206e0d2486820d710bdb46438cae860306708200a18c00b288cef4218016e42b9426ed13cc89c709c507e2075d01ff80f400fa607fd03bd8230c1ee20c84336a0bc484e0460d09bb846f09268358a1a006dbc16688c34196117340cde161f06ca17b710720841042311a2e8d1a467d8341c0d940dbb06d710ad85eda33ec365418d9227a36de19342f6e0c8432ba0c1c33be091086800d230ab617b7053a44b7010f00b3411821dfc864e0f0905c1043d8195909b88d3f434106dc88b10db6867d86da836d233ec6ab433f86c34189433841bc922388dd705cd01ca82f0412b846341781173444ee0cb08deb437c237381bb40e1e0727839d80aa085e045dfa2e68883412310962110542a822e680e2485e046ed0e56857721b550d0035be17b686200c7304dc134d08b608cb06800dab103f093505d8199d0fae422707a687ef211387adc12310cb08dee038801ca40e7210f9424d22efd096205da02a82337c66743d5d089c3f6a1134089b1e9f048c42332377d0de48dce06eb837ac0e5443ee187e336a0918865846efa1bc91b9c0dd706f5839bc0e54049a4667217685dfc1384277410050bc48555055703eb9173605e04864058583740e3786770cce8246219610bb404b10667215411cde8dce1c3d06ea0e2105da199d049a42580bbf839481ce4200c17820bc48658430e018781eae87b647bfa1350098a052a029a013a513ce8e0646e707058258049a83750e16824621bc41bdc101908c9050a4384a38591b9c06ea038001c10138c139a137686ea0dfd0400448ba14e910368926442b012d02304100110b4042c143709a613b5053a452f0146450f415642c0c427471bc33f81a8e276a0bec89c60274218082734365d0d0036fa0bb0062e0b290caf432c218a00c580594465fa1760199e333a0bc28caf4693a41c919f6061a061b1029829909da8824109c82f0a2f6d15ae90451b2d0538096504004802891783400cff8200210d0821415f02c0415f857bc13a50dd0381e132e26de0dd01ca20bc28caf484b230d8211e904b197f053a42f0a32bd18dc8638430d019e865fc1785195e8c3620c30400448ba14e920ec081b4228810d008c09056025b0926829d21785195e8cfa467fa341919f6068006838369c1b7c0d9a20cd0917421c8414c20ac249a0a7485e14657a349d0d2a8d2e467d81a001a0e0da706cb81b8020900cbf433d0412c0c708c5617b709c609d105d9093505d905cd849a8246212e00974126a1bd6126a122e904f195f053a425a02298230414e9096c088e08c31006177f065e124d09174657a124465fc14e90cf40c3f0c73053a433c818b031c433f835a410e40ab82bbe0872206e19f61b1209c2276a1b9c37ae17b6881b46cd2341c683433ec0db4195a0c402bfe185c26fe0e7210060378837b80e5204664232a1231177e85e042580129024d437383734369c637418004ddc14e9146e061609b9053a4527814602a2c14e913de13b20a748532031609de84d7082e86f701195116c126a0802848c42f12263c099005f6472ba39691cb68dce0375037681bbe0dee037601195093488af105d10040cb1100210370cf7033e0cce867fa1a000d2a249a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17566 21661 == pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17566 21661 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124)) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 85, 90, 113, 136, 145, 152, 169, 181, 193, 207, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b42 b45 b56 b68 b72 b76 b84 b90 b96 b103 b124
